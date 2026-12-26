/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import Strata.Languages.Cortex.CopyAssignedInputsCorrect
import all Strata.Languages.Cortex.CopyAssignedInputsCorrect
import all Strata.Languages.Cortex.CopyAssignedInputs
import all Strata.Languages.Cortex.Semantics
import all Strata.Languages.Cortex.LangDef
import all Strata.Languages.Cortex.Module
import all Strata.Languages.Cortex.AST
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicit
import all Strata.Languages.Cortex.TypedRunProps
import Strata.Languages.Cortex.SafeRefsProps
import Strata.Languages.Core.InstWellFormedSemanticsEval
import Init.Data.String.Lemmas.Pattern.TakeDrop.String
import all Init.Data.String.TakeDrop
import all StrataTest.Languages.Cortex.HeapModelHelpers
import all StrataTest.Languages.Cortex.InitEnvWFExamples

/-! # The premises of the correctness of `CopyAssignedInputs` hold together

The ordered program `prog` has one procedure, `main`, with an input `y : int` that its body
assigns, so `CopyAssignedInputs` gives `main` a local copy of `y`. The model of the references
and of the heap API is the one of `InitEnvWFExamples`.

## Key results

- `copyAssignedInputs_nonvacuous`: the premises of `copyAssignedInputs_overapproximates` hold
  together on `prog`, with an entry of `main` and an initial environment that binds `y`,
  and the theorem gives the initial environment's well-formedness for the output.
-/

namespace Cortex.CopyAssignedInputs.Examples

open Imperative Lambda Cortex.Sem Cortex.Sem.HeapModel

/-- The input `y`. -/
private def yVar : Core.Expression.Ident := ⟨"y", ()⟩

/-- The body of `main`: one block that sets `y` to `1` and returns. -/
private def mainBody : Body :=
  { cfg := { entry := "b0", blocks := [("b0",
      { cmds := [.cmd (.set (.var yVar) (.det (.intConst Core.coreLoc 1)) .empty)],
        transfer := .finish .empty })] },
    handlers := [] }

/-- `main`, with the input `y : int` and no outputs. -/
private def mainProc : Procedure :=
  { name := "main", inputs := [(yVar, .forAll [] .int)], outputs := [], throws := none,
    body := some mainBody }

/-- The ordered program of `main`. -/
private def prog : OrderedProgram := { decls := [.procedure mainProc] }

/-- The entry frame of a run of `main`. -/
private def frame : Frame := ⟨mainBody, none, [yVar], [], "main"⟩

/-- The entry of a run of `main`, with no postconditions. -/
private def entry : Entry := ⟨frame, []⟩

/-- The initial environment: `$entryHeap` bound to the model's heap, `y` to `0`. -/
private noncomputable def env : Imperative.Env Core.Expression :=
  ⟨fun x => if x = entryHeapVar then some InitEnvWFExamples.heap₀
    else if x = yVar then some ⟨InitEnvWFExamples.carrier, .int, (0 : Int)⟩ else none,
    InitEnvWFExamples.fac⟩

/-- `$entryHeap` is not `y`. -/
private theorem entryHeap_ne_y : entryHeapVar ≠ yVar := by
  simp [entryHeapVar, yVar]

/-- The value `env` binds to `y` is an integer of the model. -/
private theorem y_int : IsOfTy InitEnvWFExamples.fac ⟨InitEnvWFExamples.carrier, .int, (0 : Int)⟩
    .int := ⟨rfl, rfl⟩

/-- The type `int` erases to itself in the context of `prog`. -/
private theorem eraseTy_int :
    eraseTy (Program.ordered prog).ctx (.forAll [] .int) = .forAll [] .int := by
  simp [eraseTy, eraseMono, eraseRefs, eraseRefsList, constrainedValueTy, constrainedBase,
    isRefName, UnorderedProgram.findComposite?, Program.ctx, LMonoTy.int, prog, arrayElem?]

/-- `main` has no input whose type has a safety fact. -/
private theorem refInputs_main : refInputs (Program.ordered prog).ctx mainProc = [] := by
  simp [refInputs, mainProc, safeMono?, eraseTy_int, hasSafeT]
  simp [compositeTy, isNullableTy, LMonoTy.int, nullableName]

/-- `y` has no prefix of the copies. -/
private theorem y_notCopy : copyPrefix.isPrefixOf "y" = false := by
  unfold String.isPrefixOf
  rw [String.startsWith_string_eq_false_iff]
  simp [copyPrefix]

/-- `y` has none of the prefixes of the names at a snapshot label. -/
private theorem y_notStamp :
    "@".isPrefixOf "y" = false ∧ "old @".isPrefixOf "y" = false ∧
      "old $copy$".isPrefixOf "y" = false := by
  simp only [String.isPrefixOf, String.startsWith_string_eq_false_iff]
  simp

/-- `y` has no prefix `old `. -/
private theorem y_notOld : Core.CoreIdent.oldStr.isPrefixOf "y" = false := by
  unfold String.isPrefixOf
  rw [String.startsWith_string_eq_false_iff]
  simp [Core.CoreIdent.oldStr]

/-- The initial-environment well-formedness of the input holds for `frame` and `env`, for a gate
whose reserved prefixes do not prefix `y`. -/
private theorem initEnvWF_input (params : Core.Logic.InitEnvWFParams)
    (hy : ∀ p ∈ params.prefixIdents, ¬ p.toList.isPrefixOf "y".toList) :
    CortexInitEnvWF (Program.ordered prog).ctx params frame env where
  toWellFormedSemanticEval := Core.coreEvaluator_WellFormedSemanticEval InitEnvWFExamples.fac
    (get_funcs InitEnvWFExamples.funcs_nodup (g := (boolNotFunc (T := Core.CoreLParams)).func)
      (by simp [funcs]))
  storeWellDefined x v h := by
    simp only [env] at h
    split at h
    · cases h; rfl
    · split at h
      · cases h; rfl
      · cases h
  refTag := InitEnvWFExamples.refTag (by decide) nofun (by decide)
  heapApi := InitEnvWFExamples.heapApi (by decide) nofun
  procsWF p hp b hb := by
    simp only [Program.ctx, OrderedProgram.procedures, prog, List.filterMap_cons,
      List.filterMap_nil, List.mem_singleton] at hp
    subst hp
    cases hb
    exact ⟨by decide, .nil, rfl⟩
  entryHandlers := rfl
  entryReadsDefined x hx _ := by
    simp only [Body.used, IRCmd.usedVars, IRCmd.exprs, Location.exprs, IRCmd.updated,
      Location.assigned, frame, mainBody, List.flatMap_cons, List.nil_append, List.flatMap_nil,
      List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with hx | rfl
    · simpa [LocExpr.hfvs, LExpr.intConst] using LocExpr.fvs_sub_hfvs _ x rfl hx
    · simp [env, Ne.symm entryHeap_ne_y]
  entryDeclaredUndefined x hx := by
    simp [frame, mainBody, Body.declared, IRCmd.declared] at hx
  globalsTyped := nofun
  paramsTyped p hp xt hx v h := by
    cases hp
    simp only [mainProc, List.cons_append, List.nil_append, List.mem_singleton] at hx
    subst hx
    simp only [env, Ne.symm entryHeap_ne_y, ↓reduceIte, Option.some.injEq] at h
    subst h
    rw [eraseTy_int]
    exact y_int
  inputsBound xt hx := by
    rw [show (frame.procOf (Program.ordered prog).ctx).inputs = [(yVar, .forAll [] .int)] from rfl,
      List.mem_singleton] at hx
    subst hx
    simp [env, Ne.symm entryHeap_ne_y]
  entryHeap := ⟨InitEnvWFExamples.heap₀, by simp [env], ⟨rfl, rfl⟩, fun _ ho ha =>
    absurd ha (not_holds_of_fails (InitEnvWFExamples.allocated_fails ⟨rfl, rfl⟩ ho)),
    [], fun _ ho ha =>
    absurd ha (not_holds_of_fails (InitEnvWFExamples.allocated_fails ⟨rfl, rfl⟩ ho))⟩
  entryRefsBound p hp _ x hx := by
    cases hp
    rw [refInputs_main] at hx
    cases hx
  reservedFresh n hn h := by
    simp only [env, hn, ↓reduceIte] at h
    split at h
    · rename_i he
      subst he
      exact hy
    · cases h

/-- **The premises of `copyAssignedInputs_overapproximates` hold together.** On `prog`, whose
procedure `main` assigns its input `y`: the pass succeeds and copies `y`, the program is typed,
names nothing with the prefix of the copies, declares no input and has no parameter with the
prefix `old `; the entry of `main` satisfies `FramePre` and has a lowering; `env` holds only safe
references (`copyRin`) and is well formed for the input's gate.
The theorem then gives that `env` is well formed for the output's lowered entry. -/
theorem copyAssignedInputs_nonvacuous (params : Core.Logic.InitEnvWFParams)
    (hy : ∀ p ∈ params.prefixIdents, ¬ p.toList.isPrefixOf "y".toList) :
    ∃ q' st', run (.ordered prog) = .ok (.ordered q') ∧
      copiedInputs mainProc mainBody = [(yVar, .forAll [] .int)] ∧
      ProgTyped (Program.ordered prog).ctx = true ∧
      copyNamesFree (Program.ordered prog).ctx = true ∧
      inputsUndeclared (Program.ordered prog).ctx = true ∧
      HeapExplicit.paramsOldClean (Program.ordered prog).ctx = true ∧
      copyFrame (Program.ordered prog).ctx entry = some st' ∧
      FramePre (Program.ordered prog).ctx entry ∧ copyRin env env ∧
      (EventLang.cortex (.ordered prog)).initEnvWF (params.extend [copyPrefix]) entry env ∧
      (EventLang.cortex (.ordered q')).initEnvWF params st' env := by
  obtain ⟨q', hrun⟩ : ∃ q', run (.ordered prog) = .ok (.ordered q') := ⟨_, rfl⟩
  have hfp : copyFrameProc (Program.ordered prog).ctx entry.frame = some mainProc := by
    simp [copyFrameProc, UnorderedProgram.findProcedure?, Program.ctx, OrderedProgram.procedures,
      prog, mainProc, entry, frame]
  obtain ⟨st', hst⟩ : ∃ st', copyFrame (Program.ordered prog).ctx entry = some st' := by
    simp only [copyFrame, hfp, Option.bind_some]
    exact ⟨_, rfl⟩
  have hty : ProgTyped (Program.ordered prog).ctx = true := by
    simp [ProgTyped, HeapExplicit.namesTyped, HeapExplicit.callsTyped, HeapExplicit.declAgrees,
      HeapExplicit.declTyOf, throwsTyped, Program.ctx, OrderedProgram.procedures, prog, mainProc,
      mainBody]
  have hnames : copyNamesFree (Program.ordered prog).ctx = true := by
    simp [copyNamesFree, FreeName, IsCopyName, IsStampName, Program.ctx, OrderedProgram.procedures,
      prog, mainProc, y_notStamp,
      mainBody, Body.used, Body.declared, IRCmd.usedVars, IRCmd.exprs, Location.exprs, IRCmd.updated,
      Location.assigned, IRCmd.declared, yVar, y_notCopy, readHeapVar, copiedInputs, LocExpr.fvs,
      LExpr.intConst]
  have hdecl : inputsUndeclared (Program.ordered prog).ctx = true := by
    simp [inputsUndeclared, Program.ctx, OrderedProgram.procedures, prog, mainProc, mainBody,
      Body.declared, IRCmd.declared]
  have hold : HeapExplicit.paramsOldClean (Program.ordered prog).ctx = true := by
    simp [HeapExplicit.paramsOldClean, HeapExplicit.oldParam?, Program.ctx,
      OrderedProgram.procedures, prog, mainProc, yVar, y_notOld]
  have hpre : FramePre (Program.ordered prog).ctx entry := ⟨by simp [hfp], nofun, rfl⟩
  have hρ : copyRin env env := by
    refine ⟨rfl, fun x v hx h => ?_⟩
    simp only [env, hx, ↓reduceIte] at h
    split at h
    · cases h
      exact safeRef_of_isOfTy y_int (by decide) (by decide) (by decide)
    · cases h
  have hwf := initEnvWF_input (params.extend [copyPrefix]) fun p hp => by
    rcases List.mem_append.1 hp with hp | hp
    · simp only [List.mem_singleton] at hp
      subst hp
      simp [copyPrefix, List.isPrefixOf]
    · exact hy p hp
  obtain ⟨-, -, -, hwf'⟩ := copyAssignedInputs_overapproximates hrun hty hnames hdecl hold
    params entry st' hst hpre env env hρ hwf
  exact ⟨q', st', hrun, rfl, hty, hnames, hdecl, hold, hst, hpre, hρ, hwf, hwf'⟩

end Cortex.CopyAssignedInputs.Examples
