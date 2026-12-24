/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import Strata.Languages.Cortex.InoutArgsCorrect
import all Strata.Languages.Cortex.InoutArgsCorrect
import all Strata.Languages.Cortex.InoutArgsProps
import all Strata.Languages.Cortex.InoutArgsSim
import all Strata.Languages.Cortex.InoutArgs
import all Strata.Languages.Cortex.LowerExceptions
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

/-! # The premises of the correctness of `InoutArgs` hold together

The program `prog` has an abstract procedure `q (a : int) returns (a : int)`, whose input `a` is
also its output, and a procedure `main (y : int)` that declares `x : int` and calls
`x := q(y)`: the argument `y` is not the target `x`, so `InoutArgs` writes `y` to `x` before the
call. The model of the references and of the heap API is the one of `InitEnvWFExamples`.

## Key results

- `inoutArgs_nonvacuous`: the premises of `inoutArgs_overapproximates` hold together on `prog`,
  with an entry of `main` and an initial environment that binds `y`, the call of `main`
  has a position to copy, and the theorem gives the initial environment's well-formedness for the
  output.
-/

namespace Cortex.InoutArgs.Examples

open Imperative Lambda Cortex.Sem Cortex.Sem.HeapModel

/-- The input `y` of `main`. -/
private def yVar : Core.Expression.Ident := ⟨"y", ()⟩

/-- The local `x` of `main`. -/
private def xVar : Core.Expression.Ident := ⟨"x", ()⟩

/-- The in-out parameter `a` of `q`. -/
private def aVar : Core.Expression.Ident := ⟨"a", ()⟩

/-- `q`, abstract, with the in-out parameter `a : int`. -/
private def qProc : Procedure :=
  { name := "q", inputs := [(aVar, .forAll [] .int)], outputs := [(aVar, .forAll [] .int)],
    throws := none, body := none }

/-- The body of `main`: one block that declares `x := 0`, calls `x := q(y)` and returns. -/
private def mainBody : Body :=
  { cfg := { entry := "b0", blocks := [("b0",
      { cmds := [.cmd (.init xVar (.forAll [] .int) (.det (.intConst Core.coreLoc 0)) .empty),
          .call [xVar] "q" [mkFvar "y"] .empty],
        transfer := .finish .empty })] },
    handlers := [] }

/-- `main`, with the input `y : int` and no outputs. -/
private def mainProc : Procedure :=
  { name := "main", inputs := [(yVar, .forAll [] .int)], outputs := [], throws := none,
    body := some mainBody }

/-- The program of `q` and `main`. -/
private def prog : UnorderedProgram := { composites := [], procedures := [qProc, mainProc] }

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
    eraseTy (Program.unordered prog).ctx (.forAll [] .int) = .forAll [] .int := by
  simp [eraseTy, eraseMono, eraseRefs, eraseRefsList, constrainedValueTy, constrainedBase,
    isRefName, UnorderedProgram.findComposite?, Program.ctx, LMonoTy.int, prog, arrayElem?]

/-- `a`, `x` and `y` have no prefix of the temporaries. -/
private theorem notTemp : tempPfx.isPrefixOf "a" = false ∧ tempPfx.isPrefixOf "x" = false ∧
    tempPfx.isPrefixOf "y" = false := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · unfold String.isPrefixOf
    rw [String.startsWith_string_eq_false_iff]
    simp [tempPfx]

/-- The type `int` erases to itself in a context without constrained types and composites. -/
private theorem eraseTy_int_of {Γ₀ : UnorderedProgram} (h1 : Γ₀.constrained = [])
    (h2 : Γ₀.composites = []) : eraseTy Γ₀ (.forAll [] .int) = .forAll [] .int := by
  simp [eraseTy, eraseMono, eraseRefs, eraseRefsList, constrainedValueTy, constrainedBase,
    isRefName, UnorderedProgram.findComposite?, LMonoTy.int, h1, h2, arrayElem?]

/-- The initial-environment well-formedness of the input holds for `frame` and `env`, for a gate
whose reserved prefixes do not prefix `y`. -/
private theorem initEnvWF_input (params : Core.Logic.InitEnvWFParams)
    (hy : ∀ p ∈ params.prefixIdents, ¬ p.toList.isPrefixOf "y".toList) :
    CortexInitEnvWF (Program.unordered prog).ctx params frame env where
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
    simp only [Program.ctx, prog, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · cases hb
    · cases hb
      exact ⟨by decide, .nil, rfl⟩
  entryHandlers := rfl
  entryReadsDefined x hx hnd := by
    simp only [Body.used, Body.declared, IRCmd.declared, frame, mainBody, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.mem_singleton] at hx hnd
    simp only [IRCmd.usedVars, IRCmd.exprs, LExpr.intConst, List.flatMap_cons,
      LExpr.LExpr.getVars.eq_1, List.flatMap_nil, List.append_nil, IRCmd.updated, mkFvar,
      LocExpr.hfvs, Location.hfvs, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    rcases hx with rfl | hx
    · simp [env, entryHeapVar, yVar]
    · exact absurd hx hnd
  entryDeclaredUndefined x hx := by
    simp only [Body.declared, frame, mainBody, List.flatMap_cons, IRCmd.declared, List.flatMap_nil,
      List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    simp [env, entryHeapVar, xVar, yVar]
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
    rw [show (frame.procOf (Program.unordered prog).ctx).inputs = [(yVar, .forAll [] .int)] from
      rfl, List.mem_singleton] at hx
    subst hx
    simp [env, Ne.symm entryHeap_ne_y]
  entryHeap := ⟨InitEnvWFExamples.heap₀, by simp [env], ⟨rfl, rfl⟩, fun _ ho ha =>
    absurd ha (not_holds_of_fails (InitEnvWFExamples.allocated_fails ⟨rfl, rfl⟩ ho)),
    [], fun _ ho ha =>
    absurd ha (not_holds_of_fails (InitEnvWFExamples.allocated_fails ⟨rfl, rfl⟩ ho))⟩
  entryRefsBound p hp _ x hx := by
    cases hp
    simp [refInputs, mainProc, safeMono?, eraseTy_int, hasSafeT] at hx
    simp [compositeTy, isNullableTy, LMonoTy.int, nullableName] at hx
  reservedFresh n hn h := by
    simp only [env, hn, ↓reduceIte] at h
    split at h
    · rename_i he
      subst he
      exact hy
    · cases h

/-- **The premises of `inoutArgs_overapproximates` hold together.** On `prog`, whose procedure
`main` calls `x := q(y)` with the in-out parameter of `q` given another argument than its
target: the pass succeeds and copies that argument to the target; the program satisfies the static
premises (`InoutPre`); the entry of `main` satisfies `FramePre` and has a lowering; `env`
holds only safe references in a closed heap, its factory, which has no constructor, has a value
safe in every heap at every ground type (`InoutRin`), and `env` is well formed for the input's
gate. The theorem then gives that `env` is well formed for the output's lowered entry. -/
theorem inoutArgs_nonvacuous (params : Core.Logic.InitEnvWFParams)
    (hy : ∀ p ∈ params.prefixIdents, ¬ p.toList.isPrefixOf "y".toList) :
    ∃ Γ' st', run prog = .ok Γ' ∧
      (copyPositions qProc [xVar] [mkFvar "y"]).isEmpty = false ∧
      InoutPre prog ∧ lowerFrame prog entry = some st' ∧ FramePre prog entry ∧
      InoutRin prog env env ∧
      (EventLang.cortex (.unordered prog)).initEnvWF (params.extend [tempPfx]) entry env ∧
      (EventLang.cortex (.unordered Γ')).initEnvWF params st' env := by
  obtain ⟨Γ', hrun⟩ : ∃ Γ', run prog = .ok Γ' := by
    unfold run
    have hcp : copyPositions qProc [xVar] [mkFvar "y"] =
        [(0, 0, mkFvar "y", xVar, .forAll [] .int)] := by
      simp [copyPositions, inoutPositions, inPlace, qProc, aVar, xVar, mkFvar]
    have hsn : snapPositions qProc [xVar] [mkFvar "y"] = [] := by
      simp only [snapPositions, hcp, show qProc.inputs = [(aVar, .forAll [] .int)] from rfl,
        List.zip_cons_cons, List.zip_nil_left, List.zipIdx_cons, List.zipIdx_nil]
      simp [needsSnap, reads, xVar]
    have htr : targetRepeats qProc [xVar] [mkFvar "y"] = false := by simp [targetRepeats, hcp]
    rw [show prog.procedures.findSome? (procRefusal? prog) = none by
      simp [prog, mainProc, mainBody, procRefusal?, callRefusal?, UnorderedProgram.findProcedure?,
        hsn, htr, show isFieldRead (mkFvar "y") = false from rfl, show qProc.name = "q" from rfl,
        show qProc.body = none from rfl]]
    exact ⟨_, rfl⟩
  obtain ⟨st', hst⟩ : ∃ st', lowerFrame prog entry = some st' := ⟨_, rfl⟩
  have hann : ∀ (ann : Core.Expression.Ident → Option LMonoTy) (n : String),
      (LExpr.read Core.coreLoc ⟨n, ()⟩ none : Core.Expression.Expr).annotateFvars ann =
        .read Core.coreLoc ⟨n, ()⟩ (ann ⟨n, ()⟩) := fun ann n => by
    cases h : ann ⟨n, ()⟩ <;> simp [h]
  have hty : ProgTyped (Program.unordered prog).ctx = true := by
    simp only [ProgTyped, Program.ctx, prog, qProc, aVar, mainProc, yVar, mainBody, xVar,
      HeapExplicit.namesTyped, List.append_nil, HeapExplicit.declAgrees, HeapExplicit.declTyOf,
      List.find?_append, beq_iff_eq, List.all_append, HeapExplicit.callsTyped,
      HeapExplicit.callTyped, UnorderedProgram.findProcedure?, HeapExplicit.argTyped,
      HeapExplicit.declAnn, LTy.toMonoType?, List.all_cons, List.find?_singleton, Option.or_self,
      eraseTy_int_of, ↓reduceIte, Option.all_some, decide_true, List.all_nil, Bool.and_self,
      Bool.true_and, Option.all_none, List.find?_nil, Option.or_none, List.flatMap_cons,
      List.flatMap_nil, List.head?_filterMap, String.reduceEq, Option.isSome_some,
      List.findSome?_cons_of_isSome, BEq.rfl, List.find?_cons_of_pos, List.zip_cons_cons,
      List.zip_nil_right, eraseExpr_mkFvar, ident, HasFvars.getFvars, LExpr.getVars_read,
      LocShape.vars_identifier, LocShape.children_identifier, Option.bind_some, hann,
      Bool.and_true, Option.any_some, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨by decide, by simp⟩, by decide⟩
  have hio : inoutTypesAgree prog = true := by
    simp [inoutTypesAgree, inoutPositions, prog, qProc, mainProc, aVar]
  have hnames : tempNamesFree prog = true := by
    simp only [tempNamesFree, prog, qProc, aVar, mainProc, yVar, mainBody, xVar, LExpr.intConst,
      mkFvar, List.flatMap_cons, HeapExplicit.procVarNames, List.cons_append, List.nil_append,
      List.map_cons, List.map_nil, Body.used, IRCmd.usedVars, IRCmd.exprs, IRCmd.updated,
      Body.declared, List.append_assoc, Option.map_none, Option.getD_none, List.append_nil,
      List.flatMap_nil, Option.map_some, LExpr.LExpr.getVars.eq_1, LocExpr.hfvs, Location.hfvs,
      StateLabel.ident_current, IRCmd.declared, Option.getD_some, HeapExplicit.constraintVarNames,
      HeapExplicit.witnessVarNames, HasFvars.getFvars, List.all_cons, notTemp, Bool.not_false,
      Bool.true_and, List.all_nil, Bool.and_true, Bool.and_self, Bool.and_self_left,
      Bool.and_eq_true]
    exact ⟨rfl, rfl, rfl⟩
  have hpre : InoutPre prog :=
    ⟨hty, hio, hnames, rfl, rfl, rfl, by decide, by decide⟩
  have hfp : FramePre prog entry :=
    ⟨⟨mainProc, rfl, rfl, rfl, rfl⟩, nofun, rfl⟩
  have hρ : InoutRin prog env env := by
    refine ⟨⟨rfl, fun x v hx h => ?_⟩, ⟨fun r d hd => ?_, fun t ht => ?_⟩,
      safeValues_of_nullary (fun c hc hcon => by simp [(funcs_shape (mem_funcs hc)).1] at hcon)
        InitEnvWFExamples.nullable_null⟩
    · simp only [env, hx, ↓reduceIte] at h
      split at h
      · cases h
        exact safeRef_of_isOfTy y_int (by decide) (by decide) (by decide)
      · cases h
    · simp [UnorderedProgram.findField?, UnorderedProgram.findComposite?, Program.ctx, prog] at hd
    · have ha : arrayTys (Program.unordered prog).ctx = [] := by decide
      simp [elemTys, ha] at ht
  have hwf := initEnvWF_input (params.extend [tempPfx]) fun p hp => by
    rcases List.mem_append.1 hp with hp | hp
    · simp only [List.mem_singleton] at hp
      subst hp
      simp [tempPfx, List.isPrefixOf]
    · exact hy p hp
  obtain ⟨-, -, -, hwf'⟩ := inoutArgs_overapproximates hrun hpre params entry st' hst hfp env env
    hρ hwf
  have hpos : (copyPositions qProc [xVar] [mkFvar "y"]).isEmpty = false := by
    simp [copyPositions, inoutPositions, inPlace, qProc, aVar, xVar, mkFvar]
  exact ⟨Γ', st', hrun, hpos, hpre, hst, hfp, hρ, hwf, hwf'⟩


/-! ## The `old` forms of the temporaries are refused -/

/-- `prog` with the global `g`. -/
private def withGlobal (g : String) : UnorderedProgram :=
  { prog with procedures := [], globals := [(⟨g, ()⟩, .forAll [] .int)] }

/-- `tempNamesFree` refuses the `old` name of a temporary. -/
example : tempNamesFree (withGlobal "old $inoutArg0") = false := by
  simp (config := { decide := true }) [tempNamesFree, withGlobal, prog,
    HeapExplicit.constraintVarNames, HeapExplicit.witnessVarNames, tempPfx,
    stampVar?, labelOf?, oldOf?, CopyAssignedInputs.isPrefixOf_iff, Bool.eq_false_iff]

/-- `tempNamesFree` refuses the name of a temporary at a snapshot label. -/
example : tempNamesFree (withGlobal "old @l$$inoutArg0") = false := by
  simp (config := { decide := true }) [tempNamesFree, withGlobal, prog,
    HeapExplicit.constraintVarNames, HeapExplicit.witnessVarNames, tempPfx,
    stampVar?, labelOf?, oldOf?, splitAtDollar, CopyAssignedInputs.isPrefixOf_iff,
    Bool.eq_false_iff]

/-- `tempNamesFree` accepts the `old` name of a name that is no temporary. -/
example : tempNamesFree (withGlobal "old x") = true := by
  simp (config := { decide := true }) [tempNamesFree, withGlobal, prog,
    HeapExplicit.constraintVarNames, HeapExplicit.witnessVarNames, tempPfx,
    stampVar?, labelOf?, oldOf?, CopyAssignedInputs.isPrefixOf_iff, Bool.eq_false_iff]

end Cortex.InoutArgs.Examples
