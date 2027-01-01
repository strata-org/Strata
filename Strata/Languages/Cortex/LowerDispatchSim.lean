/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.LowerDispatchProps
public import Strata.Languages.Cortex.InoutArgsSim
import all Strata.Languages.Cortex.LowerDispatch
import all Strata.Languages.Cortex.LowerDispatchProps
import all Strata.Languages.Cortex.Semantics
import all Strata.Languages.Cortex.Module
import all Strata.Languages.Cortex.LangDef
import all Strata.Languages.Cortex.InoutArgsSim
import all Strata.Languages.Cortex.CopyAssignedInputsSim
import all Strata.Languages.Cortex.CopyAssignedInputsProps
import all Strata.Languages.Cortex.TrivialPassesCorrect
public import Strata.Languages.Cortex.PruneUnreachableCorrect
import all Strata.Languages.Cortex.PruneUnreachableCorrect
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicit
import Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsCall
import Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsCmd
import Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsRel
import Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsInitWF

/-! # The commands and calls of the input of `LowerDispatch` simulated by the output's

The output of `LowerDispatch` runs each command of the input but a virtual call as itself, in a
store that agrees with the input's off the test variable `$dispatchTest`, which the output
declares at the entry of a lowered body and the input does not bind. A call runs the lowered
callee from the same entry store. A virtual call is run by type tests of its receiver and the
call of the procedure they select (`LowerDispatchRun.lean`).

## Key definitions

- `lowerProc`, `lowerProg`, `Cx`, `Cx'`: the pass on procedures and programs, and the relation's
  contexts of the input and the output.
- `SimCtx`: the static facts about the input the simulation reads.
- `Agree`, `StRel`, `NoTest`: the relation of stores and states.
- `CmdGoal`, `CallGoal`, `BodyGoal`, `ResRel`: the goals of the simulation of commands, calls and
  bodies.

## Key theorems

- `cmdGoal_base` … `cmdGoal_vcall`, `callGoal_normal`, `callGoal_raised`, `callGoal_abstract`.
-/

namespace Cortex.LowerDispatch

open Imperative Lambda Strata.Logic Cortex.Sem
open InoutArgs (EvRel EvRel.append EvRel.refl sameValue_refl)
open CopyAssignedInputs (initState_eq updateState_eq initState_update updateState_update
    storedTy_at)

public section

/-! ## The context -/

/-- The pass on a procedure. -/
@[expose] def lowerProc (Γ : UnorderedProgram) (p : Procedure) : Procedure :=
  { p with body := p.body.map (lowerBody Γ) }

/-- The output of the pass on `Γ`. -/
@[expose] def lowerProg (Γ : UnorderedProgram) : UnorderedProgram :=
  { Γ with procedures := Γ.procedures.map (lowerProc Γ) }

/-- The pass's output, of an input whose postconditions and commands read no name of the test
variable (`checksNoTest`) and with no time binder in a constraint or a computation. -/
theorem run_eq {Γ Γ' : UnorderedProgram} (h : run Γ = .ok Γ') :
    Γ' = lowerProg Γ ∧ checksNoTest Γ = true ∧ Γ.computationBinderRefusal? = none := by
  unfold run at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · rename_i hn
        simp only [Except.ok.injEq] at h
        exact ⟨h ▸ rfl, by simpa using ‹¬(!checksNoTest Γ) = true›, hn⟩

/-- The relation's context of the input. -/
abbrev Cx (Γ : UnorderedProgram) : UnorderedProgram := (Program.unordered Γ).ctx

/-- The relation's context of the output. -/
abbrev Cx' (Γ : UnorderedProgram) : UnorderedProgram := (Program.unordered (lowerProg Γ)).ctx

/-- The output's context is the input's with the lowered procedures. -/
theorem cx'_eq (Γ : UnorderedProgram) :
    Cx' Γ = { Cx Γ with procedures := (Cx Γ).procedures.map (lowerProc Γ) } := rfl

/-- A lowered procedure keeps everything but its body. -/
theorem lowerProc_same (Γ : UnorderedProgram) (p : Procedure) :
    (lowerProc Γ p).name = p.name ∧ (lowerProc Γ p).inputs = p.inputs ∧
      (lowerProc Γ p).outputs = p.outputs ∧ (lowerProc Γ p).requires = p.requires ∧
      (lowerProc Γ p).ensures = p.ensures ∧ (lowerProc Γ p).throws = p.throws ∧
      (lowerProc Γ p).modifies = p.modifies ∧ (lowerProc Γ p).md = p.md ∧
      (lowerProc Γ p).isAbstract = p.isAbstract := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  unfold lowerProc Procedure.isAbstract
  cases hb : p.body with
  | none => rfl
  | some b =>
    simp only [Option.map_some]
    cases hv : b.hasVirtualCall
    · rw [lowerBody_of_not Γ hv]
    · rw [lowerBody_eq Γ hv]; rfl

section Ctx

variable {Γ : UnorderedProgram}

/-- The output's context erases expressions as the input's. -/
theorem eraseExpr_eq : eraseExpr (Cx' Γ) = eraseExpr (Cx Γ) := by
  rw [cx'_eq]; exact eraseExpr_procs

/-- The output's context erases types as the input's. -/
theorem eraseTy_eq : eraseTy (Cx' Γ) = eraseTy (Cx Γ) := by
  rw [cx'_eq]; exact eraseTy_procs

/-- The output's context erases base commands as the input's. -/
theorem eraseCmd_eq : eraseCmd (Cx' Γ) = eraseCmd (Cx Γ) := by
  rw [cx'_eq]; exact eraseCmd_procs

/-- The output's context evaluates as the input's. -/
theorem ceval_eq : ceval (Cx' Γ) = ceval (Cx Γ) := by
  rw [cx'_eq]; exact ceval_procs

/-- The output's context types the fields as the input's. -/
theorem fieldMonoTy_eq : fieldMonoTy (Cx' Γ) = fieldMonoTy (Cx Γ) := by
  rw [cx'_eq]; exact fieldMonoTy_procs

/-- The output's context has the fields of the input's. -/
theorem findField_eq : (Cx' Γ).findField? = (Cx Γ).findField? := (rfl)

/-- The output's context has the subtyping of the input's. -/
theorem isSubtypeTy_eq : (Cx' Γ).isSubtypeTy = (Cx Γ).isSubtypeTy := by
  rw [cx'_eq]; exact isSubtypeTy_procs

/-- The output's context routes exceptions as the input's. -/
theorem handlerFor_eq : Body.handlerFor? (Cx' Γ) = Body.handlerFor? (Cx Γ) := by
  funext b t ty; simp only [Body.handlerFor?, Handler.catches, isSubtypeTy_eq]

/-- The output's context reads fields with the events of the input's. -/
theorem readEvents_eq : readEvents (Cx' Γ) = readEvents (Cx Γ) := by
  rw [cx'_eq]; exact readEvents_procs

/-- The output's context has the events of checks of the input's. -/
theorem checkEvents_eq : checkEvents (Cx' Γ) = checkEvents (Cx Γ) := by
  rw [cx'_eq]; exact checkEvents_procs

/-- The output's context has the events of checks of states of the input's. -/
theorem stateCheckEvents_eq : stateCheckEvents (Cx' Γ) = stateCheckEvents (Cx Γ) := by
  rw [cx'_eq]; exact stateCheckEvents_procs

/-- The output's context writes the fields of a new object as the input's. -/
theorem newWrites_eq : NewWrites (Cx' Γ) = NewWrites (Cx Γ) := by
  rw [cx'_eq]; exact newWrites_procs

/-- The output's context gives a new object the fields the input's gives it. -/
theorem newFields_eq : newFields (Cx' Γ) = newFields (Cx Γ) := by
  rw [cx'_eq]; exact newFields_procs

/-- The output's context tests types as the input's. -/
theorem typeTest_eq : TypeTest (Cx' Γ) = TypeTest (Cx Γ) := by
  rw [cx'_eq]; exact typeTest_procs

/-- The output's context tests components as the input's. -/
theorem componentTest_eq : ComponentTest (Cx' Γ) = ComponentTest (Cx Γ) := by
  rw [cx'_eq]; exact componentTest_procs

/-- The output's context gives values the types the input's gives them. -/
theorem semDynTy_eq : semDynTy (Cx' Γ) = semDynTy (Cx Γ) := (rfl)

/-- The output's context erases monotypes as the input's. -/
theorem eraseMono_eq : eraseMono (Cx' Γ) = eraseMono (Cx Γ) := by
  rw [cx'_eq]; exact eraseMono_procs

/-- The output's context reads the names the input's reads at each read key. -/
theorem sfReads_eq : (Cx' Γ).sfReads = (Cx Γ).sfReads := by
  rw [cx'_eq]; exact sfReads_procs

/-- The output's context checks indices as the input's. -/
theorem boundsEvents_eq : boundsEvents (Cx' Γ) = boundsEvents (Cx Γ) := by
  rw [cx'_eq]; exact boundsEvents_procs

/-- The output's context checks lengths as the input's. -/
theorem negLenEvents_eq : negLenEvents (Cx' Γ) = negLenEvents (Cx Γ) := by
  rw [cx'_eq]; exact negLenEvents_procs

/-- The output's context lists the initialized fields of an allocation as the input's. -/
theorem listedFields_eq : listedFields (Cx' Γ) = listedFields (Cx Γ) := by
  rw [cx'_eq]; exact listedFields_procs

/-- The output's context checks the constraints of written values as the input's. -/
theorem checkedConstraint_eq : CheckedConstraint (Cx' Γ) = CheckedConstraint (Cx Γ) := by
  rw [cx'_eq]; exact checkedConstraint_procs

/-- The output's context constrains the fields of objects as the input's. -/
theorem objConstrained_eq : ObjConstrained (Cx' Γ) = ObjConstrained (Cx Γ) := by
  rw [cx'_eq]; exact objConstrained_procs

/-- The output's context inhabits element types as the input's. -/
theorem elemInhabited_eq : ElemInhabited (Cx' Γ) = ElemInhabited (Cx Γ) := by
  rw [cx'_eq]; exact elemInhabited_procs

/-- The output's context fails unwraps as the input's. -/
theorem unwrapFails_eq : UnwrapFails (Cx' Γ) = UnwrapFails (Cx Γ) := by
  rw [cx'_eq]; exact unwrapFails_procs

/-- The output's context gives a failed unwrap the event the input's gives it. -/
theorem unwrapEvent_eq : unwrapEvent (Cx' Γ) = unwrapEvent (Cx Γ) := by
  rw [cx'_eq]; exact unwrapEvent_procs

/-- The output's context checks values of a type as the input's. -/
theorem checkOf_eq : checkOf (Cx' Γ) = checkOf (Cx Γ) := by
  rw [cx'_eq]; rfl

/-- The output's context has the postcondition events of the input's. -/
theorem ensuresEvents_eq : ensuresEvents (Cx' Γ) = ensuresEvents (Cx Γ) := by
  rw [cx'_eq]; exact ensuresEvents_procs

/-- The output's context has the entry stores of calls of the input's. -/
theorem callFrame_eq : CallFrame (Cx' Γ) = CallFrame (Cx Γ) := by
  rw [cx'_eq]; exact callFrame_procs

/-- The output's context has the procedures of the input's, lowered. -/
theorem findProcedure_eq (n : ProcName) :
    (Cx' Γ).findProcedure? n = ((Cx Γ).findProcedure? n).map (lowerProc Γ) := by
  simp only [cx'_eq, UnorderedProgram.findProcedure?, List.find?_map]
  rfl

/-- The output's context dispatches as the input's. -/
theorem dispatch_eq : (Cx' Γ).dispatch = (Cx Γ).dispatch := by
  rw [cx'_eq]
  refine dispatch_procs fun n => ?_
  rw [← cx'_eq, findProcedure_eq, Option.isSome_map]

/-- The output's context reads the constrained parameters of a callee as the input's. -/
theorem procConstrained_eq : procConstrained (Cx' Γ) = procConstrained (Cx Γ) := by
  funext q
  simp only [procConstrained, cx'_eq, ← List.map_reverse, List.find?_map]
  have hpred : ((fun x : Procedure => x.name == q) ∘ lowerProc Γ) = fun x => x.name == q := rfl
  rw [hpred]
  cases (Cx Γ).procedures.reverse.find? (·.name == q) <;> rfl

/-- The output's context checks commands as the input's. -/
theorem checkedCmd_eq : checkedCmd (Cx' Γ) = checkedCmd (Cx Γ) := by
  rw [cx'_eq]; exact checkedCmd_procs (by rw [← cx'_eq]; exact procConstrained_eq)

/-- The summary of an exception of a call in the output's context is the input's. -/
theorem callSummary_eq (q : ProcName) :
    raiseSummary.callSummary (Cx' Γ) q = raiseSummary.callSummary (Cx Γ) q := by
  unfold raiseSummary.callSummary
  rw [findProcedure_eq]
  cases (Cx Γ).findProcedure? q <;> rfl

/-- The output's context reads the summary of an exception as the input's. -/
theorem raiseSummary_eq : raiseSummary (Cx' Γ) = raiseSummary (Cx Γ) := by
  funext c
  cases c with
  | cmd c => cases c <;> rfl
  | call lhs q args md => exact callSummary_eq q
  | virtualCall lhs o m args md => exact callSummary_eq _
  | _ => rfl

/-- The precondition events of a lowered callee are the input's. -/
theorem requiresEvents_eq (p : Procedure) (md : MD) (f : Fac) (σ₀ : Store) :
    requiresEvents (Cx' Γ) (lowerProc Γ p) md f σ₀ = requiresEvents (Cx Γ) p md f σ₀ := by
  rw [cx'_eq, requiresEvents_procs]; rfl

/-- The assumed postconditions of a lowered abstract callee are the input's. -/
theorem assumeEnsuresEvents_eq (p : Procedure) (f : Fac) (σ₀ : Store) (h₀ : SemValue)
    (σ₁ : Store) :
    assumeEnsuresEvents (Cx' Γ) (lowerProc Γ p) f σ₀ h₀ σ₁ =
      assumeEnsuresEvents (Cx Γ) p f σ₀ h₀ σ₁ := by
  rw [cx'_eq, assumeEnsuresEvents_procs]; rfl

/-- A lowered callee passes the globals the input's passes. -/
theorem callGlobals_eq (p : Procedure) :
    callGlobals (Cx' Γ) (lowerProc Γ p) = callGlobals (Cx Γ) p := by
  have hb : (lowerProc Γ p).body.isNone = p.body.isNone := by
    cases hpb : p.body <;> simp [lowerProc, hpb]
  simp only [callGlobals, contractGlobals, hb]; rfl

/-- A lowered abstract callee writes the globals the input's writes. -/
theorem writtenGlobals_eq (p : Procedure) :
    writtenGlobals (Cx' Γ) (lowerProc Γ p) = writtenGlobals (Cx Γ) p := rfl

/-- The callee's store after the globals are copied back, for a lowered callee. -/
theorem globalsBack_eq (f : Fac) (p : Procedure) :
    GlobalsBack (Cx' Γ) f (lowerProc Γ p) = GlobalsBack (Cx Γ) f p := by
  funext σ σE σ'; simp only [GlobalsBack, callGlobals_eq]

/-- The `dispatchTargets` of the relation's context are the program's. -/
theorem dispatchTargets_cx : (Cx Γ).dispatchTargets = Γ.dispatchTargets := by
  have hsub : (Cx Γ).isSubtype = Γ.isSubtype := HeapExplicit.isSubtype_congr rfl
  have hgo : ∀ k fr sn, UnorderedProgram.ancestors.go (Cx Γ) k fr sn =
      UnorderedProgram.ancestors.go Γ k fr sn := by
    intro k
    induction k with
    | zero => intro fr sn; rfl
    | succ k ih => intro fr sn; cases fr <;> simp only [UnorderedProgram.ancestors.go, ih] <;> rfl
  have hanc : (Cx Γ).ancestors = Γ.ancestors := by
    funext n; simp only [UnorderedProgram.ancestors, hgo]; rfl
  funext o m
  simp only [UnorderedProgram.dispatchTargets, UnorderedProgram.overriders, hanc, hsub]
  rfl

end Ctx

/-! ## The static facts -/

/-- The procedure a virtual call of `owner`'s `meth` dispatches to, read off the targets it
tests: the first tested target whose composite the class `t` is a subtype of, else the owner's
procedure. -/
theorem dispatch_tested (Γ : UnorderedProgram) (owner : TypeName) (meth : String) (t : LMonoTy) :
    (Cx Γ).dispatch owner meth t =
      (((tested Γ owner meth).find? fun dq => (Cx Γ).isSubtypeTy t (.tcons dq.1 [])).map
        (·.2)).getD (implName owner meth) := by
  have hsplit := List.takeWhile_append_dropWhile (p := fun dq : TypeName × ProcName =>
    dq.2 == implName owner meth) (l := (Γ.dispatchTargets owner meth).reverse)
  have hL : Γ.dispatchTargets owner meth = tested Γ owner meth ++
      ((Γ.dispatchTargets owner meth).reverse.takeWhile (·.2 == implName owner meth)).reverse := by
    conv => lhs; rw [← List.reverse_reverse (Γ.dispatchTargets owner meth), ← hsplit]
    rw [List.reverse_append]; rfl
  simp only [UnorderedProgram.dispatch, dispatchTargets_cx]
  rw [hL, List.find?_append]
  cases hf : (tested Γ owner meth).find? fun dq => (Cx Γ).isSubtypeTy t (.tcons dq.1 [])
  · simp only [Option.none_or, Option.map_none, Option.getD_none]
    split
    · rename_i d q hq
      have hm := List.mem_reverse.1 (List.mem_of_find?_eq_some hq)
      have := List.all_eq_true.1 List.all_takeWhile _ hm
      simpa using this.symm
    · rfl
  · simp

/-- The static facts about the input the simulation reads, each of which holds at the pass's
position:
- `dispatch`: every target a virtual call may run has the constrained parameter types and the
  `throws` of the owner's procedure (R6);
- `labels`: no label of a body or of its handlers has the prefix `$dispatch`;
- `receivers`: every virtual call has a receiver;
- `names`: no parameter, variable of a body, handler binder, variable of a condition or of a
  constraint, and no global is named `$dispatchTest` or has it as the variable of a name of a time
  stamp (`stampVar?`);
- `bool`: no constrained type is named `bool`, the type of the test variable, and `bool` erases
  to itself, so that no composite is named `bool`;
- `tests`: no constrained type has the name of the owner of a virtual call or of the composite of
  a target it tests, so that a type test is no constraint test. -/
structure SimCtx (Γ : UnorderedProgram) : Prop where
  dispatch : ∀ p ∈ Γ.procedures, ∀ b, p.body = some b → ∀ lb ∈ b.cfg.blocks,
    ∀ lhs owner meth args md, IRCmd.virtualCall lhs owner meth args md ∈ lb.2.cmds →
    ∀ dq ∈ Γ.dispatchTargets owner meth,
      procConstrained (Cx Γ) dq.2 = procConstrained (Cx Γ) (implName owner meth) ∧
      raiseSummary.callSummary (Cx Γ) dq.2 = raiseSummary.callSummary (Cx Γ) (implName owner meth)
  labels : ∀ p ∈ Γ.procedures, ∀ b, p.body = some b → LabelsFree b
  receivers : ∀ p ∈ Γ.procedures, ∀ b, p.body = some b → Receivers b
  names : ∀ n ∈ Γ.procedures.flatMap HeapExplicit.procVarNames ++
    HeapExplicit.constraintVarNames Γ ++ HeapExplicit.witnessVarNames Γ ++
    Γ.globals.map (·.1.name), n ≠ testVar ∧ stampVar? n ≠ some testVar
  bool : (∀ c ∈ Γ.constrained, c.name ≠ "bool") ∧ eraseMono (Cx Γ) .bool = .bool
  tests : ∀ p ∈ Γ.procedures, ∀ b, p.body = some b → ∀ lb ∈ b.cfg.blocks,
    ∀ lhs owner meth args md, IRCmd.virtualCall lhs owner meth args md ∈ lb.2.cmds →
    ∀ d ∈ owner :: (Γ.dispatchTargets owner meth).map Prod.fst, ∀ c ∈ Γ.constrained, c.name ≠ d

/-- A name that the stores of checks of related states read alike: not the test variable, and no
name of a time stamp of it (`stampVar?`). -/
@[expose] def NotTest (x : Core.Expression.Ident) : Prop :=
  x ≠ testId ∧ stampVar? x.name ≠ some testVar

/-- A name other than `$dispatchTest` with no time stamp of it is `NotTest`. -/
theorem notTest_of {x : Core.Expression.Ident}
    (h : x.name ≠ testVar ∧ stampVar? x.name ≠ some testVar) : NotTest x :=
  ⟨fun he => h.1 (by rw [he]; rfl), h.2⟩

/-- The heap variable is `NotTest`. -/
theorem notTest_heap : NotTest heapIdent := notTest_of ⟨by decide, by decide⟩

/-- No call of a state-reading function of `Γ₀` reads a variable named like the test variable or
with it as the variable of a name of a time stamp (`NotTest`). -/
@[expose] def SfNoTest (Γ₀ : UnorderedProgram) : Prop := ∀ n, ∀ y ∈ Γ₀.sfReads n, NotTest y

/-- The erasure of `e` in the context `Γ₀` reads only `NotTest` names. -/
@[expose] def ErasedNoTest (Γ₀ : UnorderedProgram) (e : Expr) : Prop :=
  ∀ x ∈ LocExpr.hfvs e .current Γ₀.sfReads, NotTest x

/-- The facts about the input the simulation reads (`SimCtx`) and the ones the pass checks: no
constraint of a constrained type and no computation of a body has a time binder, the erasures of
the postconditions and of the commands read only `NotTest` names, and no state-reading function
reads a variable named like the test variable. -/
structure RunCtx (Γ : UnorderedProgram) : Prop extends SimCtx Γ where
  constrPure : ∀ c ∈ Γ.constrained, c.constraint.timePure = true
  bodiesPure : ∀ p ∈ Γ.procedures, ∀ b, p.body = some b → b.computationsTimePure = true
  checksNoTest : ∀ p ∈ Γ.procedures, (∀ post ∈ p.ensures, ErasedNoTest (Cx Γ) post.cond) ∧
    ∀ b, p.body = some b → ∀ lb ∈ b.cfg.blocks, ∀ c ∈ lb.2.cmds, ∀ e ∈ c.exprs,
      ErasedNoTest (Cx Γ) e
  sfNoTest : SfNoTest (Cx Γ)

/-! ## The array types of the output -/

section ArrayTys

variable {Γ : UnorderedProgram}

/-- `cmdArrayTys` kills virtual calls and the commands the pass makes. -/
private theorem kills_cmdArrayTys : Kills cmdArrayTys :=
  ⟨fun _ _ _ _ _ => rfl, fun _ _ _ c hc => by
    rcases hc with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      simp [testCmd, cmdArrayTys, mono, tcon, monoArrayTys, monoArrayTysList, arrayElem?]⟩

/-- A lowered procedure mentions the array types of the input's. -/
private theorem procArrayTys_lower (hc : RunCtx Γ) {p : Procedure} (hp : p ∈ Γ.procedures) :
    procArrayTys (lowerProc Γ p) = procArrayTys p := by
  simp only [procArrayTys, lowerProc]
  cases hpb : p.body with
  | none => rfl
  | some b =>
    simp only [Option.map_some, Option.getD_some]
    cases hv : b.hasVirtualCall
    · rw [lowerBody_of_not Γ hv]
    · have h := lowerBody_flatMap cmdArrayTys kills_cmdArrayTys Γ hv (hc.labels p hp b hpb)
      simp only [bodyArrayTys]
      exact congrArg _ (h.trans (by
        simp [initBlock, cmdArrayTys, baseArrayTys, mono, monoArrayTys, monoArrayTysList,
          arrayElem?]))

/-- The pass keeps the array types of the context. -/
theorem RunCtx.arrayTysKept (hc : RunCtx Γ) :
    ArrayTysKept (Cx Γ) ((Cx Γ).procedures.map (lowerProc Γ)) := by
  have key : ((Cx Γ).procedures.map (lowerProc Γ)).flatMap procArrayTys =
      (Cx Γ).procedures.flatMap procArrayTys := by
    rw [List.flatMap_map, List.flatMap_def, List.flatMap_def]
    exact congrArg List.flatten
      (List.map_congr_left fun p (hp : p ∈ (Cx Γ).procedures) => procArrayTys_lower hc hp)
  intro t
  simp only [arrayTys, key]

/-- The output's context closes heaps as the input's. -/
theorem RunCtx.heapClosed_eq (hc : RunCtx Γ) : HeapClosed (Cx' Γ) = HeapClosed (Cx Γ) := by
  rw [cx'_eq]; exact heapClosed_procs hc.arrayTysKept

/-- The output's context bounds the heaps of abstract calls as the input's. -/
theorem RunCtx.cortexGrows_eq (hc : RunCtx Γ) : CortexGrows (Cx' Γ) = CortexGrows (Cx Γ) := by
  rw [cx'_eq]; exact cortexGrows_procs hc.arrayTysKept

/-- An array type of the input's context is one of the output's. -/
theorem RunCtx.arrayTys_mem (hc : RunCtx Γ) {t : LMonoTy} (h : t ∈ arrayTys (Cx Γ)) :
    t ∈ arrayTys (Cx' Γ) := by
  rw [cx'_eq]; exact (hc.arrayTysKept t).2 h

end ArrayTys

/-! ## Stores and states -/

/-- `σ'` agrees with `σ` off the test variable. -/
@[expose] def Agree (σ σ' : Store) : Prop := ∀ y, y ≠ testId → σ' y = σ y

/-- The heap variable is not the test variable. -/
theorem heap_ne_test : heapIdent ≠ testId := by
  simp [heapIdent, testId, ident, testVar]

/-- The pass accepts only a program whose state-reading functions read no variable named like the
test variable or with it as the variable of a name of a time stamp. -/
theorem run_sfNoTest {Γ Γ' : UnorderedProgram} (h : run Γ = .ok Γ') : SfNoTest (Cx Γ) := by
  have hgl : ∀ f ∈ Γ.stateFunctions, ∀ g ∈ f.globals,
      g.1.name ≠ testVar ∧ stampVar? g.1.name ≠ some testVar := by
    unfold run at h
    split at h
    · cases h
    · rename_i hn
      intro f hf g hg
      refine ⟨fun he => hn ?_, fun he => hn ?_⟩ <;>
        exact List.any_eq_true.2 ⟨f, hf, List.any_eq_true.2 ⟨g, hg, by simp [he]⟩⟩
  intro n y hy
  cases n with
  | binder _ => rw [UnorderedProgram.sfReads_binder_mem hy]; exact notTest_heap
  | op n => ?_
  simp only [UnorderedProgram.sfReads] at hy
  cases hf : (Cx Γ).findStateFunc? n with
  | none => simp [hf] at hy
  | some f =>
    simp only [hf, Option.map_some, Option.getD_some, List.mem_cons, List.mem_map] at hy
    rcases hy with rfl | ⟨g, hg, rfl⟩
    · exact notTest_heap
    · exact notTest_of (hgl f (List.mem_of_find?_eq_some hf) g hg)

/-- A `StateName` (the heap variable, an `old` name or a snapshot name) is not the test
variable. -/
theorem StateName.ne_test {x : Core.CoreIdent} (h : StateName x) : x ≠ testId := by
  rcases h with rfl | ⟨t, y, ht, rfl⟩
  · exact heap_ne_test
  obtain ⟨z, hz⟩ := StateLabel.ident_eq_oldIdent ht y
  rw [hz]
  intro he
  have hn := congrArg (fun i : Core.CoreIdent => i.name.toList) he
  simp [oldIdent, Core.CoreIdent.mkOld, Core.CoreIdent.oldStr, testId, ident, testVar,
    String.toList_append] at hn

/-- A variable that the erasure of an expression that does not name the test variable reads is
not the test variable, when no call of a state-reading function reads it: it is a variable of the
expression, a `StateName`, or a variable that a call reads. -/
theorem SfNoTest.erase_ne {Γ₀ : UnorderedProgram} (hSF : SfNoTest Γ₀) {e : Expr}
    (he : ∀ x ∈ HasFvars.getFvars (P := CortexExpression) e, NotTest x) {x : Core.CoreIdent}
    (hx : x ∈ HasFvars.getFvars (P := Core.Expression) (eraseExpr Γ₀ e)) : x ≠ testId := by
  rcases LocExpr.hfvs_rd_sub _ e .current x ((CopyAssignedInputs.getFvars_eraseExpr Γ₀ e x).1 hx)
    with hx' | ⟨n, t, y, hy, rfl⟩
  · rcases LocExpr.hfvs_sub_or_old e .current x hx' with h | hs
    · exact (he x h).1
    · exact StateName.ne_test hs
  · by_cases ht : t = .current
    · subst ht; rw [StateLabel.ident_current]; exact (hSF n y hy).1
    · exact StateName.ne_test (.inr ⟨t, y, ht, rfl⟩)

/-- An expression that does not name the test variable has the same value in stores that agree
off it: its erasure reads its variables, `StateName`s and the variables that calls of
state-reading functions read, none of which is the test variable. -/
theorem eval_agree {Γ₀ : UnorderedProgram} {f : Fac} {σ σ' : Store} (hσ : Agree σ σ') {e : Expr}
    (hSF : SfNoTest Γ₀)
    (he : ∀ x ∈ HasFvars.getFvars (P := CortexExpression) e, NotTest x) :
    Core.Expression.eval f σ' (eraseExpr Γ₀ e) = Core.Expression.eval f σ (eraseExpr Γ₀ e) := by
  refine LExpr.denoteEval_congr (T := Core.CoreLParams) (M := f) _ fun x ty hx => hσ x ?_
  refine hSF.erase_ne he ?_
  simp only [HasFvars.getFvars]
  rw [getVars_eq_freeVars_idents]
  exact List.mem_map.2 ⟨_, hx, rfl⟩

/-- A variable that the erasure of an expression without a time binder whose names are `NotTest`
reads is `NotTest`, when the variables that calls of state-reading functions read are: it is a
variable of the expression, the heap variable, or a variable that a call reads. -/
theorem SfNoTest.erase_notTest {Γ₀ : UnorderedProgram} (hSF : SfNoTest Γ₀) {e : Expr}
    (hp : e.timePure = true)
    (he : ∀ x ∈ HasFvars.getFvars (P := CortexExpression) e, NotTest x) {x : Core.CoreIdent}
    (hx : x ∈ HasFvars.getFvars (P := Core.Expression) (eraseExpr Γ₀ e)) : NotTest x := by
  rcases LocExpr.hfvs_rd_sub_pure _ e x hp ((CopyAssignedInputs.getFvars_eraseExpr Γ₀ e x).1 hx)
    with hx' | ⟨n, hy⟩
  · rcases LocExpr.hfvs_sub e x hp hx' with h | rfl
    · exact he x h
    · exact notTest_heap
  · exact hSF n x hy

/-- The erasure of an expression without a time binder whose names are `NotTest` reads only
`NotTest` names, when the variables that calls of state-reading functions read are. -/
theorem SfNoTest.erased {Γ₀ : UnorderedProgram} (hSF : SfNoTest Γ₀) {e : Expr}
    (hp : e.timePure = true)
    (he : ∀ x ∈ HasFvars.getFvars (P := CortexExpression) e, NotTest x) : ErasedNoTest Γ₀ e :=
  fun x hx => hSF.erase_notTest hp he ((CopyAssignedInputs.getFvars_eraseExpr Γ₀ e x).2 hx)

/-- **An expression whose erasure reads only `NotTest` names has the same value in the stamped
stores (`Stamps.bind`) of stamps and stores that agree off the test variable.** -/
theorem eval_stamped {Γ₀ : UnorderedProgram} {f : Fac} {T T' : Stamps}
    (hT : T.Rel (EntryVals.AgreeOn (· ≠ testId)) T') {σ σ' : Store} (hσ : Agree σ σ')
    {e : Expr} (he : ErasedNoTest Γ₀ e) :
    Core.Expression.eval f (T'.bind σ') (eraseExpr Γ₀ e) =
      Core.Expression.eval f (T.bind σ) (eraseExpr Γ₀ e) := by
  refine LExpr.denoteEval_congr (T := Core.CoreLParams) (M := f) _ fun x ty hx => ?_
  have hn := he x ((CopyAssignedInputs.getFvars_eraseExpr Γ₀ e x).1 (by
    simp only [HasFvars.getFvars]
    rw [getVars_eq_freeVars_idents]
    exact List.mem_map.2 ⟨_, hx, rfl⟩))
  exact Stamps.bind_agreeOn hT hσ hn.1 fun z hz hzt => hn.2 (by rw [hz, hzt]; rfl)


/-- A Boolean of the factory `f`. -/
@[expose] def boolVal (f : Fac) (v : Bool) : SemValue := SemValue.ofBool f.model.tcInterp v

/-- The output's state `s'` simulates the input's `s`: the same factory, heap and exception, a
store that agrees off the test variable, an input store that does not bind it, in a lowered body
(`k`) an output store that binds it to a Boolean, and stamps whose states have the same heaps and
stores that agree off the test variable. -/
structure StRel (k : Bool) (s s' : CState) : Prop where
  factory : s'.env.factory = s.env.factory
  heap : s'.heap = s.heap
  agree : Agree s.env.store s'.env.store
  free : s.env.store testId = none
  test : k = true → ∃ v, s'.env.store testId = some (boolVal s.env.factory v)
  exn : s'.exn = s.exn
  times : s.times.Rel (EntryVals.AgreeOn (· ≠ testId)) s'.times

/-- Stamps are related to themselves. -/
theorem stampsRel_refl (T : Stamps) : T.Rel (EntryVals.AgreeOn (· ≠ testId)) T :=
  ⟨⟨rfl, fun _ _ => rfl⟩, fun l => by
    cases T.snapshots l <;> constructor <;> exact ⟨rfl, fun _ _ => rfl⟩⟩

/-- Related states with the same new heap are related. -/
theorem StRel.withHeap {k : Bool} {s s' : CState} (h : StRel k s s') (hp : SemValue) :
    StRel k { s with heap := hp } { s' with heap := hp } :=
  ⟨h.factory, rfl, h.agree, h.free, h.test, h.exn, h.times⟩

/-- Related states with the same new exception are related. -/
theorem StRel.withExn {k : Bool} {s s' : CState} (h : StRel k s s') (e : Option SemValue) :
    StRel k { s with exn := e } { s' with exn := e } :=
  ⟨h.factory, h.heap, h.agree, h.free, h.test, rfl, h.times⟩

/-- Writing a value to a name that is not the test variable in both states keeps them
related. -/
theorem StRel.write {k : Bool} {s s' : CState} (h : StRel k s s') {x : Core.Expression.Ident}
    (hx : x ≠ testId) (v : SemValue) :
    StRel k { s with env := { s.env with store := s.env.store.update x v } }
      { s' with env := { s'.env with store := s'.env.store.update x v } } := by
  refine ⟨h.factory, h.heap, fun y hy => ?_, ?_, fun hk => ?_, h.exn, h.times⟩
  · by_cases hyx : y = x
    · subst hyx; simp [SemanticStore.update]
    · simp only [SemanticStore.update, hyx, ↓reduceIte]; exact h.agree y hy
  · show (s.env.store.update x v) testId = none
    simp only [SemanticStore.update, Ne.symm hx, ↓reduceIte]; exact h.free
  · obtain ⟨w, hw⟩ := h.test hk
    exact ⟨w, by simp only [SemanticStore.update, Ne.symm hx, ↓reduceIte]; exact hw⟩

/-- Writing a Boolean to the test variable of the output keeps the states related. -/
theorem StRel.writeTest {k : Bool} {s s' : CState} (h : StRel k s s') (v : Bool) :
    StRel k s { s' with env := { s'.env with
      store := s'.env.store.update testId (boolVal s'.env.factory v) } } := by
  refine ⟨h.factory, h.heap, fun y hy => ?_, h.free, fun _ => ⟨v, ?_⟩, h.exn, h.times⟩
  · simp only [SemanticStore.update, hy, ↓reduceIte]; exact h.agree y hy
  · simp [SemanticStore.update, h.factory]

/-- Whether a command is a check: an assertion, a check-only assertion (`check`), an assumption
or a cover. -/
@[expose] def _root_.Cortex.IRCmd.isCheck : IRCmd → Bool
  | .cmd (.assert ..) | .cmd (.check ..) | .cmd (.assume ..) | .cmd (.cover ..) => true
  | _ => false

/-- The command `c` names only `NotTest` names, in its expressions, its updated and its declared
variables; its expressions have no time binder unless it is a check (`IRCmd.isCheck`), and their
erasures in the context `Γ₀` read only `NotTest` names. -/
@[expose] def NoTest (Γ₀ : UnorderedProgram) (c : IRCmd) : Prop :=
  (∀ e ∈ c.exprs, ∀ x ∈ HasFvars.getFvars (P := CortexExpression) e, NotTest x) ∧
  (∀ x ∈ c.updated, NotTest x) ∧ (∀ x ∈ c.declared, NotTest x) ∧
  (c.isCheck = false → c.exprs.all (·.timePure) = true) ∧ ∀ e ∈ c.exprs, ErasedNoTest Γ₀ e

/-- The expressions of a command that is no check and does not name the test variable have no
time binder. -/
theorem NoTest.pure {Γ₀ : UnorderedProgram} {c : IRCmd} (h : NoTest Γ₀ c)
    (hc : c.isCheck = false) : ∀ e ∈ c.exprs, e.timePure = true :=
  List.all_eq_true.1 (h.2.2.2.1 hc)

/-- A command whose expressions have no time binder and name only `NotTest` names, and whose
updated and declared variables are `NotTest`, is `NoTest`, when the variables that calls of
state-reading functions read are. -/
theorem NoTest.of_pure {Γ₀ : UnorderedProgram} (hSF : SfNoTest Γ₀) {c : IRCmd}
    (he : ∀ e ∈ c.exprs, ∀ x ∈ HasFvars.getFvars (P := CortexExpression) e, NotTest x)
    (hu : ∀ x ∈ c.updated, NotTest x) (hd : ∀ x ∈ c.declared, NotTest x)
    (hp : c.exprs.all (·.timePure) = true) : NoTest Γ₀ c :=
  ⟨he, hu, hd, fun _ => hp, fun e h => hSF.erased (List.all_eq_true.1 hp e h) (he e h)⟩

/-- A base command of the input is simulated by itself, from a store that agrees off the test
variable, when it does not name it; the stores change at most at a name that is not the test
variable, by the same value. No call of a state-reading function reads the test variable. -/
theorem baseCmd_sim {Γ : UnorderedProgram} {f : Fac} {σ σ' σ₁ : Store} {c : Cmd CortexExpression}
    (hSF : SfNoTest (Cx Γ))
    {evs : Trace Core.Expression}
    (h : EvalCmdE Core.Expression f σ (eraseCmd (Cx Γ) c) σ₁ evs) (hσ : Agree σ σ')
    (hok : NoTest (Cx Γ) (.cmd c)) :
    ∃ σ₁' evs', EvalCmdE Core.Expression f σ' (eraseCmd (Cx' Γ) c) σ₁' evs' ∧
      EvRel evs evs' ∧
      ((σ₁ = σ ∧ σ₁' = σ') ∨ ∃ x v, x ≠ testId ∧ σ₁ = σ.update x v ∧
        σ₁' = σ'.update x v) := by
  obtain ⟨hexp, hupd, hdec, -⟩ := hok
  rw [eraseCmd_eq]
  have hev : ∀ e, e ∈ IRCmd.exprs (.cmd c) →
      Core.Expression.eval f σ' (eraseExpr (Cx Γ) e) =
          Core.Expression.eval f σ (eraseExpr (Cx Γ) e) :=
    fun e he => eval_agree (hSF := hSF) hσ (hexp e he)
  have hsame : ∀ (l : String) (e : Expr) (md : MetaData Core.Expression)
      (mk : EventArg Core.Expression → Event Core.Expression),
      e ∈ IRCmd.exprs (.cmd c) →
      (mk = Event.check ∨ mk = Event.assume ∨ mk = Event.cover) →
      EvRel
        [mk { factory := f, store := σ, label := l, expr := eraseExpr (Cx Γ) e
              metadata := md }]
        [mk { factory := f, store := σ', label := l, expr := eraseExpr (Cx Γ) e
              metadata := md }] := by
    intro l e md mk he hmk
    rcases hmk with rfl | rfl | rfl <;>
      exact .cons ⟨rfl, rfl, trivial, rfl, rfl, hev e he⟩ .nil
  cases c with
  | init x ty e md =>
    have hx := (hdec x (by simp [IRCmd.declared])).1
    cases e with
    | det e =>
      cases h with
      | eval_init hv hi hty hvar =>
        obtain ⟨hn, rfl⟩ := initState_eq hi
        refine ⟨σ'.update x _, [], ?_, .nil, .inr ⟨x, _, hx, rfl, rfl⟩⟩
        exact .eval_init ((hev e (by simp [IRCmd.exprs])).trans hv)
          (initState_update _ ((hσ x hx).trans hn)) hty hvar
    | nondet =>
      cases h with
      | eval_init_unconstrained hi hty hvar =>
        obtain ⟨hn, rfl⟩ := initState_eq hi
        exact ⟨σ'.update x _, [], .eval_init_unconstrained
          (initState_update _ ((hσ x hx).trans hn)) hty hvar, .nil, .inr ⟨x, _, hx, rfl, rfl⟩⟩
  | set l e md =>
    cases l with
    | field _ _ | elem _ _ | stateAt _ _ =>
      cases h
      exact ⟨σ', _, .eval_assume, .cons ⟨rfl, rfl, trivial, rfl, rfl,
        LExpr.denoteEval_congr _ fun _ _ hx => by simp at hx⟩ .nil, .inl ⟨rfl, rfl⟩⟩
    | var x =>
      have hx := (hupd x (by simp [IRCmd.updated, Location.assigned])).1
      cases e with
      | det e =>
        cases h with
        | eval_set hv hu hst hvar =>
          obtain ⟨hs, rfl⟩ := updateState_eq hu
          obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hs
          exact ⟨σ'.update _ _, [], .eval_set
            ((hev e (by simp [IRCmd.exprs, Location.exprs])).trans hv)
            (updateState_update _ ((hσ _ hx).trans hw)) (storedTy_at hst (hσ _ hx)) hvar, .nil,
            .inr ⟨_, _, hx, rfl, rfl⟩⟩
      | nondet =>
        cases h with
        | eval_set_nondet hu hst hvar =>
          obtain ⟨hs, rfl⟩ := updateState_eq hu
          obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hs
          exact ⟨σ'.update _ _, [], .eval_set_nondet (updateState_update _ ((hσ _ hx).trans hw))
            (storedTy_at hst (hσ _ hx)) hvar, .nil, .inr ⟨_, _, hx, rfl, rfl⟩⟩
  | assert l e md =>
    cases h
    have hv := hev e (by simp [IRCmd.exprs])
    exact ⟨σ', _, .eval_assert, .cons ⟨rfl, rfl, trivial, rfl, rfl, hv⟩
      (.cons ⟨rfl, rfl, trivial, rfl, rfl, hv⟩ .nil), .inl ⟨rfl, rfl⟩⟩
  | check l e md =>
    cases h
    exact ⟨σ', _, .eval_check, hsame l e _ _ (by simp [IRCmd.exprs]) (.inl rfl), .inl ⟨rfl, rfl⟩⟩
  | assume l e md =>
    cases h
    exact ⟨σ', _, .eval_assume, hsame l e _ _ (by simp [IRCmd.exprs]) (.inr (.inl rfl)),
      .inl ⟨rfl, rfl⟩⟩
  | cover l e md =>
    cases h
    exact ⟨σ', _, .eval_cover, hsame l e _ _ (by simp [IRCmd.exprs]) (.inr (.inr rfl)),
      .inl ⟨rfl, rfl⟩⟩

/-! ## The goals of the simulation -/

/-- A call of the input from `s` is simulated by the same call in the output from a related
state, to a related state, which records the same exception. -/
@[expose] def CallGoal (Γ : UnorderedProgram) (s : CState) (lhs : List Core.Expression.Ident)
    (n : ProcName) (args : List Expr) (md : MD) (s₁ : CState) (evs : Trace Core.Expression) :
    Prop :=
  ∀ k s', (∀ x ∈ lhs, NotTest x) →
    (∀ e ∈ args, ∀ x ∈ HasFvars.getFvars (P := CortexExpression) e, NotTest x) → StRel k s s' →
    ∃ s₁' evs', CallProc (Cx' Γ) s' lhs n args md s₁' evs' ∧ EvRel evs evs' ∧ StRel k s₁ s₁'

/-- A command of the input from `s` that is no virtual call is simulated by itself in the output
from a related state, to a related state, which records the same exception; a virtual call
evaluates its receiver to a value of a class, emits the checks of its arguments and runs the call
of the procedure it dispatches to (`CallGoal`). -/
@[expose] def CmdGoal (Γ : UnorderedProgram) (s : CState) (c : IRCmd) (s₁ : CState)
    (evs : Trace Core.Expression) : Prop :=
  (c.isVirtualCall = false → ∀ k s', NoTest (Cx Γ) c → StRel k s s' →
    ∃ s₁' evs', EvalIRCmd (Cx' Γ) s' c s₁' evs' ∧ EvRel evs evs' ∧ StRel k s₁ s₁') ∧
  (∀ lhs owner meth args md, c = .virtualCall lhs owner meth args md →
    ∃ r rs v t evs₁, args = r :: rs ∧ ceval (Cx Γ) s.env.factory s.env.store r = some v ∧
      semDynTy (Cx Γ) s.env.factory v = some t ∧
      evs = stateCheckEvents (Cx Γ) (callPreChecks (Cx Γ) (implName owner meth) args md) s ++
        evs₁ ∧
      CallGoal Γ s lhs ((Cx Γ).dispatch owner meth t) args md s₁ evs₁)

/-- The output's result of a body simulates the input's: both return normally, or both end with
the same exception, in related states. -/
@[expose] def ResRel : RunResult → RunResult → Prop
  | .returned s, .returned s' => ∃ k, StRel k s s'
  | .raised s v, .raised s' v' => v' = v ∧ ∃ k, StRel k s s'
  | _, _ => False

/-- A run of a body of a procedure of the input, from an entry state that records no exception
and does not bind the test variable, is simulated by a run of the lowered procedure from the same
state, to a related result. -/
@[expose] def BodyGoal (Γ : UnorderedProgram) (p : Procedure) (s₀ : CState)
    (evs : Trace Core.Expression) (r : RunResult) : Prop :=
  p ∈ Γ.procedures → s₀.exn = none → s₀.env.store testId = none →
    ∃ r' evs', RunBody (Cx' Γ) (lowerProc Γ p) s₀ evs' r' ∧ EvRel evs evs' ∧ ResRel r r'

/-! ## Commands -/

section Cmds

variable {Γ : UnorderedProgram}

/-- The goal of a command that is no virtual call. -/
private theorem cmdGoal_of {s s₁ : CState} {c : IRCmd} {evs : Trace Core.Expression}
    (hc : ∀ lhs owner meth args md, c ≠ .virtualCall lhs owner meth args md)
    (h : ∀ k s', NoTest (Cx Γ) c → StRel k s s' →
      ∃ s₁' evs', EvalIRCmd (Cx' Γ) s' c s₁' evs' ∧ EvRel evs evs' ∧ StRel k s₁ s₁') :
    CmdGoal Γ s c s₁ evs :=
  ⟨fun _ => h, fun lhs owner meth args md he => absurd he (hc lhs owner meth args md)⟩

/-- An expression of a command that does not name the test variable has the same value in
related states. No call of a state-reading function reads the test variable. -/
theorem ceval_rel {k : Bool} {s s' : CState} (hst : StRel k s s') {e : Expr}
    (hSF : SfNoTest (Cx Γ))
    (he : ∀ x ∈ HasFvars.getFvars (P := CortexExpression) e, NotTest x) :
    ceval (Cx' Γ) s'.env.factory s'.env.store e = ceval (Cx Γ) s.env.factory s.env.store e := by
  rw [ceval_eq, hst.factory, ceval]
  exact eval_agree (hSF := hSF) hst.agree he

/-- A base command of the input is simulated (`CmdGoal`). No call of a state-reading function reads
the test variable. -/
theorem cmdGoal_base {s s₁ : CState} {c : Cmd CortexExpression} {evs : Trace Core.Expression}
    (hSF : SfNoTest (Cx Γ))
    (h : EvalCState s.env.factory s (eraseCmd (Cx Γ) c) s₁ evs)
    (hsafe : ∀ x v, s₁.env.store x = some v → s.env.store x ≠ some v →
      WriteSafe s.env.factory s.heap v)
    (hr : (eraseCmd (Cx Γ) c).readsHeap = false) (hn : NoLocWrite c)
    (hrd : cmdHasRead c (Cx Γ).sfReads = false ∨ s.env.store heapIdent ≠ none) :
    CmdGoal Γ s (.cmd c) s₁ evs := by
  refine cmdGoal_of (fun _ _ _ _ _ => nofun) fun k s' hok hst => ?_
  obtain ⟨σ₁, hE, rfl⟩ := evalCState_iff.1 h
  obtain ⟨σ₁', evs', hE', hrel, hw⟩ := baseCmd_sim (hSF := hSF) hE hst.agree hok
  rw [← hst.factory] at hE'
  refine ⟨_, _, .baseState (evalCState_iff.2 ⟨_, hE', rfl⟩) (fun z w hz hzn => ?_)
    (by rw [eraseCmd_eq]; exact hr) hn (by rw [hst.agree _ heap_ne_test, sfReads_eq]; exact hrd),
    hrel, ?_⟩
  · rcases hw with ⟨-, rfl⟩ | ⟨x, v, hx, rfl, rfl⟩
    · exact absurd hz hzn
    · by_cases hzx : z = x
      · subst hzx
        simp only [SemanticStore.update, ↓reduceIte, Option.some.injEq] at hz
        subst hz
        rw [hst.factory, hst.heap]
        refine hsafe z _ (by simp [SemanticStore.update]) fun he => hzn ?_
        exact (hst.agree z hx).trans he
      · simp only [SemanticStore.update, hzx, ↓reduceIte] at hz
        exact absurd hz hzn
  · rcases hw with ⟨rfl, rfl⟩ | ⟨x, v, hx, rfl, rfl⟩
    · exact hst
    · exact hst.write hx v

/-- The stores with `$heap` bound to a heap agree off the test variable when the stores do. -/
theorem heapStore_agree {σ σ' : Store} (hσ : Agree σ σ') (h : SemValue) :
    Agree (heapStore σ h) (heapStore σ' h) :=
  fun y hy => by simp only [Sem.heapStore, hσ y hy]

/-- A check of the input that reads `$heap` is simulated (`CmdGoal`), in the stamped stores
(`CState.checkStore`) of the stores with `$heap` bound to the common heap, which agree off the
test variable and its stamp names. -/
theorem cmdGoal_check {s : CState} {c : Cmd CortexExpression} {σ : Store}
    {evs : Trace Core.Expression} (hr : (eraseCmd (Cx Γ) c).readsHeap = true)
    (h : EvalCmdE Core.Expression s.env.factory (s.checkStore (heapStore s.env.store s.heap))
      (eraseCmd (Cx Γ) c) σ evs) :
    CmdGoal Γ s (.cmd c) s evs := by
  refine cmdGoal_of (fun _ _ _ _ _ => nofun) fun k s' hok hst => ?_
  have hag : Agree (heapStore s.env.store s.heap) (heapStore s'.env.store s'.heap) := by
    rw [hst.heap]; exact heapStore_agree hst.agree s.heap
  obtain ⟨-, evs', hE', hrel⟩ := evalCmdE_check_congr (σ' := s'.checkStore
    (heapStore s'.env.store s'.heap)) h hr fun l e md hc => by
      cases c with
      | init => simp [eraseCmd, Cmd.readsHeap] at hr
      | set x => cases x <;> simp [eraseCmd, Cmd.readsHeap, HasFvars.getFvars] at hr
      | _ =>
        simp only [eraseCmd] at hc
        rcases hc with hc | hc | hc | hc <;> cases hc <;>
          exact eval_stamped hst.times hag (hok.2.2.2.2 _ (.head _))
  rw [← hst.factory] at hE'
  exact ⟨_, _, .check (by rw [eraseCmd_eq]; exact hr) (by rw [eraseCmd_eq]; exact hE'), hrel, hst⟩

/-- The views of related states agree off the test variable. -/
theorem StRel.view_agree {k : Bool} {s s' : CState} (hst : StRel k s s') :
    Agree s.view s'.view := fun y hy => by
  simp only [CState.view, hst.heap, hst.agree y hy]

/-- The test variable reads in a view as in the store. -/
theorem view_test (s : CState) : s.view testId = s.env.store testId := by
  simp [CState.view, Ne.symm heap_ne_test]

/-- A base command of the input that reads a location that is not a variable is simulated
(`CmdGoal`), in the views of the states. No call of a state-reading function reads the test
variable. -/
theorem cmdGoal_baseHeap {s : CState} {c : Cmd CortexExpression} {σ₁ : Store}
    (hSF : SfNoTest (Cx Γ))
    {evs : Trace Core.Expression} (hrd : cmdHasRead c (Cx Γ).sfReads = true)
    (hnone : s.env.store heapIdent = none)
    (h : EvalCmdE Core.Expression s.env.factory s.view (eraseCmd (Cx Γ) c) σ₁ evs)
    (hsafe : ∀ x v, σ₁ x = some v → s.view x ≠ some v → WriteSafe s.env.factory s.heap v)
    (hn : NoLocWrite c) (hr : (eraseCmd (Cx Γ) c).readsHeap = false) :
    CmdGoal Γ s (.cmd c) { s with env := { s.env with store := s.unview σ₁ } } evs := by
  refine cmdGoal_of (fun _ _ _ _ _ => nofun) fun k s' hok hst => ?_
  have hv := hst.view_agree
  obtain ⟨σ₁', evs', hE', hrel, hw⟩ := baseCmd_sim (hSF := hSF) h hv hok
  rw [← hst.factory] at hE'
  have hth : testId ≠ heapIdent := Ne.symm heap_ne_test
  refine ⟨_, _, .baseHeap (by rw [sfReads_eq]; exact hrd)
    (by rw [hst.agree _ heap_ne_test]; exact hnone) hE'
    (fun z w hz hzn => ?_) hn (by rw [eraseCmd_eq]; exact hr), hrel,
    ⟨hst.factory, hst.heap, fun y hy => ?_, ?_, fun hk => ?_, hst.exn, hst.times⟩⟩
  · rcases hw with ⟨-, rfl⟩ | ⟨x, v, hx, rfl, rfl⟩
    · exact absurd hz hzn
    · by_cases hzx : z = x
      · subst hzx
        simp only [SemanticStore.update, ↓reduceIte, Option.some.injEq] at hz
        subst hz
        rw [hst.factory, hst.heap]
        exact hsafe z _ (by simp [SemanticStore.update]) fun he => hzn ((hv z hx).trans he)
      · simp only [SemanticStore.update, hzx, ↓reduceIte] at hz
        exact absurd hz hzn
  · simp only [CState.unview]
    split
    · exact hst.agree y hy
    · rcases hw with ⟨rfl, rfl⟩ | ⟨x, v, hx, rfl, rfl⟩
      · exact hv y hy
      · by_cases hyx : y = x
        · subst hyx; simp [SemanticStore.update]
        · simp only [SemanticStore.update, hyx, ↓reduceIte]; exact hv y hy
  · simp only [CState.unview, hth, ↓reduceIte]
    rcases hw with ⟨rfl, -⟩ | ⟨x, v, hx, rfl, -⟩
    · rw [view_test]; exact hst.free
    · simp only [SemanticStore.update, Ne.symm hx, ↓reduceIte]
      rw [view_test]; exact hst.free
  · obtain ⟨u, hu⟩ := hst.test hk
    refine ⟨u, ?_⟩
    simp only [CState.unview, hth, ↓reduceIte]
    rcases hw with ⟨-, rfl⟩ | ⟨x, v, hx, -, rfl⟩
    · rw [view_test]; exact hu
    · simp only [SemanticStore.update, Ne.symm hx, ↓reduceIte]
      rw [view_test]; exact hu

/-- A write of a location of the input that is not a variable is simulated (`CmdGoal`). No call
of a state-reading function reads the test variable. -/
theorem cmdGoal_setLoc {s s₁ : CState} {loc : Location} {rhs : ExprOrNondet CortexExpression}
    (hSF : SfNoTest (Cx Γ))
    {md : MD} (hn : CortexExpression.toIdent? loc = none)
    (h : EvalCLoc (Cx Γ) s.env.factory s (.set loc rhs md) s₁ []) :
    CmdGoal Γ s (.cmd (.set loc rhs md)) s₁ [] := by
  refine cmdGoal_of (fun _ _ _ _ _ => nofun) fun k s' hok hst => ?_
  have hev : ∀ e, e ∈ IRCmd.exprs (.cmd (.set loc rhs md)) → ∀ {v},
      ceval (Cx Γ) s.env.factory s.view e = some v →
      ceval (Cx' Γ) s'.env.factory s'.view e = some v := fun e he v hv' => by
    rw [ceval_eq, hst.factory, ceval]
    exact (eval_agree (hSF := hSF) hst.view_agree (hok.1 e he)).trans hv'
  have hw : ∀ {v}, CState.WriteLoc (Cx Γ) s.env.factory s loc v s₁ →
      ∃ s₁', CState.WriteLoc (Cx' Γ) s'.env.factory s' loc v s₁' ∧ StRel k s₁ s₁' := by
    intro v hw
    cases hw with
    | field a b c d e g k' =>
      have a' := hev _ (by cases rhs <;> simp [IRCmd.exprs, Location.exprs]) a
      rw [← hst.factory] at b d e g k'
      rw [← hst.heap] at b d g
      rw [← fieldMonoTy_eq] at e g
      rw [← checkedConstraint_eq] at k'
      exact ⟨_, .field a' b (findField_eq ▸ c) d e g k', hst.withHeap _⟩
  rcases h with hb | ⟨_, he, hwr, hwf⟩ | ⟨_, hwr, hwf⟩
  · exact (EvalCmdStateE.not_set_loc hn hb).elim
  · obtain ⟨s₁', hw', hrel⟩ := hw hwr
    rw [← hst.factory] at hwf
    exact ⟨s₁', [], .setLoc hn (.eval_set_loc hn (hev _ (by simp [IRCmd.exprs]) he) hw' hwf),
      .nil, hrel⟩
  · obtain ⟨s₁', hw', hrel⟩ := hw hwr
    rw [← hst.factory] at hwf
    exact ⟨s₁', [], .setLoc hn (.eval_set_loc_nondet hn hw' hwf), .nil, hrel⟩

/-- A call command of the input is simulated (`CmdGoal`), when its call is (`CallGoal`). -/
theorem cmdGoal_call {s s₁ : CState} {lhs : List Core.Expression.Ident} {n : ProcName}
    {args : List Expr} {md : MD} {evs : Trace Core.Expression}
    (ih : CallGoal Γ s lhs n args md s₁ evs) :
    CmdGoal Γ s (.call lhs n args md) s₁ evs := by
  refine cmdGoal_of (fun _ _ _ _ _ => nofun) fun k s' hok hst => ?_
  obtain ⟨s₁', evs', hcall, hrel, hst'⟩ := ih k s' (fun x hx => hok.2.1 x hx)
    (fun e he => hok.1 e he) hst
  exact ⟨s₁', evs', .call hcall, hrel, hst'⟩

/-- A write of a value to a name that is not the test variable is simulated by the same write,
to related states with the same heap after. -/
theorem write_sim {k : Bool} {s s' : CState} (hrel : StRel k s s')
    {x : Core.Expression.Ident} (hx : NotTest x) {w : SemValue} {σ₁ : Store}
    (hst : HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory s.env.store x w)
    (hu : UpdateState Core.Expression s.env.store x w σ₁) :
    ∃ σ₁', HasVal.valueOfStoredTy (P := Core.Expression) s'.env.factory s'.env.store x w ∧
      UpdateState Core.Expression s'.env.store x w σ₁' ∧
      StRel k { s with env := { s.env with store := σ₁ } }
        { s' with env := { s'.env with store := σ₁' } } := by
  obtain ⟨hs, rfl⟩ := updateState_eq hu
  obtain ⟨u, hu'⟩ := Option.isSome_iff_exists.1 hs
  exact ⟨_, by rw [hrel.factory]; exact storedTy_at hst (hrel.agree x hx.1),
    updateState_update _ ((hrel.agree x hx.1).trans hu'), hrel.write hx.1 w⟩

/-- An expression that does not name the test variable evaluates alike in stores that agree off
it. No call of a state-reading function reads the test variable. -/
private theorem ceval_agree {Γ₀ : UnorderedProgram} {f : Fac} {σ σ' : Store} (hσ : Agree σ σ')
    (hSF : SfNoTest Γ₀)
    {e : Expr} (he : ∀ x ∈ HasFvars.getFvars (P := CortexExpression) e, NotTest x) :
    ceval Γ₀ f σ' e = ceval Γ₀ f σ e :=
  eval_agree (hSF := hSF) hσ he

/-- A witness of a constrained type does not name the test variable. -/
private theorem RunCtx.witness_ne (hc : RunCtx Γ) {c : ConstrainedDecl}
    (hcm : c ∈ (Cx Γ).constrained) {e : Expr} (hw : c.witness = some e) :
    ∀ x ∈ HasFvars.getFvars (P := CortexExpression) e, NotTest x := fun x hx =>
  notTest_of (hc.names x.name (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2
    ⟨c, hcm, by simpa only [hw, Option.map_some, Option.getD_some] using
      List.mem_map.2 ⟨x, hx, rfl⟩⟩))))

/-- An initializer found in a list is one of its expressions. -/
private theorem lookup_mem {r : FieldRef} {e : Expr} :
    ∀ {inits : List (FieldRef × Expr)}, inits.lookup r = some e → e ∈ inits.map Prod.snd
  | [], h => by cases h
  | (a, e') :: inits, h => by
    simp only [List.lookup_cons] at h
    split at h
    · cases h; exact .head _
    · exact .tail _ (lookup_mem h)

/-- The field writes of an allocation whose initializers do not name the test variable are the
same in a store that agrees off it. -/
private theorem RunCtx.newWrites_agree (hc : RunCtx Γ) {f : Fac} {σ σ' : Store}
    (hσ : Agree σ σ') {h o : SemValue} {inits : List (FieldRef × Expr)}
    (hfv : ∀ e ∈ inits.map Prod.snd, ∀ x ∈ HasFvars.getFvars (P := CortexExpression) e,
      NotTest x) :
    ∀ {fs : List (FieldRef × FieldDecl)} {h₁ h' : SemValue},
      NewWrites (Cx Γ) f σ h o inits fs h₁ h' → NewWrites (Cx Γ) f σ' h o inits fs h₁ h'
  | [], _, _, hw => hw
  | (r, d) :: fs, _, _, ⟨e, w, h₂, hfd, hie, hev, hs, hty, hwr, hrest⟩ => by
    exact ⟨e, w, h₂, hfd, hie, (ceval_agree (hSF := hc.sfNoTest) hσ (hfv _ (lookup_mem hie))).trans
        hev, hs, hty, hwr,
      hc.newWrites_agree hσ hfv hrest⟩

/-- The events of an element access of an array and at an index that do not name the test variable
are related in states that agree off it. No call of a state-reading function reads the test
variable. -/
private theorem boundsEvents_rel {k : Bool} {s s' : CState} (hrel : StRel k s s') {a i : Expr}
    (hSF : SfNoTest (Cx Γ))
    (ha : ∀ x ∈ HasFvars.getFvars (P := CortexExpression) a, NotTest x)
    (hi : ∀ x ∈ HasFvars.getFvars (P := CortexExpression) i, NotTest x) (f : Fac) (md : MD) :
    EvRel (boundsEvents (Cx Γ) f s.env.store s.heap a i md)
      (boundsEvents (Cx' Γ) f s'.env.store s'.heap a i md) := by
  rw [boundsEvents_eq, hrel.heap]
  refine .cons ⟨rfl, rfl, trivial, rfl, rfl,
    eval_agree (hSF := hSF) (heapStore_agree hrel.agree _) fun x hx => ?_⟩ .nil
  rcases CopyAssignedInputs.inBoundsT_fv hx with hn | hn
  · exact ha x hn
  · exact hi x hn

/-- The events of checks that do not name the test variable are related in stores that agree off
it. No call of a state-reading function reads the test variable. -/
private theorem checkEvents_agree {cs : List (Cmd CortexExpression)}
    (hSF : SfNoTest (Cx Γ))
    (hok : ∀ c ∈ cs, NoTest (Cx Γ) (.cmd c)) (f : Fac) {ρ ρ' : Store} (hρ : Agree ρ ρ') :
    EvRel (checkEvents (Cx Γ) cs f ρ) (checkEvents (Cx' Γ) cs f ρ') := by
  rw [checkEvents_eq]
  induction cs with
  | nil => exact .nil
  | cons c cs ih =>
    refine EvRel.append ?_ (ih fun c hc => hok c (.tail _ hc))
    have he := fun e he => eval_agree (hSF := hSF) (Γ₀ := Cx Γ) (f := f) hρ ((hok c (.head _)).1 e
        he)
    cases c
    case set l _ _ =>
      cases l <;> simp only [eraseCmd, Cmd.emittedEvents] <;>
        first | exact .nil | exact .cons ⟨rfl, rfl, trivial, rfl, rfl,
          LExpr.denoteEval_congr (T := Core.CoreLParams) (M := f) _ fun _ _ h => by simp at h⟩ .nil
    all_goals simp only [eraseCmd, Cmd.emittedEvents] <;>
      first
        | exact .nil
        | exact .cons ⟨rfl, rfl, trivial, rfl, rfl, he _ (.head _)⟩ .nil
        | exact .cons ⟨rfl, rfl, trivial, rfl, rfl, he _ (.head _)⟩
            (.cons ⟨rfl, rfl, trivial, rfl, rfl, he _ (.head _)⟩ .nil)

/-- An allocation of the input is simulated (`CmdGoal`). -/
theorem cmdGoal_new (hc : RunCtx Γ) {s : CState} {x : Core.Expression.Ident} {ty : TypeName}
    {inits : List (FieldRef × Expr)} {md : MD} {cd : CompositeDecl} {v h₁ h' : SemValue}
    {σ' : Store}
    (hcd : (Cx Γ).findComposite? ty = some cd) (hn : NewObj s.env.factory s.heap ty v h₁)
    (hw : NewWrites (Cx Γ) s.env.factory s.env.store s.heap v inits (listedFields (Cx Γ) ty inits)
      h₁ h')
    (hst : HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory s.env.store x v)
    (hu : UpdateState Core.Expression s.env.store x v σ')
    (hov : ObjConstrained (Cx Γ) s.env.factory h' v) :
    CmdGoal Γ s (.new x ty inits md) { s with env := { s.env with store := σ' }, heap := h' }
      [] := by
  refine cmdGoal_of (fun _ _ _ _ _ => nofun) fun k s' hok hrel => ?_
  obtain ⟨σ₁', hst', hu', hrel'⟩ := write_sim hrel (hok.2.1 x (.head _)) hst hu
  have hw' := hc.newWrites_agree hrel.agree (fun e he => hok.1 e he) hw
  rw [← hrel.factory, ← hrel.heap] at hn hw'
  rw [← newWrites_eq, ← listedFields_eq] at hw'
  rw [← hrel.factory, ← objConstrained_eq] at hov
  exact ⟨_, [], .new hcd hn hw' hst' hu' hov, .nil, hrel'.withHeap h'⟩

/-- A type test of the input is simulated (`CmdGoal`). No call of a state-reading function reads the
test variable. -/
theorem cmdGoal_instanceOf {s : CState} {x : Core.Expression.Ident} {obj : Expr} {ty : LTy}
    (hSF : SfNoTest (Cx Γ))
    {md : MD} {v : SemValue} {mty : LMonoTy} {b : Bool} {σ' : Store}
    (hm : LTy.toMonoType? ty = some mty)
    (hv : ceval (Cx Γ) s.env.factory s.env.store obj = some v)
    (htt : TypeTest (Cx Γ) s.env.factory v mty b)
    (hst : HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory s.env.store x
      (SemValue.ofBool s.env.factory.model.tcInterp b))
    (hu : UpdateState Core.Expression s.env.store x
      (SemValue.ofBool s.env.factory.model.tcInterp b) σ') :
    CmdGoal Γ s (.instanceOf x obj ty md) { s with env := { s.env with store := σ' } } [] := by
  refine cmdGoal_of (fun _ _ _ _ _ => nofun) fun k s' hok hrel => ?_
  obtain ⟨σ₁', hst', hu', hrel'⟩ := write_sim hrel (hok.2.1 x (.head _)) hst hu
  have hv' := (ceval_rel (hSF := hSF) hrel (hok.1 obj (.head _))).trans hv
  rw [← hrel.factory, ← typeTest_eq] at htt
  rw [← hrel.factory] at hst' hu'
  exact ⟨_, [], .instanceOf hm hv' htt hst' hu', .nil, hrel'⟩

/-- An array allocation of the input is simulated (`CmdGoal`). -/
theorem cmdGoal_newArray (hc : RunCtx Γ) {s : CState} {x : Core.Expression.Ident} {ety : LTy}
    {len : Expr} {md : MD} {t : LMonoTy} {n v h' : SemValue} {σ' : Store}
    (hm : LTy.toMonoType? ety = some t)
    (hat : arrayTy t ∈ arrayTys (Cx Γ)) (hin : ElemInhabited (Cx Γ) s.env.factory t)
    (hl : ceval (Cx Γ) s.env.factory s.env.store len = some n) (hn : IsOfTy s.env.factory n .int)
    (hna : NewArr (Cx Γ) s.env.factory s.heap t n v h')
    (hst : HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory s.env.store x v)
    (hu : UpdateState Core.Expression s.env.store x v σ') :
    CmdGoal Γ s (.newArray x ety len md) { s with env := { s.env with store := σ' }, heap := h' }
      (negLenEvents (Cx Γ) s.env.factory n md) := by
  refine cmdGoal_of (fun _ _ _ _ _ => nofun) fun k s' hok hrel => ?_
  obtain ⟨σ₁', hst', hu', hrel'⟩ := write_sim hrel (hok.2.1 x (.head _)) hst hu
  have hl' := (ceval_rel (hSF := hc.sfNoTest) hrel (hok.1 len (.head _))).trans hl
  have hna' : NewArr (Cx' Γ) s.env.factory s.heap t n v h' := by
    simp only [NewArr, hc.heapClosed_eq] at hna ⊢; exact hna
  rw [← hrel.factory, ← hrel.heap] at hna'
  rw [← hrel.factory, ← elemInhabited_eq] at hin
  rw [← hrel.factory] at hn
  refine ⟨_, _, .newArray hm (hc.arrayTys_mem hat) hin hl' hn hna' hst' hu', ?_,
    hrel'.withHeap h'⟩
  rw [negLenEvents_eq, hrel.factory]
  exact EvRel.refl _

/-- An element read of the input is simulated (`CmdGoal`). -/
theorem cmdGoal_readElem (hc : RunCtx Γ) {s : CState} {x : Core.Expression.Ident}
    {arr idx : Expr} {ety : LTy} {md : MD} {a i : SemValue} {t : LMonoTy} {w : SemValue}
    {σ' : Store}
    (ha : ceval (Cx Γ) s.env.factory s.env.store arr = some a)
    (hal : apiHolds s.env.factory [("$h", s.heap), ("$o", a)]
      (allocatedT (apiVar "$h") (apiVar "$o")))
    (hi : ceval (Cx Γ) s.env.factory s.env.store idx = some i) (hit : IsOfTy s.env.factory i .int)
    (hm : LTy.toMonoType? ety = some t) (hat : arrayTy t ∈ arrayTys (Cx Γ))
    (hrd : apiEval s.env.factory [("$h", s.heap), ("$o", a), ("$i", i)]
      (elemReadT (eraseMono (Cx Γ) t)) = some w)
    (hst : HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory s.env.store x w)
    (hu : UpdateState Core.Expression s.env.store x w σ') :
    CmdGoal Γ s (.readElem x arr idx ety md) { s with env := { s.env with store := σ' } }
      (boundsEvents (Cx Γ) s.env.factory s.env.store s.heap arr idx md) := by
  refine cmdGoal_of (fun _ _ _ _ _ => nofun) fun k s' hok hrel => ?_
  obtain ⟨σ₁', hst', hu', hrel'⟩ := write_sim hrel (hok.2.1 x (.head _)) hst hu
  have ha' := (ceval_rel (hSF := hc.sfNoTest) hrel (hok.1 arr (.head _))).trans ha
  have hi' := (ceval_rel (hSF := hc.sfNoTest) hrel (hok.1 idx (.tail _ (.head _)))).trans hi
  rw [← hrel.factory, ← hrel.heap] at hal hrd
  rw [← hrel.factory] at hit
  rw [← eraseMono_eq] at hrd
  refine ⟨_, _, .readElem ha' hal hi' hit hm (hc.arrayTys_mem hat) hrd hst' hu', ?_, hrel'⟩
  rw [hrel.factory]
  exact boundsEvents_rel (hSF := hc.sfNoTest) hrel (hok.1 arr (.head _)) (hok.1 idx (.tail _ (.head
      _))) _ md

/-- An element write of the input is simulated (`CmdGoal`). -/
theorem cmdGoal_writeElem (hc : RunCtx Γ) {s : CState} {arr idx rhs : Expr} {ety : LTy}
    {md : MD} {a i w : SemValue} {t : LMonoTy} {h' : SemValue}
    (hco : ∀ e, (∀ x ∈ HasFvars.getFvars (P := CortexExpression) e, NotTest x) →
      e.timePure = true → ∀ c ∈ checkOf (Cx Γ) true (mangle t) e md, NoTest (Cx Γ) (.cmd c))
    (ha : ceval (Cx Γ) s.env.factory s.env.store arr = some a)
    (hal : apiHolds s.env.factory [("$h", s.heap), ("$o", a)]
      (allocatedT (apiVar "$h") (apiVar "$o")))
    (hi : ceval (Cx Γ) s.env.factory s.env.store idx = some i) (hit : IsOfTy s.env.factory i .int)
    (hw : ceval (Cx Γ) s.env.factory s.env.store rhs = some w)
    (hsafe : SafeRef s.env.factory s.heap w)
    (hm : LTy.toMonoType? ety = some t) (hat : arrayTy t ∈ arrayTys (Cx Γ))
    (hwt : IsOfTy s.env.factory w (eraseMono (Cx Γ) t))
    (hwr : apiEval s.env.factory [("$h", s.heap), ("$o", a), ("$i", i), ("$w", w)]
      (elemWriteT (eraseMono (Cx Γ) t)) = some h') :
    CmdGoal Γ s (.writeElem arr idx rhs ety md) { s with heap := h' }
      (boundsEvents (Cx Γ) s.env.factory s.env.store s.heap arr idx md ++
        checkEvents (Cx Γ) (checkOf (Cx Γ) true (mangle t) rhs md)
          s.env.factory (heapStore s.env.store s.heap)) := by
  refine cmdGoal_of (fun _ _ _ _ _ => nofun) fun k s' hok hrel => ?_
  have ha' := (ceval_rel (hSF := hc.sfNoTest) hrel (hok.1 arr (.head _))).trans ha
  have hi' := (ceval_rel (hSF := hc.sfNoTest) hrel (hok.1 idx (.tail _ (.head _)))).trans hi
  have hw' := (ceval_rel (hSF := hc.sfNoTest) hrel (hok.1 rhs (.tail _ (.tail _ (.head _))))).trans
      hw
  rw [← hrel.factory, ← hrel.heap] at hal hwr hsafe
  rw [← hrel.factory] at hit hwt
  rw [← eraseMono_eq] at hwr hwt
  refine ⟨_, _, .writeElem ha' hal hi' hit hw' hsafe hm (hc.arrayTys_mem hat) hwt hwr, ?_,
    hrel.withHeap h'⟩
  rw [checkOf_eq, hrel.factory]
  refine (boundsEvents_rel (hSF := hc.sfNoTest) (Γ := Γ) hrel (hok.1 arr (.head _))
    (hok.1 idx (.tail _ (.head _))) _ md).append (checkEvents_agree (hSF := hc.sfNoTest) (Γ := Γ)
      (hco _ (hok.1 rhs (.tail _ (.tail _ (.head _))))
        (hok.pure rfl rhs (.tail _ (.tail _ (.head _))))) _ ?_)
  rw [hrel.heap]
  exact heapStore_agree hrel.agree _

/-- An array length read of the input is simulated (`CmdGoal`). No call of a state-reading function
reads the test variable. -/
theorem cmdGoal_arrayLength {s : CState} {x : Core.Expression.Ident} {arr : Expr} {md : MD}
    (hSF : SfNoTest (Cx Γ))
    {a n : SemValue} {σ' : Store}
    (ha : ceval (Cx Γ) s.env.factory s.env.store arr = some a)
    (hal : apiHolds s.env.factory [("$h", s.heap), ("$o", a)]
      (allocatedT (apiVar "$h") (apiVar "$o")))
    (hn : apiEval s.env.factory [("$h", s.heap), ("$o", a)] lengthReadT = some n)
    (hst : HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory s.env.store x n)
    (hu : UpdateState Core.Expression s.env.store x n σ') :
    CmdGoal Γ s (.arrayLength x arr md) { s with env := { s.env with store := σ' } } [] := by
  refine cmdGoal_of (fun _ _ _ _ _ => nofun) fun k s' hok hrel => ?_
  obtain ⟨σ₁', hst', hu', hrel'⟩ := write_sim hrel (hok.2.1 x (.head _)) hst hu
  have ha' := (ceval_rel (hSF := hSF) hrel (hok.1 arr (.head _))).trans ha
  rw [← hrel.factory, ← hrel.heap] at hal hn
  exact ⟨_, [], .arrayLength ha' hal hn hst' hu', .nil, hrel'⟩

/-- A component test of the input is simulated (`CmdGoal`). No call of a state-reading function
reads the test variable. -/
theorem cmdGoal_instanceOfComponent {s : CState} {x : Core.Expression.Ident} {obj arr : Expr}
    (hSF : SfNoTest (Cx Γ))
    {md : MD} {v a : SemValue} {b : Bool} {σ' : Store}
    (hv : ceval (Cx Γ) s.env.factory s.env.store obj = some v)
    (ha : ceval (Cx Γ) s.env.factory s.env.store arr = some a)
    (hct : ComponentTest (Cx Γ) s.env.factory v a b)
    (hst : HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory s.env.store x
      (SemValue.ofBool s.env.factory.model.tcInterp b))
    (hu : UpdateState Core.Expression s.env.store x
      (SemValue.ofBool s.env.factory.model.tcInterp b) σ') :
    CmdGoal Γ s (.instanceOfComponent x obj arr md) { s with env := { s.env with store := σ' } }
      [] := by
  refine cmdGoal_of (fun _ _ _ _ _ => nofun) fun k s' hok hrel => ?_
  obtain ⟨σ₁', hst', hu', hrel'⟩ := write_sim hrel (hok.2.1 x (.head _)) hst hu
  have hv' := (ceval_rel (hSF := hSF) hrel (hok.1 obj (.head _))).trans hv
  have ha' := (ceval_rel (hSF := hSF) hrel (hok.1 arr (.tail _ (.head _)))).trans ha
  rw [← hrel.factory, ← componentTest_eq] at hct
  rw [← hrel.factory] at hst' hu'
  exact ⟨_, [], .instanceOfComponent hv' ha' hct hst' hu', .nil, hrel'⟩

/-- A throw of the input is simulated (`CmdGoal`). No call of a state-reading function reads the
test variable. -/
theorem cmdGoal_throw {s : CState} {e : Expr} {md : MD} {v : SemValue}
    (hSF : SfNoTest (Cx Γ))
    (hv : ceval (Cx Γ) s.env.factory s.env.store e = some v)
    (hsafe : SafeRef s.env.factory s.heap v) :
    CmdGoal Γ s (.throw e md) { s with exn := some v } [] := by
  refine cmdGoal_of (fun _ _ _ _ _ => nofun) fun k s' hok hrel => ?_
  have hv' := (ceval_rel (hSF := hSF) hrel (hok.1 e (.head _))).trans hv
  rw [← hrel.factory, ← hrel.heap] at hsafe
  exact ⟨_, [], .throw hv' hsafe, .nil, hrel.withExn (some v)⟩

/-- A snapshot of the input is simulated by itself (`CmdGoal`): related states stay related
whatever their stamps. -/
theorem cmdGoal_snapshot {Γ : UnorderedProgram} {s : CState} {l : String} {md : MD} :
    CmdGoal Γ s (.snapshot l md) { s with times := s.times.record l s.env.store s.heap } [] :=
  cmdGoal_of (fun _ _ _ _ _ => nofun) fun _ _ _ hrel =>
    ⟨_, [], .snapshot, .nil, ⟨hrel.factory, hrel.heap, hrel.agree, hrel.free, hrel.test, hrel.exn,
      hrel.times.record l ⟨hrel.heap, hrel.agree⟩⟩⟩

/-- A virtual call of the input is simulated (`CmdGoal`), when its call is (`CallGoal`). -/
theorem cmdGoal_vcall {s s₁ : CState} {lhs : List Core.Expression.Ident}
    {owner meth : String} {r : Expr} {rs : List Expr} {md : MD} {v : SemValue} {t : LMonoTy}
    {evs : Trace Core.Expression}
    (hv : ceval (Cx Γ) s.env.factory s.env.store r = some v)
    (hdt : semDynTy (Cx Γ) s.env.factory v = some t)
    (ih : CallGoal Γ s lhs ((Cx Γ).dispatch owner meth t) (r :: rs) md s₁ evs) :
    CmdGoal Γ s (.virtualCall lhs owner meth (r :: rs) md) s₁
      (stateCheckEvents (Cx Γ) (callPreChecks (Cx Γ) (implName owner meth) (r :: rs) md) s ++
        evs) := by
  refine ⟨fun h => by simp [IRCmd.isVirtualCall] at h, fun lhs' owner' meth' args' md' he => ?_⟩
  cases he
  exact ⟨r, rs, v, t, evs, rfl, hv, hdt, rfl, ih⟩

end Cmds


/-! ## Calls -/

section Calls

variable {Γ : UnorderedProgram}

/-- A name other than `$dispatchTest` is not the test variable. -/
theorem ne_testId {x : Core.Expression.Ident} (h : x.name ≠ testVar) : x ≠ testId :=
  fun he => h (by rw [he]; rfl)

/-- Reading names other than the test variable in a store that agrees off it reads the same
values. -/
theorem readValues_agree {f : Fac} {σ σ' : Store} (hσ : Agree σ σ') :
    ∀ {ys : List Core.Expression.Ident} {vs : List SemValue}, ReadValues f σ ys vs →
      (∀ y ∈ ys, y ≠ testId) → ReadValues f σ' ys vs
  | _, _, .read_none, _ => .read_none
  | _, _, .read_some hx hv hr, hy =>
    .read_some ((hσ _ (hy _ (.head _))).trans hx) hv
      (readValues_agree hσ hr fun y h => hy y (.tail _ h))

/-- Values of the types of the values held at names other than the test variable have the types
of the values held in a store that agrees off it. -/
theorem storedTys_agree {f : Fac} {σ σ' : Store} (hσ : Agree σ σ') :
    ∀ {ys : List Core.Expression.Ident} {vs : List SemValue},
      List.Rel₂ (HasVal.valueOfStoredTy (P := Core.Expression) f σ) ys vs →
      (∀ y ∈ ys, y ≠ testId) →
      List.Rel₂ (HasVal.valueOfStoredTy (P := Core.Expression) f σ') ys vs
  | _, _, .nil, _ => .nil
  | _, _, .cons h₁ hr, hy =>
    .cons (storedTy_at h₁ (hσ _ (hy _ (.head _))))
        (storedTys_agree hσ hr fun y h => hy y (.tail _ h))

/-- Updating names other than the test variable keeps stores agreeing off it, and keeps the
other names of the second store. -/
theorem updateStates_agree :
    ∀ {σ σ' σL : Store} {ys : List Core.Expression.Ident} {vs : List SemValue},
      Agree σ σ' → UpdateStates σ ys vs σL → (∀ y ∈ ys, y ≠ testId) →
      ∃ σL', UpdateStates σ' ys vs σL' ∧ Agree σL σL' ∧ ∀ y, y ∉ ys → σL' y = σ' y
  | _, _, _, _, _, hσ, .update_none, _ => ⟨_, .update_none, hσ, fun _ _ => rfl⟩
  | σ, σ', _, x :: ys, v :: vs, hσ, .update_some hu hus, hy => by
    obtain ⟨hs, rfl⟩ := updateState_eq hu
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hs
    have hx := hy _ (.head _)
    have hσ₁ : Agree (σ.update x v) (σ'.update x v) := fun z hz => by
      by_cases hzx : z = x
      · subst hzx; simp [SemanticStore.update]
      · simp only [SemanticStore.update, hzx, ↓reduceIte]; exact hσ z hz
    obtain ⟨σL', hus', hL, hk⟩ := updateStates_agree hσ₁ hus fun y h => hy y (.tail _ h)
    refine ⟨σL', .update_some (updateState_update _ ((hσ x hx).trans hw)) hus', hL,
      fun y hyn => ?_⟩
    have hyx : y ≠ x := fun he => hyn (he ▸ .head _)
    rw [hk y fun hm => hyn (.tail _ hm)]
    simp [SemanticStore.update, hyx]

/-- Expressions that do not name the test variable evaluate in a store that agrees off it as they
do. No call of a state-reading function reads the test variable. -/
theorem evalExpressions_agree {Γ₀ : UnorderedProgram} {f : Fac} {σ σ' : Store}
    (hSF : SfNoTest Γ₀)
    (hσ : Agree σ σ') :
    ∀ {es : List Expr} {vs : List SemValue}, EvalExpressions f σ (es.map (eraseExpr Γ₀)) vs →
      (∀ e ∈ es, ∀ x ∈ HasFvars.getFvars (P := CortexExpression) e, NotTest x) →
      EvalExpressions f σ' (es.map (eraseExpr Γ₀)) vs
  | [], _, h, _ => by cases h; exact .eval_none
  | e :: es, _, h, he => by
    cases h with
    | eval_some _ hv hr =>
      have hv' := (eval_agree (hSF := hSF) (Γ₀ := Γ₀) (f := f) hσ (he e (.head _))).trans hv
      refine .eval_some (fun x hx => ?_) hv'
          (evalExpressions_agree (hSF := hSF) hσ hr fun e h => he e (.tail _ h))
      obtain ⟨u, hu, -⟩ := LExpr.denoteEval_defines hv' x hx
      simp [hu]

/-- The globals are not the test variable. -/
theorem RunCtx.global_ne (hc : RunCtx Γ) {g : Core.Expression.Ident × LTy} (hg : g ∈ Γ.globals) :
    g.1 ≠ testId :=
  ne_testId (hc.names _ (List.mem_append_right _ (List.mem_map_of_mem hg))).1

/-- The globals a call passes are not the test variable. -/
theorem RunCtx.callGlobal_ne (hc : RunCtx Γ) (p : Procedure) :
    ∀ g ∈ callGlobals (Cx Γ) p, g ≠ testId := by
  intro g hg
  simp only [callGlobals, List.mem_map] at hg
  obtain ⟨xt, hxt, rfl⟩ := hg
  split at hxt
  · exact hc.global_ne (List.mem_filter.1 hxt).1
  · exact hc.global_ne hxt

/-- The parameters of a procedure of the input are not the test variable. -/
theorem RunCtx.param_ne (hc : RunCtx Γ) {p : Procedure} (hp : p ∈ Γ.procedures)
    {xt : Core.Expression.Ident × LTy} (hxt : xt ∈ p.inputs ++ p.outputs) : NotTest xt.1 :=
  notTest_of (hc.names _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_flatMap.2 ⟨p, hp, by
      simp only [HeapExplicit.procVarNames]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hxt))⟩)))))

/-- A target of the outputs that are not inputs is a target. -/
theorem mem_outOnlyLhs {p : Procedure} {lhs : List Core.Expression.Ident}
    {y : Core.Expression.Ident} (h : y ∈ outOnlyLhs p lhs) : y ∈ lhs := by
  simp only [outOnlyLhs, List.mem_map, List.mem_filter] at h
  obtain ⟨⟨y', o⟩, ⟨hm, -⟩, rfl⟩ := h
  exact (List.of_mem_zip hm).1

/-- A call frame from a store, entered from a store that agrees off the test variable with
arguments and targets that do not name it, is the same frame for the lowered callee. -/
theorem callFrame_agree (hc : RunCtx Γ) {f : Fac} {σ σ' σ₀ : Store} (hσ : Agree σ σ')
    {p : Procedure} {args : List Expr} {lhs : List Core.Expression.Ident}
    (h : CallFrame (Cx Γ) f σ p args lhs σ₀) (hl : ∀ x ∈ lhs, x ≠ testId)
    (ha : ∀ e ∈ args, ∀ x ∈ HasFvars.getFvars (P := CortexExpression) e, NotTest x) :
    CallFrame (Cx' Γ) f σ' (lowerProc Γ p) args lhs σ₀ := by
  obtain ⟨gvals, ins, outs, σG, σI, hrg, hig, hev, hii, hro, hio⟩ := h
  refine ⟨gvals, ins, outs, σG, σI, ?_, ?_, ?_, hii, ?_, hio⟩
  · rw [callGlobals_eq]; exact readValues_agree hσ hrg (hc.callGlobal_ne p)
  · rw [callGlobals_eq]; exact hig
  · rw [eraseExpr_eq]; exact evalExpressions_agree (hSF := hc.sfNoTest) hσ hev ha
  · exact readValues_agree hσ hro fun y hy => hl y (mem_outOnlyLhs hy)

/-- The entry store of a call of the input does not bind the test variable. -/
theorem callFrame_free (hc : RunCtx Γ) {f : Fac} {σ σ₀ : Store} {p : Procedure}
    (hp : p ∈ Γ.procedures) {args : List Expr} {lhs : List Core.Expression.Ident}
    (hcf : CallFrame (Cx Γ) f σ p args lhs σ₀) : σ₀ testId = none := by
  obtain ⟨-, -, -, ins, outs, -, -, hval⟩ := HeapExplicit.callFrame_facts (Γ := Cx Γ) hcf
  refine Option.eq_none_iff_forall_ne_some.2 fun v hv => ?_
  rcases hval testId v hv with ⟨hg, -⟩ | ⟨xt, hxt, he⟩ | ⟨xt, hxt, he⟩
  · exact hc.callGlobal_ne p _ hg rfl
  · exact (hc.param_ne hp (List.mem_append_left _ (List.of_mem_zip hxt).1)).1 he
  · exact (hc.param_ne hp
      (List.mem_append_right _ (List.mem_filter.1 (List.of_mem_zip hxt).1).1)).1 he

/-- A `filterMap` is a `flatMap` of options. -/
private theorem filterMap_eq_flatMap {α β : Type} (f : α → Option β) (l : List α) :
    l.filterMap f = l.flatMap fun a => (f a).toList := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : f a <;> simp [h, ih]

/-- The declarations of an `init` command, as a list. -/
@[expose] def initOf (c : IRCmd) : List (Core.Expression.Ident × LTy) :=
  match c with
  | .cmd (.init x t _ _) => [(x, t)]
  | _ => []

/-- `initOf` kills virtual calls and the commands the pass makes. -/
private theorem kills_initOf : Kills initOf :=
  ⟨fun _ _ _ _ _ => rfl, fun _ _ _ c hc => by
    rcases hc with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl⟩

/-- The `init`s of a body, by `initOf`. -/
private theorem inits_eq (b : Body) :
    b.inits = b.cfg.blocks.flatMap fun lb => lb.2.cmds.flatMap initOf := by
  simp only [Body.inits]
  congr 1
  funext lb
  rw [filterMap_eq_flatMap]
  congr 1
  funext c
  rcases c with ⟨_ | _ | _ | _ | _⟩ | _ <;> rfl

/-- The `init`s of a lowered body: the test variable's, then the body's. -/
theorem lowerBody_inits (prog : UnorderedProgram) {b : Body} (hfree : LabelsFree b) :
    (lowerBody prog b).inits =
      (if b.hasVirtualCall then [(testId, mono .bool)] else []) ++ b.inits := by
  cases hv : b.hasVirtualCall
  · rw [lowerBody_of_not prog hv]; rfl
  · rw [inits_eq, inits_eq, lowerBody_flatMap initOf kills_initOf prog hv hfree]
    rfl

/-- The test variable has no constrained type. -/
theorem RunCtx.bool_unconstrained (hc : RunCtx Γ) :
    constrainedName? (Cx Γ) (mono .bool) = none := by
  have h : ((Cx Γ).constrained.any fun c => c.name == "bool") = false :=
    List.any_eq_false.2 fun c hcm => by simpa using hc.bool.1 c hcm
  simp [constrainedName?, conTyName?, mono, Option.filter, h]

/-- The constrained variables of a lowered body are those of the body. -/
theorem RunCtx.constrainedVars_lower (hc : RunCtx Γ) {b : Body} (hfree : LabelsFree b)
    (ps : List (Core.Expression.Ident × LTy)) :
    constrainedVars (Cx Γ) ps (some (lowerBody Γ b)) = constrainedVars (Cx Γ) ps (some b) := by
  rw [PruneUnreachable.constrainedVars_eq, PruneUnreachable.constrainedVars_eq,
    lowerBody_inits Γ hfree]
  split
  · simp only [PruneUnreachable.cvOf, List.singleton_append, List.filterMap_cons,
      hc.bool_unconstrained, Option.map_none]
  · rfl

/-- The checks of the entry and of a normal return, and the constrained variables, of a lowered
procedure of the input are those of the procedure. -/
theorem RunCtx.checks_eq (hc : RunCtx Γ) {p : Procedure} (hp : p ∈ Γ.procedures) :
    entryChecks (Cx' Γ) (lowerProc Γ p) = entryChecks (Cx Γ) p ∧
      exitChecks (Cx' Γ) (lowerProc Γ p) = exitChecks (Cx Γ) p ∧
      procVars (Cx' Γ) (lowerProc Γ p) = procVars (Cx Γ) p := by
  have hcv : constrainedVars (Cx' Γ) ((lowerProc Γ p).inputs ++ (lowerProc Γ p).outputs)
      (lowerProc Γ p).body = constrainedVars (Cx Γ) (p.inputs ++ p.outputs) p.body := by
    show constrainedVars (Cx Γ) (p.inputs ++ p.outputs) (p.body.map (lowerBody Γ)) = _
    cases hb : p.body with
    | none => rfl
    | some b => exact hc.constrainedVars_lower (hc.labels p hp b hb) _
  refine ⟨?_, ?_, ?_⟩
  · simp only [entryChecks]
    rw [hcv]; rfl
  · simp only [exitChecks]
    rw [hcv]; rfl
  · simp only [procVars]
    rw [hcv]; rfl

/-- After the globals are copied back and the results written to targets that are not the test
variable, from related stores, the states are related. -/
private theorem stRel_back {k : Bool} {s s' : CState} (hst : StRel k s s')
    {lhs : List Core.Expression.Ident} (hl : ∀ x ∈ lhs, x ≠ testId)
    {gs : List Core.Expression.Ident} (hgs : ∀ g ∈ gs, g ≠ testId) {gv outs : List SemValue}
    {σG σ' : Store} (hug : UpdateStates s.env.store gs gv σG) (hup : UpdateStates σG lhs outs σ') :
    ∃ σG' σ'', UpdateStates s'.env.store gs gv σG' ∧ UpdateStates σG' lhs outs σ'' ∧
      Agree σG σG' ∧ ∀ {h h' : SemValue}, h' = h →
        StRel k { s with env := { s.env with store := σ' }, heap := h }
          { s' with env := { s'.env with store := σ'' }, heap := h' } := by
  obtain ⟨σG', hug', hGag, hGk⟩ := updateStates_agree hst.agree hug hgs
  obtain ⟨σ'', hup', hag, hk⟩ := updateStates_agree hGag hup hl
  have hnt : ∀ {ys : List Core.Expression.Ident}, (∀ y ∈ ys, y ≠ testId) → testId ∉ ys :=
    fun hys hm => hys _ hm rfl
  refine ⟨σG', σ'', hug', hup', hGag,
    fun {h h'} hh => ⟨hst.factory, hh, hag, ?_, fun hk' => ?_, hst.exn, hst.times⟩⟩
  · show σ' testId = none
    rw [HeapExplicit.updateStates_keep hup (hnt hl), HeapExplicit.updateStates_keep hug (hnt hgs)]
    exact hst.free
  · obtain ⟨v, hv⟩ := hst.test hk'
    refine ⟨v, ?_⟩
    show σ'' testId = _
    rw [hk _ (hnt hl), hGk _ (hnt hgs)]
    exact hv

/-- The stores with the heap variable bound to a heap where they do not bind it agree off the test
variable when the stores do. -/
theorem bindHeap_agree {σ σ' : Store} (hσ : Agree σ σ') (h : SemValue) :
    Agree (bindHeap σ h) (bindHeap σ' h) :=
  fun y hy => by simp only [bindHeap, hσ y hy]

/-- The postconditions of a procedure of the input do not name the test variable. -/
theorem RunCtx.post_ne (hc : RunCtx Γ) {p : Procedure} (hp : p ∈ Γ.procedures) :
    ∀ post ∈ p.ensures, ∀ x ∈ HasFvars.getFvars (P := CortexExpression) post.cond, NotTest x :=
  fun post hpost x hx => notTest_of (hc.names _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_flatMap.2 ⟨p, hp, by
      simp only [HeapExplicit.procVarNames]
      exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_append_right _
        (List.mem_flatMap.2 ⟨post, hpost, hx⟩)))⟩)))))

/-- Postconditions whose erasures read only `NotTest` names emit the same events in related
states. -/
theorem ensures_rel {ens : List Postcondition} {ins outs : List Core.Expression.Ident}
    {σ₀ : Store} (hposts : ∀ post ∈ ens, ErasedNoTest (Cx Γ) post.cond)
    {k : Bool} {s s' : CState} (hst : StRel k s s') :
    EvRel (ensuresEvents (Cx Γ) ens ins outs σ₀ s) (ensuresEvents (Cx' Γ) ens ins outs σ₀ s') := by
  unfold EvRel ensuresEvents postEventsAt
  rw [show entryOld (Cx' Γ) = entryOld (Cx Γ) from rfl, eraseExpr_eq, hst.factory, hst.heap]
  induction ens with
  | nil => exact .nil
  | cons post L ih =>
    have ih' := ih fun q hq => hposts q (.tail _ hq)
    simp only [List.filter_cons]
    split
    · refine .cons ⟨rfl, rfl, trivial, rfl, rfl, LExpr.denoteEval_congr _ fun x ty hx => ?_⟩ ih'
      have hn := hposts post (.head _) x ((CopyAssignedInputs.getFvars_eraseExpr _ _ x).1 (by
        simp only [HasFvars.getFvars]
        rw [getVars_eq_freeVars_idents]
        exact List.mem_map.2 ⟨_, hx, rfl⟩))
      simp only [postStore]
      rw [Stamps.bind_agreeOn hst.times (bindHeap_agree hst.agree s.heap) hn.1
        fun z hz hzt => hn.2 (by rw [hz, hzt]; rfl)]
    · exact ih'

/-- **A call of the input whose callee returns is simulated by the same call** (`CallGoal`),
when the callee's run is (`BodyGoal`). -/
theorem callGoal_normal (hc : RunCtx Γ) {s : CState} {lhs : List Core.Expression.Ident}
    {n : ProcName} {args : List Expr} {md : MD} {p : Procedure} {σ₀ : Store}
    {evs : Trace Core.Expression}
    {sE : CState} {outs : List SemValue} {σG σ' : Store}
    (hfp : (Cx Γ).findProcedure? n = some p) (habs : p.isAbstract = false)
    (hcf : CallFrame (Cx Γ) s.env.factory s.env.store p args lhs σ₀)
    (hss : StoreSafe s.env.factory s.heap σ₀)
    (hnu : n = nullableValueName → ∀ pre ∈ p.requires, pre.free = false →
      Core.Expression.eval s.env.factory (bindHeap σ₀ s.heap) (eraseExpr (Cx Γ) pre.cond) ≠
        some (HasBool.ffVal (P := Core.Expression) s.env.factory)) (hnd : lhs.Nodup)
    (hrd : ReadValues s.env.factory sE.env.store (p.outputs.map Prod.fst) outs)
    (hgb : GlobalsBack (Cx Γ) s.env.factory p s.env.store sE.env.store σG)
    (hrel : List.Rel₂ (HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory σG) lhs outs)
    (hup : UpdateStates σG lhs outs σ')
    (ih : BodyGoal Γ p (CState.init ⟨σ₀, s.env.factory⟩ s.heap) evs (.returned sE)) :
    CallGoal Γ s lhs n args md { s with env := { s.env with store := σ' }, heap := sE.heap }
      (requiresEvents (Cx Γ) p md s.env.factory (bindHeap σ₀ s.heap) ++
        checkEvents (Cx Γ) (entryChecks (Cx Γ) p) s.env.factory (heapStore σ₀ s.heap) ++ evs ++
          ensuresEvents (Cx Γ) p.ensures (p.inputs.map Prod.fst) (p.outputs.map Prod.fst) σ₀
            sE) := by
  intro k s' hl₀ ha hst
  have hl : ∀ x ∈ lhs, x ≠ testId := fun x hx => (hl₀ x hx).1
  have hp : p ∈ Γ.procedures := List.mem_of_find?_eq_some hfp
  obtain ⟨r', evs', hrun, hev, hres⟩ := ih hp rfl (callFrame_free hc hp hcf)
  cases r' with
  | raised _ _ => exact hres.elim
  | returned sE' =>
    obtain ⟨k₂, hstE⟩ := hres
    have hout : ∀ y ∈ p.outputs.map Prod.fst, y ≠ testId := fun y hy => by
      obtain ⟨xt, hxt, rfl⟩ := List.mem_map.1 hy
      exact (hc.param_ne hp (List.mem_append_right _ hxt)).1
    obtain ⟨gv, hrg, hug⟩ := hgb
    obtain ⟨σG', σ'', hug', hup', hGag, hfin⟩ := stRel_back hst hl (hc.callGlobal_ne p) hug hup
    obtain ⟨⟨σs, fs⟩, hs, es⟩ := s'
    obtain rfl : fs = s.env.factory := hst.factory
    obtain rfl : hs = s.heap := hst.heap
    refine ⟨_, _, .normal (by rw [findProcedure_eq, hfp]; rfl)
      (by rw [(lowerProc_same Γ p).2.2.2.2.2.2.2.2]; exact habs)
      (callFrame_agree hc hst.agree hcf hl ha) hss
      (by rw [eraseExpr_eq, (lowerProc_same Γ p).2.2.2.1]; exact hnu) hrun hnd
      (readValues_agree hstE.agree hrd hout)
      ⟨gv, by rw [callGlobals_eq]; exact readValues_agree hstE.agree hrg (hc.callGlobal_ne p),
        by rw [callGlobals_eq]; exact hug'⟩
      (storedTys_agree hGag hrel hl) hup', ?_, hfin hstE.heap⟩
    rw [requiresEvents_eq, checkEvents_eq, (hc.checks_eq hp).1]
    exact ((EvRel.refl _).append hev).append (ensures_rel (hc.checksNoTest p hp).1 hstE)

/-- **A call of the input whose callee raises is simulated by the same call** (`CallGoal`), when
the callee's run is (`BodyGoal`). -/
theorem callGoal_raised (hc : RunCtx Γ) {s : CState} {lhs : List Core.Expression.Ident}
    {n : ProcName} {args : List Expr} {md : MD} {p : Procedure} {σ₀ : Store}
    {evs : Trace Core.Expression} {sE : CState} {v : SemValue} {σG : Store}
    (hfp : (Cx Γ).findProcedure? n = some p) (habs : p.isAbstract = false)
    (hcf : CallFrame (Cx Γ) s.env.factory s.env.store p args lhs σ₀)
    (hss : StoreSafe s.env.factory s.heap σ₀)
    (hnu : n = nullableValueName → ∀ pre ∈ p.requires, pre.free = false →
      Core.Expression.eval s.env.factory (bindHeap σ₀ s.heap) (eraseExpr (Cx Γ) pre.cond) ≠
        some (HasBool.ffVal (P := Core.Expression) s.env.factory)) (hnd : lhs.Nodup)
    (hgb : GlobalsBack (Cx Γ) s.env.factory p s.env.store sE.env.store σG)
    (ih : BodyGoal Γ p (CState.init ⟨σ₀, s.env.factory⟩ s.heap) evs (.raised sE v)) :
    CallGoal Γ s lhs n args md
      { s with env := { s.env with store := σG }, heap := sE.heap, exn := some v }
      (requiresEvents (Cx Γ) p md s.env.factory (bindHeap σ₀ s.heap) ++
        checkEvents (Cx Γ) (entryChecks (Cx Γ) p) s.env.factory (heapStore σ₀ s.heap) ++ evs) := by
  intro k s' hl₀ ha hst
  have hl : ∀ x ∈ lhs, x ≠ testId := fun x hx => (hl₀ x hx).1
  have hp : p ∈ Γ.procedures := List.mem_of_find?_eq_some hfp
  obtain ⟨r', evs', hrun, hev, hres⟩ := ih hp rfl (callFrame_free hc hp hcf)
  cases r' with
  | returned _ => exact hres.elim
  | raised sE' v' =>
    obtain ⟨rfl, k₂, hstE⟩ := hres
    obtain ⟨gv, hrg, hug⟩ := hgb
    obtain ⟨σG', σ'', hug', hup', hGag, hfin⟩ :=
      stRel_back hst (lhs := []) nofun (hc.callGlobal_ne p) hug .update_none
    cases hup'
    obtain ⟨⟨σs, fs⟩, hs, es⟩ := s'
    obtain rfl : fs = s.env.factory := hst.factory
    obtain rfl : hs = s.heap := hst.heap
    refine ⟨_, _, .raised (by rw [findProcedure_eq, hfp]; rfl)
      (by rw [(lowerProc_same Γ p).2.2.2.2.2.2.2.2]; exact habs)
      (callFrame_agree hc hst.agree hcf hl ha) hss
      (by rw [eraseExpr_eq, (lowerProc_same Γ p).2.2.2.1]; exact hnu) hrun hnd
      ⟨gv, by rw [callGlobals_eq]; exact readValues_agree hstE.agree hrg (hc.callGlobal_ne p),
        by rw [callGlobals_eq]; exact hug'⟩, ?_, (hfin hstE.heap).withExn (some _)⟩
    rw [requiresEvents_eq, checkEvents_eq, (hc.checks_eq hp).1]
    exact (EvRel.refl _).append hev

/-- **A call of the input of an abstract callee is simulated by the same call** (`CallGoal`). -/
theorem callGoal_abstract (hc : RunCtx Γ) {s : CState} {lhs : List Core.Expression.Ident}
    {n : ProcName} {args : List Expr} {md : MD} {p : Procedure} {σ₀ σ₁ : Store}
    {outs : List SemValue} {σG σ' : Store} {h' : SemValue}
    (hfp : (Cx Γ).findProcedure? n = some p) (habs : p.isAbstract = true)
    (hcf : CallFrame (Cx Γ) s.env.factory s.env.store p args lhs σ₀)
    (hss : StoreSafe s.env.factory s.heap σ₀) (hhav : Havoc (Cx Γ) s.env.factory p σ₀ σ₁)
    (hht : IsOfTy s.env.factory h' heapTy) (hgr : CortexGrows (Cx Γ) s.env.factory s.heap h')
    (hss₁ : StoreSafe s.env.factory h' σ₁) (hnd : lhs.Nodup)
    (hrd : ReadValues s.env.factory σ₁ (p.outputs.map Prod.fst) outs)
    (hgb : GlobalsBack (Cx Γ) s.env.factory p s.env.store σ₁ σG)
    (hrel : List.Rel₂ (HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory σG) lhs outs)
    (hup : UpdateStates σG lhs outs σ') :
    CallGoal Γ s lhs n args md { s with env := { s.env with store := σ' }, heap := h' }
      (requiresEvents (Cx Γ) p md s.env.factory (bindHeap σ₀ s.heap) ++
        checkEvents (Cx Γ) (entryChecks (Cx Γ) p) s.env.factory (heapStore σ₀ s.heap) ++
        assumeEnsuresEvents (Cx Γ) p s.env.factory σ₀ s.heap (bindHeap σ₁ h')) := by
  intro k s' hl₀ ha hst
  have hl : ∀ x ∈ lhs, x ≠ testId := fun x hx => (hl₀ x hx).1
  have hp : p ∈ Γ.procedures := List.mem_of_find?_eq_some hfp
  obtain ⟨gv, hrg, hug⟩ := hgb
  obtain ⟨σG', σ'', hug', hup', hGag, hfin⟩ := stRel_back hst hl (hc.callGlobal_ne p) hug hup
  obtain ⟨⟨σs, fs⟩, hs, es, ts⟩ := s'
  obtain rfl : fs = s.env.factory := hst.factory
  obtain rfl : hs = s.heap := hst.heap
  refine ⟨_, _, .abstract (by rw [findProcedure_eq, hfp]; rfl)
    (by rw [(lowerProc_same Γ p).2.2.2.2.2.2.2.2]; exact habs)
    (callFrame_agree hc hst.agree hcf hl ha) hss hhav hht (by rw [hc.cortexGrows_eq]; exact hgr)
    hss₁ hnd hrd
    ⟨gv, by rw [callGlobals_eq]; exact hrg, by rw [callGlobals_eq]; exact hug'⟩
    (storedTys_agree hGag hrel hl) hup', ?_, hfin rfl⟩
  rw [requiresEvents_eq, checkEvents_eq, (hc.checks_eq hp).1, assumeEnsuresEvents_eq]
  exact EvRel.refl _

end Calls

end -- public section

end Cortex.LowerDispatch
