/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.HeapExplicitCallsAbstract
import all Strata.Languages.Cortex.Semantics
import all Strata.Languages.Cortex.SafeRefsProps
import all Strata.Languages.Cortex.Module
import all Strata.Languages.Cortex.HeapExplicit
import all Strata.Languages.Cortex.HeapExplicitProps
import all Strata.Languages.Cortex.HeapExplicitSim
import all Strata.Languages.Cortex.HeapExplicitNew
import all Strata.Languages.Cortex.HeapExplicitCallsProc
import all Strata.Languages.Cortex.HeapExplicitCallsStep
import all Strata.Languages.Cortex.HeapExplicitCallsEvents
import all Strata.Languages.Cortex.HeapExplicitCallsCall
import all Strata.Languages.Cortex.HeapExplicitCallsEntry
import all Strata.Languages.Cortex.HeapExplicitCallsCallSim
import all Strata.Languages.Cortex.HeapExplicitCallsAbstract

/-! # Call commands of the input simulated by the output's

A call command, a call or a virtual call, is simulated by itself in the output; a virtual call
dispatches to the same procedure.

## Key definitions

- `CallCmdTyped`, `CmdGoal`.
-/

namespace Cortex.HeapExplicit

open Imperative Lambda Cortex.Sem

public section

/-- A call command is well typed for the declared types `ann`: a call for its callee, a virtual
call for every procedure it may dispatch to. -/
@[expose] def CallCmdTyped (Γ : UnorderedProgram) (ann : Core.Expression.Ident → Option LMonoTy) :
    IRCmd → Prop
  | .call lhs n args _ => CallArgsTyped Γ ann lhs n args
  | .virtualCall lhs o m args _ =>
    ∀ q ∈ (Program.unordered Γ).ctx.virtualTargets o m, CallArgsTyped Γ ann lhs q args
  | _ => True

/-- A call command of the input from `s` is simulated by itself in the output from a related
state, to a related state, with a safe exception. -/
@[expose] def CmdGoal (Γ Γ' : UnorderedProgram) (f : Fac) (s : CState) (c : IRCmd) (s₁ : CState)
    (o : COutcome) (evs : List CEvent) : Prop :=
  CallCmd c → ∀ ann ts rv s', SRel Γ f ann ts rv s s' →
    (∀ p ∈ ts, pfx.isPrefixOf p.1 ∧ ident p.1 ≠ ident heapVar) → CmdOff Γ c →
    GlobalsRef Γ rv → GlobalsAnn Γ ann → CallCmdTyped Γ ann c →
    ∃ s₁' evs', EvalIRCmd (Program.unordered Γ').ctx s' c s₁' o evs' ∧
      HTrace (evs.flatMap CEvent.erase) (evs'.flatMap CEvent.erase) ∧ SRel Γ f ann ts rv s₁ s₁' ∧
      ∀ v, o = .exn v → SafeRef f s₁.heap v

/-- A virtual call dispatches to one of the procedures it may dispatch to. -/
theorem dispatch_mem (Γ : UnorderedProgram) (o m : String) (ty : LMonoTy) :
    Γ.dispatch o m ty ∈ Γ.virtualTargets o m := by
  simp only [UnorderedProgram.dispatch, UnorderedProgram.virtualTargets]
  split
  next _ _ hd => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, List.mem_of_find?_eq_some hd, rfl⟩)
  next => exact .head _

/-- The names a call assigns and the expressions it evaluates name no variable with the prefix
`$heap`. -/
theorem callOff {Γ : UnorderedProgram} {lhs : List Core.Expression.Ident} {n : ProcName}
    {args : List Expr} {md : MD} (h : CmdOff Γ (.call lhs n args md)) :
    NamesOff lhs ∧ ∀ e ∈ args, ExprOffHeap (eraseExpr Γ e) :=
  ⟨fun x hx => h.2 _ (by simp only [assignedNames]; exact List.mem_map_of_mem hx), fun e he => h.1 e he⟩

/-- `callOff` for a virtual call. -/
theorem vcallOff {Γ : UnorderedProgram} {lhs : List Core.Expression.Ident} {o m : String}
    {args : List Expr} {md : MD} (h : CmdOff Γ (.virtualCall lhs o m args md)) :
    NamesOff lhs ∧ ∀ e ∈ args, ExprOffHeap (eraseExpr Γ e) :=
  ⟨fun x hx => h.2 _ (by simp only [assignedNames]; exact List.mem_map_of_mem hx), fun e he => h.1 e he⟩

/-- The dynamic class of a value is the same in the output as in the input. -/
theorem semDynType_lowered {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') :
    semDynType (Program.unordered Γ').ctx = semDynType (Program.unordered Γ).ctx := by
  have hc := (run_keeps hrun).1
  funext f v; simp only [semDynType, Program.ctx, hc]

/-- A call of the input, simulated by the output's (`CallGoal`), is a command simulated by
itself. -/
theorem cmd_call {Γ Γ' : UnorderedProgram} {f : Fac} {s s₁ : CState}
    {lhs : List Core.Expression.Ident} {n : ProcName} {args : List Expr} {md : MD}
    {o : COutcome} {evs : List CEvent} (ih : CallGoal Γ Γ' f s lhs n args md s₁ o evs) :
    CmdGoal Γ Γ' f s (.call lhs n args md) s₁ o evs := by
  intro _ ann ts rv s' hs hts hoff hgr hga hty
  obtain ⟨hlhs, hargs⟩ := callOff hoff
  obtain ⟨s₁', evs', hc, ht, hs₁, hv⟩ := ih ann ts rv s' hs hts hlhs hargs hgr hga hty
  exact ⟨s₁', evs', .call hc, ht, hs₁, hv⟩

/-- A virtual call of the input, whose call of the procedure it dispatches to is simulated
(`CallGoal`), is a command simulated by itself. -/
theorem cmd_vcall {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {f : Fac} {s s₁ : CState}
    {lhs : List Core.Expression.Ident} {owner meth : String} {r : Expr} {rs : List Expr}
    {md : MD} {v : SemValue} {t : TypeName} {o : COutcome} {evs : List CEvent}
    (hv : ceval (Program.unordered Γ).ctx s.env.factory s.env.store r = some v)
    (ht : semDynType (Program.unordered Γ).ctx s.env.factory v = some t)
    (ih : CallGoal Γ Γ' f s lhs ((Program.unordered Γ).ctx.dispatch owner meth (tcon t)) (r :: rs)
      md s₁ o evs) :
    CmdGoal Γ Γ' f s (.virtualCall lhs owner meth (r :: rs) md) s₁ o evs := by
  intro _ ann ts rv s' hs hts hoff hgr hga hty
  obtain ⟨hlhs, hargs⟩ := vcallOff hoff
  obtain ⟨s₁', evs', hc, htr, hs₁, hvs⟩ := ih ann ts rv s' hs hts hlhs hargs hgr hga
    (hty _ (dispatch_mem _ _ _ _))
  have hce : ceval (Program.unordered Γ').ctx s'.env.factory s'.env.store r =
      ceval (Program.unordered Γ).ctx s.env.factory s.env.store r := by
    obtain ⟨-, -, hee⟩ := ctx_erase hrun
    simp only [ceval, hee, hs.rel.factory]
    rw [show eraseExpr (Program.unordered Γ).ctx = eraseExpr Γ by
      funext e; unfold eraseExpr; rw [ctx_eraseMono]]
    exact eval_offHeap (hargs r (.head _)) hs.rel.offHeap
  have hdt : semDynType (Program.unordered Γ').ctx s'.env.factory v = some t := by
    rw [semDynType_lowered hrun, hs.rel.factory]; exact ht
  have hc' : CallProc (Program.unordered Γ').ctx s' lhs
      ((Program.unordered Γ').ctx.dispatch owner meth (tcon t)) (r :: rs) md s₁' o evs' := by
    rw [dispatch_lowered hrun]; exact hc
  exact ⟨s₁', evs', .virtualCall (hce.trans hv) hdt hc', htr, hs₁, hvs⟩

end -- public section

end Cortex.HeapExplicit
