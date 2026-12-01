/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Logic.HoareCall
import Strata.Languages.Core.StatementSemanticsProps
import Strata.Util.ListUtilsProps

/-! # Calls to a procedure whose body is one assignment to an output

`Hoare.Procedure.call_of_contract` and `HoareTotal.Procedure.call_of_contract` ask for facts
about every run of the callee's body. For a callee whose body is a single assignment
`y := e` to one of its outputs, a run evaluates `e` once and writes `y`
(`Procedure.assignBody_run_inv`), which gives those facts:

- `Procedure.bodyFrame_of_assign`: every run writes only the outputs, which gives the gated frame
  the call rules take through `Procedure.bodyFrameFrom_of_bodyFrame`;
- `Procedure.bodyOutputsTyped_of_assign`: every run leaves the output `y`, the only one, at its
  declared type, when `e` evaluates to a value of that type from inputs of their types;
- `Procedure.assignBody_run`: the body runs when `e` evaluates to a value of the type of the
  value `y` holds, which `HoareTotal.Procedure.call_of_contract` asks for a call to execute.
-/

public section

namespace Core.Logic

open Core Imperative

variable {opq : Bool}

namespace Hoare

/-- **A run of an assignment body.**  A run of the body `y := e` evaluates `e` to a value `v`
    and ends with `y` holding `v` and every other variable as at entry. -/
theorem Procedure.assignBody_run_inv {π : String → Option Procedure} {y : Expression.Ident}
    {e : Expression.Expr} {md : Imperative.MetaData Expression} {fac : Expression.Factory}
    {σ σEnd : CoreStore} {emitted : Trace Expression}
    (h : CoreBodyExecE π (.structured [Statement.set y e md] opq) ⟨σ, fac⟩ σEnd emitted) :
    ∃ v, Expression.eval fac σ e = some v ∧ HasVal.valueOfStoredTy (P := Expression) fac σ y v ∧
      σEnd y = some v ∧ ∀ k, k ≠ y → σEnd k = σ k := by
  obtain ⟨σc, hcmd, rfl⟩ := CoreBodyExecE.singleton_cmd_invert h
  cases hcmd with
  | cmd_sem hbase =>
    cases hbase with
    | eval_set hev hupd hty _ =>
      obtain ⟨hold, hnew, hrest⟩ := hupd
      refine ⟨_, hev, hty, ?_, fun k hk => ?_⟩
      · simp only [projectStore, hold, Option.isSome_some, ite_true]; exact hnew
      · simp only [projectStore]
        rw [hrest k (Ne.symm hk)]
        cases σ k <;> rfl

/-- **The frame of an assignment body.**  Every run of the body `y := e`, with `y` an output,
    writes only the outputs. -/
theorem Procedure.bodyFrame_of_assign (π : String → Option Procedure) {proc : Procedure}
    {y : Expression.Ident} {e : Expression.Expr} {md : Imperative.MetaData Expression}
    (hbody : proc.body = .structured [Statement.set y e md] opq)
    (hy : y ∈ ListMap.keys proc.header.outputs) : Procedure.bodyFrame π proc := by
  intro σe fac σx evs hrun
  rw [hbody] at hrun
  obtain ⟨_, -, -, -, hrest⟩ := Procedure.assignBody_run_inv hrun
  intro vs hdisj k₁ k₂ hmem
  obtain rfl := zip_self_eq hmem
  exact (hrest k₁ fun hk => hdisj (List.of_mem_zip hmem).1 (hk ▸ hy)).symm

/-- **The output typing of an assignment body.**  Every run of the body `y := e`, where `y` of
    type `ty` is the only output, leaves `y` at its type when `e` evaluates to a value of type
    `ty` wherever the inputs hold values of their types. -/
theorem Procedure.bodyOutputsTyped_of_assign {factory : Lambda.Factory CoreLParams}
    (π : String → Option Procedure) {proc : Procedure}
    {y : Expression.Ident} {ty : Lambda.LMonoTy} {e : Expression.Expr}
    {md : Imperative.MetaData Expression}
    (hbody : proc.body = .structured [Statement.set y e md] opq)
    (hout : proc.header.outputs.toList = [(y, ty)])
    (hval : ∀ σ fac v, fac.factory = factory →
      Procedure.inputAsPredicate proc { store := σ, factory := fac } →
      Expression.eval fac σ e = some v → Procedure.valueHasType ty v) :
    Procedure.bodyOutputsTyped factory π proc := by
  intro σe fac σx evs hfac hin hrun
  rw [hbody] at hrun
  obtain ⟨v, hev, -, hy, -⟩ := Procedure.assignBody_run_inv hrun
  intro id ty' hmem
  rw [hout, List.mem_singleton, Prod.mk.injEq] at hmem
  obtain ⟨rfl, rfl⟩ := hmem
  exact ⟨v, hy, hval σe fac v hfac hin hev⟩

end Hoare

namespace HoareTotal

/-- **An assignment body runs** when the right-hand side evaluates to a value of the type of
    the value its target holds. -/
theorem Procedure.assignBody_run {π : String → Option Procedure} {y : Expression.Ident}
    {e : Expression.Expr} {md : Imperative.MetaData Expression} {fac : Expression.Factory}
    {σ : CoreStore} {v : Expression.Val} (hev : Expression.eval fac σ e = some v)
    (hty : HasVal.valueOfStoredTy (P := Expression) fac σ y v) :
    ∃ σEnd emitted,
      CoreBodyExecE π (.structured [Statement.set y e md] opq) ⟨σ, fac⟩ σEnd emitted := by
  obtain ⟨_, _, hprev, _⟩ := id hty
  exact ⟨_, _, CoreBodyExecE.singleton_cmd (.cmd_sem (.eval_set hev
    (UpdateState.of_update hprev) hty (coreEvaluator_WellFormedSemanticEvalVar _)))⟩

end HoareTotal

end Core.Logic

end -- public section
