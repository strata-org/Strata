/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.TypedRunProps
public import Strata.Languages.Cortex.Pipeline
import all Strata.Languages.Cortex.AST
import all Strata.Languages.Cortex.Module
import all Strata.Languages.Cortex.Semantics
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicit
import all Strata.Languages.Cortex.TypedRunProps
import all Strata.Languages.Cortex.Pipeline
import all Strata.Languages.Cortex.TrivialPassesCorrect

/-! # Front passes that keep a program typed

The phase theorems of `InoutArgs` and `CopyAssignedInputs` take as a premise that their input is
typed (`Sem.ProgTyped`). This file proves that front passes of the routes to Core keep
that property: a pass that returns its input, and a pass that changes only the `throws` clauses
of procedures; and that the check `progTypedCheck`, which every route to Core runs before
each of them, returns its input, typed.

## Key theorems

- `entriesNotCalled_progTyped`: `entriesNotCalled` returns a typed program from a typed input.
- `entriesDoNotThrow_progTyped`: `entriesDoNotThrow` returns a typed program from a typed input.
- `progTypedCheck_typed`, `progTypedCheck_overapproximates`: a program the check accepts is its
  input, typed, and the check trace-overapproximates its input.
- `progTyped_mapThrows`: a program whose procedures differ from those of a typed program only in
  their `throws` clauses is typed.
-/

namespace Cortex.Sem

open Imperative Lambda Cortex.HeapExplicit

public section

section Throws

variable {Γ : UnorderedProgram} {G : Procedure → Procedure}

/-- The declared type of a name reads the program only through its globals. -/
private theorem declTyOf_procs {ps : List Procedure} :
    declTyOf { Γ with procedures := ps } = declTyOf Γ := rfl

/-- The erased declared type of a variable reads no procedure. -/
private theorem declAnn_procs {ps : List Procedure} :
    declAnn { Γ with procedures := ps } = declAnn Γ := by
  funext p b x; simp only [declAnn, declTyOf_procs, eraseTy_procs]

/-- Whether a type erases to `$Composite` reads no procedure. -/
private theorem isObjTy_procs {ps : List Procedure} :
    isObjTy { Γ with procedures := ps } = isObjTy Γ := by
  funext t; simp only [isObjTy, eraseTy_procs]

/-- The declared type of a name in a body reads the procedure only through its parameters. -/
private theorem declTyOf_params {p p' : Procedure} (hi : p'.inputs = p.inputs)
    (ho : p'.outputs = p.outputs) : declTyOf Γ p' = declTyOf Γ p := by
  funext b n; simp only [declTyOf, hi, ho]

/-- The erased declared type of a variable reads the procedure only through its parameters. -/
private theorem declAnn_params {p p' : Procedure} (hi : p'.inputs = p.inputs)
    (ho : p'.outputs = p.outputs) : declAnn Γ p' = declAnn Γ p := by
  funext b x; simp only [declAnn, declTyOf_params hi ho]

/-- `G` keeps the name, the parameters and the body of a procedure when it changes only its
`throws` clause. -/
private theorem keep_fields (hG : ∀ q, { G q with throws := q.throws } = q) (q : Procedure) :
    (G q).name = q.name ∧ (G q).inputs = q.inputs ∧ (G q).outputs = q.outputs ∧
      (G q).body = q.body :=
  ⟨(congrArg Procedure.name (hG q) :), (congrArg Procedure.inputs (hG q) :),
    (congrArg Procedure.outputs (hG q) :), (congrArg Procedure.body (hG q) :)⟩

/-- Changing the `throws` clauses of the procedures does not change which procedure a name
finds, up to that change. -/
private theorem findProcedure?_mapThrows (hG : ∀ q, { G q with throws := q.throws } = q)
    (n : ProcName) :
    UnorderedProgram.findProcedure? { Γ with procedures := Γ.procedures.map G } n =
      (Γ.findProcedure? n).map G := by
  have hname : (fun p => p.name == n) ∘ G = (fun p => p.name == n) := by
    funext p; simp only [Function.comp, (keep_fields hG p).1]
  simp only [UnorderedProgram.findProcedure?, List.find?_map, hname]

/-- Changing the `throws` clauses of the procedures does not change the targets of a virtual
call. -/
private theorem virtualTargets_mapThrows (hG : ∀ q, { G q with throws := q.throws } = q) :
    UnorderedProgram.virtualTargets { Γ with procedures := Γ.procedures.map G } =
      Γ.virtualTargets := by
  have hsub : UnorderedProgram.isSubtype { Γ with procedures := Γ.procedures.map G } =
      Γ.isSubtype := HeapExplicit.isSubtype_congr rfl
  funext o m
  simp only [UnorderedProgram.virtualTargets, UnorderedProgram.dispatchTargets,
    UnorderedProgram.overriders, findProcedure?_mapThrows hG, Option.isSome_map,
    ancestors_procs, hsub]

/-- A call is well typed after the change of the `throws` clauses exactly when it is before. -/
private theorem callTyped_mapThrows (hG : ∀ q, { G q with throws := q.throws } = q)
    {p p' : Procedure} (hi : p'.inputs = p.inputs) (ho : p'.outputs = p.outputs) (b : Body)
    (lhs : List Core.Expression.Ident) (q : ProcName) (args : List Expr) :
    callTyped { Γ with procedures := Γ.procedures.map G } p' b lhs q args =
      callTyped Γ p b lhs q args := by
  simp only [callTyped, findProcedure?_mapThrows hG]
  cases Γ.findProcedure? q with
  | none => rfl
  | some c =>
    obtain ⟨-, hci, hco, -⟩ := keep_fields hG c
    simp only [Option.map_some, hci, hco, argTyped, declAnn_procs, declTyOf_procs,
      eraseTy_procs, eraseExpr_procs, declAnn_params hi ho, declTyOf_params hi ho]

/-- A program whose procedures differ from those of a typed program `Γ` only in their `throws`
clauses is typed: `ProgTyped` reads a procedure's name, parameters and body, never its `throws`
clause. -/
theorem progTyped_mapThrows (hG : ∀ q, { G q with throws := q.throws } = q)
    (hty : ProgTyped Γ = true) :
    ProgTyped { Γ with procedures := Γ.procedures.map G } = true := by
  simp only [ProgTyped, List.all_map, List.all_eq_true, Function.comp] at hty ⊢
  intro p hp
  obtain ⟨-, hi, ho, hb⟩ := keep_fields hG p
  rw [hb]
  refine Eq.trans ?_ (hty p hp)
  congr 1
  funext b
  simp only [namesTyped, callsTyped, throwsTyped, refTyped, declAgrees, declTyOf_procs,
    declAnn_procs, eraseTy_procs, eraseExpr_procs, isObjTy_procs, virtualTargets_mapThrows hG,
    callTyped_mapThrows hG hi ho, hi, ho, declTyOf_params hi ho, declAnn_params hi ho]

end Throws

/-- `entriesNotCalled` returns a typed program from a typed input: the program it accepts is its
input. -/
theorem entriesNotCalled_progTyped {Γ : UnorderedProgram} {q : Program}
    (h : entriesNotCalled.run (.unordered Γ) = .ok q)
    (hty : ProgTyped (Program.unordered Γ).ctx = true) :
    ProgTyped q.ctx = true := by
  simp only [entriesNotCalled, Pass.onUnordered] at h
  split at h <;> cases h
  exact hty

/-- `entriesDoNotThrow` returns a typed program from a typed input: it changes only the `throws`
clauses of the entry procedures (`progTyped_mapThrows`). -/
theorem entriesDoNotThrow_progTyped {Γ : UnorderedProgram} {q : Program}
    (h : entriesDoNotThrow.run (.unordered Γ) = .ok q)
    (hty : ProgTyped (Program.unordered Γ).ctx = true) :
    ProgTyped q.ctx = true := by
  simp only [entriesDoNotThrow, Pass.onUnordered] at h
  cases h
  refine (progTyped_mapThrows (Γ := (Program.unordered Γ).ctx) (fun p => ?_) hty :)
  split <;> rfl

/-! ## The check that a program is typed -/

/-- A program that `progTypedCheck` accepts is its input, and it is typed (`ProgTyped`), as the
phase theorems of `InoutArgs` and `CopyAssignedInputs` read it (`InoutPre.typed`). -/
theorem progTypedCheck_typed {p q : Program} (h : progTypedCheck.run p = .ok q) :
    q = p ∧ ProgTyped q.ctx = true := by
  simp only [progTypedCheck] at h
  split at h
  · cases h; exact ⟨rfl, ‹_›⟩
  · cases h

/-- `progTypedCheck` trace-overapproximates its input: the program it accepts is its input, so
every finite run, terminal run and exiting run of the input from an entry frame is a run of the
output from that frame, with the same trace and the same final environment, and the initial
environment is well formed for the output. -/
theorem progTypedCheck_overapproximates {p q : Program} (h : progTypedCheck.run p = .ok q)
    (params : Core.Logic.InitEnvWFParams) :
    Imperative.Specification.Transform.OverapproximatesTracesUptoWhen (· = ·) (· = ·) (· = ·)
      (EventLang.cortex p) (EventLang.cortex q) some (fun _ => True) params params :=
  (progTypedCheck_typed h).1 ▸ cortex_overapproximates_self p params

end

end Cortex.Sem
