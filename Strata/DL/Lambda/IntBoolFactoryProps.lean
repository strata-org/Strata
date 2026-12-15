/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Lambda.IntBoolFactory
public import Strata.DL.Lambda.ConcreteEvalSubstOpaque
import all Strata.DL.Lambda.IntBoolFactory
import Strata.DL.Lambda.ConcreteEvalSubstOpaqueProps

/-! # Properties of the integer and Boolean operator builders

The concrete evaluators the builders of `IntBoolFactory` (`unaryOp`, `binaryOp`,
`heteroBinaryOp`, `ternaryOp`, `shortCircuitOp`) give commute with substituting sorts for
opaque types (`LFuncG.ConcreteEvalNatural`) and with renaming free variables
(`LFuncG.ConcreteEvalRenames`) and with renaming operators (`LFuncG.ConcreteEvalRenamesOps`): they
read literals through `LambdaLeanType.cevalTy` and build literals with `LambdaLeanType.mkConst`,
which none of these changes.

Key theorems: `unaryOp_concreteEvalNatural`, `binaryOp_concreteEvalNatural`,
`heteroBinaryOp_concreteEvalNatural`, `ternaryOp_concreteEvalNatural`,
`shortCircuitOp_concreteEvalNatural`, and their `_concreteEvalRenames` and
`_concreteEvalRenamesOps` counterparts.
-/

namespace Lambda
open LExpr LTy

public section

variable {T : LExprParams} [Inhabited T.IDMeta]

/-- The concrete evaluator of `unaryOp` commutes with `LExpr.substOpaque`. -/
theorem unaryOp_concreteEvalNatural {n : T.Identifier}
    {inTy outTy InValTy OutValTy} [ToString OutValTy]
    [hIn : LambdaLeanType inTy InValTy] [hOut : LambdaLeanType outTy OutValTy]
    {op : InValTy → OutValTy} {guard preconditions hInTy hOutTy h_precond} :
    (unaryOp (T := T) n op guard preconditions hInTy hOutTy h_precond).func.ConcreteEvalNatural
    := by
  intro ceval h σ _ _ md _ args res _ _ heval
  refine ⟨_, ?_, LExpr.DenotesAs.refl _⟩
  simp only [unaryOp, Option.some.injEq] at h; subst h
  rcases args with _ | ⟨x, _ | ⟨_, _⟩⟩
  · cases heval
  · have hx := hIn.cevalTy_substOpaque T σ x
    simp only [List.map_cons, List.map_nil] at heval ⊢
    rw [hx]
    revert heval
    cases LambdaLeanType.cevalTy (ValTy := InValTy) T x with
    | none => intro h; cases h
    | some a =>
      simp only []
      split
      · rename_i hg
        intro h; cases h
        exact congrArg some (hOut.mkConst_substOpaque T σ md (op a)).symm
      · intro h; cases h
  · cases heval

/-- The concrete evaluator of `unaryOp` commutes with `LExpr.relabelFvars`. -/
theorem unaryOp_concreteEvalRenames {n : T.Identifier}
    {inTy outTy InValTy OutValTy} [ToString OutValTy]
    [hIn : LambdaLeanType inTy InValTy] [hOut : LambdaLeanType outTy OutValTy]
    {op : InValTy → OutValTy} {guard preconditions hInTy hOutTy h_precond} :
    (unaryOp (T := T) n op guard preconditions hInTy hOutTy h_precond).func.ConcreteEvalRenames
    := by
  intro ceval h ρ md _ args res heval
  simp only [unaryOp, Option.some.injEq] at h; subst h
  rcases args with _ | ⟨x, _ | ⟨_, _⟩⟩
  · cases heval
  · have hx := hIn.cevalTy_relabelFvars T ρ x
    simp only [List.map_cons, List.map_nil] at heval ⊢
    rw [hx]
    revert heval
    cases LambdaLeanType.cevalTy (ValTy := InValTy) T x with
    | none => intro h; cases h
    | some a =>
      simp only []
      split
      · rename_i hg
        intro h; cases h
        exact congrArg some (hOut.mkConst_relabelFvars T ρ md (op a)).symm
      · intro h; cases h
  · cases heval

/-- The concrete evaluator of `binaryOp` commutes with `LExpr.substOpaque`. -/
theorem binaryOp_concreteEvalNatural {n : T.Identifier}
    {inTy outTy InValTy OutValTy} [ToString OutValTy]
    [hIn : LambdaLeanType inTy InValTy] [hOut : LambdaLeanType outTy OutValTy]
    {op : InValTy → InValTy → OutValTy} {guard preconditions hInTy hOutTy h_precond} :
    (binaryOp (T := T) n op guard preconditions hInTy hOutTy h_precond).func.ConcreteEvalNatural
    := by
  intro ceval h σ _ _ md _ args res _ _ heval
  refine ⟨_, ?_, LExpr.DenotesAs.refl _⟩
  simp only [binaryOp, Option.some.injEq] at h; subst h
  rcases args with _ | ⟨x, _ | ⟨y, _ | ⟨_, _⟩⟩⟩
  · cases heval
  · cases heval
  · have hx := hIn.cevalTy_substOpaque T σ x
    have hy := hIn.cevalTy_substOpaque T σ y
    simp only [List.map_cons, List.map_nil] at heval ⊢
    rw [hx, hy]
    revert heval
    cases LambdaLeanType.cevalTy (ValTy := InValTy) T x with
    | none => intro h; cases h
    | some a =>
      cases LambdaLeanType.cevalTy (ValTy := InValTy) T y with
      | none => intro h; cases h
      | some b =>
        simp only []
        split
        · intro h; cases h
          exact congrArg some (hOut.mkConst_substOpaque T σ md (op a b)).symm
        · intro h; cases h
  · cases heval

/-- The concrete evaluator of `binaryOp` commutes with `LExpr.relabelFvars`. -/
theorem binaryOp_concreteEvalRenames {n : T.Identifier}
    {inTy outTy InValTy OutValTy} [ToString OutValTy]
    [hIn : LambdaLeanType inTy InValTy] [hOut : LambdaLeanType outTy OutValTy]
    {op : InValTy → InValTy → OutValTy} {guard preconditions hInTy hOutTy h_precond} :
    (binaryOp (T := T) n op guard preconditions hInTy hOutTy h_precond).func.ConcreteEvalRenames
    := by
  intro ceval h ρ md _ args res heval
  simp only [binaryOp, Option.some.injEq] at h; subst h
  rcases args with _ | ⟨x, _ | ⟨y, _ | ⟨_, _⟩⟩⟩
  · cases heval
  · cases heval
  · have hx := hIn.cevalTy_relabelFvars T ρ x
    have hy := hIn.cevalTy_relabelFvars T ρ y
    simp only [List.map_cons, List.map_nil] at heval ⊢
    rw [hx, hy]
    revert heval
    cases LambdaLeanType.cevalTy (ValTy := InValTy) T x with
    | none => intro h; cases h
    | some a =>
      cases LambdaLeanType.cevalTy (ValTy := InValTy) T y with
      | none => intro h; cases h
      | some b =>
        simp only []
        split
        · intro h; cases h
          exact congrArg some (hOut.mkConst_relabelFvars T ρ md (op a b)).symm
        · intro h; cases h
  · cases heval

/-- The concrete evaluator of `heteroBinaryOp` commutes with `LExpr.substOpaque`. -/
theorem heteroBinaryOp_concreteEvalNatural {n : T.Identifier}
    {inTy1 inTy2 outTy InValTy1 InValTy2 OutValTy} [ToString OutValTy]
    [hIn1 : LambdaLeanType inTy1 InValTy1] [hIn2 : LambdaLeanType inTy2 InValTy2]
    [hOut : LambdaLeanType outTy OutValTy]
    {op : InValTy1 → InValTy2 → OutValTy} {guard preconditions hInTy1 hInTy2 hOutTy h_precond} :
    (heteroBinaryOp (T := T) n op guard preconditions hInTy1 hInTy2 hOutTy
      h_precond).func.ConcreteEvalNatural := by
  intro ceval h σ _ _ md _ args res _ _ heval
  refine ⟨_, ?_, LExpr.DenotesAs.refl _⟩
  simp only [heteroBinaryOp, Option.some.injEq] at h; subst h
  rcases args with _ | ⟨x, _ | ⟨y, _ | ⟨_, _⟩⟩⟩
  · cases heval
  · cases heval
  · have hx := hIn1.cevalTy_substOpaque T σ x
    have hy := hIn2.cevalTy_substOpaque T σ y
    simp only [List.map_cons, List.map_nil] at heval ⊢
    rw [hx, hy]
    revert heval
    cases LambdaLeanType.cevalTy (ValTy := InValTy1) T x with
    | none => intro h; cases h
    | some a =>
      cases LambdaLeanType.cevalTy (ValTy := InValTy2) T y with
      | none => intro h; cases h
      | some b =>
        simp only []
        split
        · intro h; cases h
          exact congrArg some (hOut.mkConst_substOpaque T σ md (op a b)).symm
        · intro h; cases h
  · cases heval

/-- The concrete evaluator of `heteroBinaryOp` commutes with `LExpr.relabelFvars`. -/
theorem heteroBinaryOp_concreteEvalRenames {n : T.Identifier}
    {inTy1 inTy2 outTy InValTy1 InValTy2 OutValTy} [ToString OutValTy]
    [hIn1 : LambdaLeanType inTy1 InValTy1] [hIn2 : LambdaLeanType inTy2 InValTy2]
    [hOut : LambdaLeanType outTy OutValTy]
    {op : InValTy1 → InValTy2 → OutValTy} {guard preconditions hInTy1 hInTy2 hOutTy h_precond} :
    (heteroBinaryOp (T := T) n op guard preconditions hInTy1 hInTy2 hOutTy
      h_precond).func.ConcreteEvalRenames := by
  intro ceval h ρ md _ args res heval
  simp only [heteroBinaryOp, Option.some.injEq] at h; subst h
  rcases args with _ | ⟨x, _ | ⟨y, _ | ⟨_, _⟩⟩⟩
  · cases heval
  · cases heval
  · have hx := hIn1.cevalTy_relabelFvars T ρ x
    have hy := hIn2.cevalTy_relabelFvars T ρ y
    simp only [List.map_cons, List.map_nil] at heval ⊢
    rw [hx, hy]
    revert heval
    cases LambdaLeanType.cevalTy (ValTy := InValTy1) T x with
    | none => intro h; cases h
    | some a =>
      cases LambdaLeanType.cevalTy (ValTy := InValTy2) T y with
      | none => intro h; cases h
      | some b =>
        simp only []
        split
        · intro h; cases h
          exact congrArg some (hOut.mkConst_relabelFvars T ρ md (op a b)).symm
        · intro h; cases h
  · cases heval

/-- The concrete evaluator of `ternaryOp` commutes with `LExpr.substOpaque`. -/
theorem ternaryOp_concreteEvalNatural {n : T.Identifier}
    {inTy1 inTy2 inTy3 outTy InValTy1 InValTy2 InValTy3 OutValTy} [ToString OutValTy]
    [hIn1 : LambdaLeanType inTy1 InValTy1] [hIn2 : LambdaLeanType inTy2 InValTy2]
    [hIn3 : LambdaLeanType inTy3 InValTy3] [hOut : LambdaLeanType outTy OutValTy]
    {op : InValTy1 → InValTy2 → InValTy3 → OutValTy} {hInTy1 hInTy2 hInTy3 hOutTy names hnames} :
    (ternaryOp (T := T) n op hInTy1 hInTy2 hInTy3 hOutTy names
      hnames).func.ConcreteEvalNatural := by
  intro ceval h σ _ _ md _ args res _ _ heval
  refine ⟨_, ?_, LExpr.DenotesAs.refl _⟩
  simp only [ternaryOp, Option.some.injEq] at h; subst h
  rcases args with _ | ⟨x, _ | ⟨y, _ | ⟨w, _ | ⟨_, _⟩⟩⟩⟩
  · cases heval
  · cases heval
  · cases heval
  · have hx := hIn1.cevalTy_substOpaque T σ x
    have hy := hIn2.cevalTy_substOpaque T σ y
    have hw := hIn3.cevalTy_substOpaque T σ w
    simp only [List.map_cons, List.map_nil] at heval ⊢
    rw [hx, hy, hw]
    revert heval
    cases LambdaLeanType.cevalTy (ValTy := InValTy1) T x with
    | none => intro h; cases h
    | some a =>
      cases LambdaLeanType.cevalTy (ValTy := InValTy2) T y with
      | none => intro h; cases h
      | some b =>
        cases LambdaLeanType.cevalTy (ValTy := InValTy3) T w with
        | none => intro h; cases h
        | some c =>
          intro h; cases h
          exact congrArg some (hOut.mkConst_substOpaque T σ md (op a b c)).symm
  · cases heval

/-- The concrete evaluator of `ternaryOp` commutes with `LExpr.relabelFvars`. -/
theorem ternaryOp_concreteEvalRenames {n : T.Identifier}
    {inTy1 inTy2 inTy3 outTy InValTy1 InValTy2 InValTy3 OutValTy} [ToString OutValTy]
    [hIn1 : LambdaLeanType inTy1 InValTy1] [hIn2 : LambdaLeanType inTy2 InValTy2]
    [hIn3 : LambdaLeanType inTy3 InValTy3] [hOut : LambdaLeanType outTy OutValTy]
    {op : InValTy1 → InValTy2 → InValTy3 → OutValTy} {hInTy1 hInTy2 hInTy3 hOutTy names hnames} :
    (ternaryOp (T := T) n op hInTy1 hInTy2 hInTy3 hOutTy names
      hnames).func.ConcreteEvalRenames := by
  intro ceval h ρ md _ args res heval
  simp only [ternaryOp, Option.some.injEq] at h; subst h
  rcases args with _ | ⟨x, _ | ⟨y, _ | ⟨w, _ | ⟨_, _⟩⟩⟩⟩
  · cases heval
  · cases heval
  · cases heval
  · have hx := hIn1.cevalTy_relabelFvars T ρ x
    have hy := hIn2.cevalTy_relabelFvars T ρ y
    have hw := hIn3.cevalTy_relabelFvars T ρ w
    simp only [List.map_cons, List.map_nil] at heval ⊢
    rw [hx, hy, hw]
    revert heval
    cases LambdaLeanType.cevalTy (ValTy := InValTy1) T x with
    | none => intro h; cases h
    | some a =>
      cases LambdaLeanType.cevalTy (ValTy := InValTy2) T y with
      | none => intro h; cases h
      | some b =>
        cases LambdaLeanType.cevalTy (ValTy := InValTy3) T w with
        | none => intro h; cases h
        | some c =>
          intro h; cases h
          exact congrArg some (hOut.mkConst_relabelFvars T ρ md (op a b c)).symm
  · cases heval

/-- The concrete evaluator of `shortCircuitOp` commutes with `LExpr.substOpaque`. -/
theorem shortCircuitOp_concreteEvalNatural {n : T.Identifier} {absorb decided : Bool} :
    (shortCircuitOp (T := T) n absorb decided).func.ConcreteEvalNatural := by
  intro ceval h σ _ _ md _ args res _ _ heval
  refine ⟨_, ?_, LExpr.DenotesAs.refl _⟩
  simp only [shortCircuitOp, Option.some.injEq] at h; subst h
  rcases args with _ | ⟨x, _ | ⟨y, _ | ⟨_, _⟩⟩⟩
  · cases heval
  · cases heval
  · have hx := (inferInstance : LambdaLeanType .bool Bool).cevalTy_substOpaque T σ x
    simp only [List.map_cons, List.map_nil] at heval ⊢
    rw [hx]
    revert heval
    cases LambdaLeanType.cevalTy (ValTy := Bool) T x with
    | none => intro h; cases h
    | some a =>
      simp only []
      split
      · intro h; cases h; rfl
      · intro h; cases h; rfl
  · cases heval

/-- The concrete evaluator of `shortCircuitOp` commutes with `LExpr.relabelFvars`. -/
theorem shortCircuitOp_concreteEvalRenames {n : T.Identifier} {absorb decided : Bool} :
    (shortCircuitOp (T := T) n absorb decided).func.ConcreteEvalRenames := by
  intro ceval h ρ md _ args res heval
  simp only [shortCircuitOp, Option.some.injEq] at h; subst h
  rcases args with _ | ⟨x, _ | ⟨y, _ | ⟨_, _⟩⟩⟩
  · cases heval
  · cases heval
  · have hx := (inferInstance : LambdaLeanType .bool Bool).cevalTy_relabelFvars T ρ x
    simp only [List.map_cons, List.map_nil] at heval ⊢
    rw [hx]
    revert heval
    cases LambdaLeanType.cevalTy (ValTy := Bool) T x with
    | none => intro h; cases h
    | some a =>
      simp only []
      split
      · intro h; cases h; rfl
      · intro h; cases h; rfl
  · cases heval

/-! ### Renaming operators

The builders read literals through `LambdaLeanType.cevalTy` and build them with
`LambdaLeanType.mkConst`, which renaming operators changes neither of, so they commute with it
(`LFuncG.ConcreteEvalRenamesOps`) for any kept names. -/

/-- The concrete evaluator of `unaryOp` commutes with `LExpr.renameOps`. -/
theorem unaryOp_concreteEvalRenamesOps {n : T.Identifier}
    {inTy outTy InValTy OutValTy} [ToString OutValTy]
    [hIn : LambdaLeanType inTy InValTy] [hOut : LambdaLeanType outTy OutValTy]
    {op : InValTy → OutValTy} {guard preconditions hInTy hOutTy h_precond}
    {keep : String → Prop} :
    (unaryOp (T := T) n op guard preconditions hInTy hOutTy h_precond).func.ConcreteEvalRenamesOps
      keep := by
  intro ceval h g _ md _ args res _ heval
  simp only [unaryOp, Option.some.injEq] at h; subst h
  rcases args with _ | ⟨x, _ | ⟨_, _⟩⟩
  · cases heval
  · have hx := hIn.cevalTy_renameOps T g x
    simp only [List.map_cons, List.map_nil] at heval ⊢
    rw [hx]
    revert heval
    cases LambdaLeanType.cevalTy (ValTy := InValTy) T x with
    | none => intro h; cases h
    | some a =>
      simp only []
      split
      · intro h; cases h
        exact congrArg some (hOut.mkConst_renameOps T g md (op a)).symm
      · intro h; cases h
  · cases heval

/-- The concrete evaluator of `binaryOp` commutes with `LExpr.renameOps`. -/
theorem binaryOp_concreteEvalRenamesOps {n : T.Identifier}
    {inTy outTy InValTy OutValTy} [ToString OutValTy]
    [hIn : LambdaLeanType inTy InValTy] [hOut : LambdaLeanType outTy OutValTy]
    {op : InValTy → InValTy → OutValTy} {guard preconditions hInTy hOutTy h_precond}
    {keep : String → Prop} :
    (binaryOp (T := T) n op guard preconditions hInTy hOutTy h_precond).func.ConcreteEvalRenamesOps
      keep := by
  intro ceval h g _ md _ args res _ heval
  simp only [binaryOp, Option.some.injEq] at h; subst h
  rcases args with _ | ⟨x, _ | ⟨y, _ | ⟨_, _⟩⟩⟩
  · cases heval
  · cases heval
  · have hx := hIn.cevalTy_renameOps T g x
    have hy := hIn.cevalTy_renameOps T g y
    simp only [List.map_cons, List.map_nil] at heval ⊢
    rw [hx, hy]
    revert heval
    cases LambdaLeanType.cevalTy (ValTy := InValTy) T x with
    | none => intro h; cases h
    | some a =>
      cases LambdaLeanType.cevalTy (ValTy := InValTy) T y with
      | none => intro h; cases h
      | some b =>
        simp only []
        split
        · intro h; cases h
          exact congrArg some (hOut.mkConst_renameOps T g md (op a b)).symm
        · intro h; cases h
  · cases heval

/-- The concrete evaluator of `heteroBinaryOp` commutes with `LExpr.renameOps`. -/
theorem heteroBinaryOp_concreteEvalRenamesOps {n : T.Identifier}
    {inTy1 inTy2 outTy InValTy1 InValTy2 OutValTy} [ToString OutValTy]
    [hIn1 : LambdaLeanType inTy1 InValTy1] [hIn2 : LambdaLeanType inTy2 InValTy2]
    [hOut : LambdaLeanType outTy OutValTy]
    {op : InValTy1 → InValTy2 → OutValTy} {guard preconditions hInTy1 hInTy2 hOutTy h_precond}
    {keep : String → Prop} :
    (heteroBinaryOp (T := T) n op guard preconditions hInTy1 hInTy2 hOutTy
      h_precond).func.ConcreteEvalRenamesOps keep := by
  intro ceval h g _ md _ args res _ heval
  simp only [heteroBinaryOp, Option.some.injEq] at h; subst h
  rcases args with _ | ⟨x, _ | ⟨y, _ | ⟨_, _⟩⟩⟩
  · cases heval
  · cases heval
  · have hx := hIn1.cevalTy_renameOps T g x
    have hy := hIn2.cevalTy_renameOps T g y
    simp only [List.map_cons, List.map_nil] at heval ⊢
    rw [hx, hy]
    revert heval
    cases LambdaLeanType.cevalTy (ValTy := InValTy1) T x with
    | none => intro h; cases h
    | some a =>
      cases LambdaLeanType.cevalTy (ValTy := InValTy2) T y with
      | none => intro h; cases h
      | some b =>
        simp only []
        split
        · intro h; cases h
          exact congrArg some (hOut.mkConst_renameOps T g md (op a b)).symm
        · intro h; cases h
  · cases heval

/-- The concrete evaluator of `ternaryOp` commutes with `LExpr.renameOps`. -/
theorem ternaryOp_concreteEvalRenamesOps {n : T.Identifier}
    {inTy1 inTy2 inTy3 outTy InValTy1 InValTy2 InValTy3 OutValTy} [ToString OutValTy]
    [hIn1 : LambdaLeanType inTy1 InValTy1] [hIn2 : LambdaLeanType inTy2 InValTy2]
    [hIn3 : LambdaLeanType inTy3 InValTy3] [hOut : LambdaLeanType outTy OutValTy]
    {op : InValTy1 → InValTy2 → InValTy3 → OutValTy} {hInTy1 hInTy2 hInTy3 hOutTy names hnames}
    {keep : String → Prop} :
    (ternaryOp (T := T) n op hInTy1 hInTy2 hInTy3 hOutTy names
      hnames).func.ConcreteEvalRenamesOps keep := by
  intro ceval h g _ md _ args res _ heval
  simp only [ternaryOp, Option.some.injEq] at h; subst h
  rcases args with _ | ⟨x, _ | ⟨y, _ | ⟨w, _ | ⟨_, _⟩⟩⟩⟩
  · cases heval
  · cases heval
  · cases heval
  · have hx := hIn1.cevalTy_renameOps T g x
    have hy := hIn2.cevalTy_renameOps T g y
    have hw := hIn3.cevalTy_renameOps T g w
    simp only [List.map_cons, List.map_nil] at heval ⊢
    rw [hx, hy, hw]
    revert heval
    cases LambdaLeanType.cevalTy (ValTy := InValTy1) T x with
    | none => intro h; cases h
    | some a =>
      cases LambdaLeanType.cevalTy (ValTy := InValTy2) T y with
      | none => intro h; cases h
      | some b =>
        cases LambdaLeanType.cevalTy (ValTy := InValTy3) T w with
        | none => intro h; cases h
        | some c =>
          intro h; cases h
          exact congrArg some (hOut.mkConst_renameOps T g md (op a b c)).symm
  · cases heval

/-- The concrete evaluator of `shortCircuitOp` commutes with `LExpr.renameOps`. -/
theorem shortCircuitOp_concreteEvalRenamesOps {n : T.Identifier} {absorb decided : Bool}
    {keep : String → Prop} :
    (shortCircuitOp (T := T) n absorb decided).func.ConcreteEvalRenamesOps keep := by
  intro ceval h g _ md _ args res _ heval
  simp only [shortCircuitOp, Option.some.injEq] at h; subst h
  rcases args with _ | ⟨x, _ | ⟨y, _ | ⟨_, _⟩⟩⟩
  · cases heval
  · cases heval
  · have hx := (inferInstance : LambdaLeanType .bool Bool).cevalTy_renameOps T g x
    simp only [List.map_cons, List.map_nil] at heval ⊢
    rw [hx]
    revert heval
    cases LambdaLeanType.cevalTy (ValTy := Bool) T x with
    | none => intro h; cases h
    | some a =>
      simp only []
      split
      · intro h; cases h; rfl
      · intro h; cases h; rfl
  · cases heval

end -- public section

end Lambda
