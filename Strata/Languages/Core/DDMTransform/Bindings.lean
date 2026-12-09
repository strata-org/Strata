/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Identifiers

/-! # Procedure parameter bindings

The modes a procedure parameter is declared with, and the rule by which the parser reads a
procedure's inputs and outputs off its parameters. The printer orders the parameters it prints
by the same rule, so that they read back as they are. `partitionBindings_nil`,
`partitionBindings_cons_input`, `partitionBindings_cons_out` and `partitionBindings_cons_inout`
compute the rule one parameter at a time; they sit beside it so that a module that does not see its
body can rewrite with them. -/

public section

namespace Strata

/-- The mode a procedure parameter is declared with: plain, `out`, `inout` or `@[cases]`. -/
inductive BindingKind where
  | input | out | inout | cases
  deriving DecidableEq, Repr

/-- The inputs and the outputs of a procedure declared with the parameters `params`, each in
    declaration order: the inputs are its plain, inout and cases parameters, the outputs its out
    and inout ones. -/
def partitionBindings (params : List (Core.CoreIdent × Lambda.LMonoTy × BindingKind)) :
    List (Core.CoreIdent × Lambda.LMonoTy) × List (Core.CoreIdent × Lambda.LMonoTy) :=
  (params.filterMap fun (id, ty, kind) =>
      if kind == .input || kind == .inout || kind == .cases then some (id, ty) else none,
    params.filterMap fun (id, ty, kind) =>
      if kind == .out || kind == .inout then some (id, ty) else none)

/-- No parameters declare no inputs and no outputs: the base case of computing the split one
    parameter at a time. -/
theorem partitionBindings_nil : partitionBindings [] = ([], []) := by simp [partitionBindings]

/-- A plain parameter declared first is the first input and is no output. -/
theorem partitionBindings_cons_input (id : Core.CoreIdent) (ty : Lambda.LMonoTy) (ps) :
    partitionBindings ((id, ty, .input) :: ps) =
      ((id, ty) :: (partitionBindings ps).1, (partitionBindings ps).2) := by
  simp [partitionBindings]

/-- An `out` parameter declared first is the first output and is no input. -/
theorem partitionBindings_cons_out (id : Core.CoreIdent) (ty : Lambda.LMonoTy) (ps) :
    partitionBindings ((id, ty, .out) :: ps) =
      ((partitionBindings ps).1, (id, ty) :: (partitionBindings ps).2) := by
  simp [partitionBindings]

/-- An inout parameter declared first is the first input and the first output. -/
theorem partitionBindings_cons_inout (id : Core.CoreIdent) (ty : Lambda.LMonoTy) (ps) :
    partitionBindings ((id, ty, .inout) :: ps) =
      ((id, ty) :: (partitionBindings ps).1, (id, ty) :: (partitionBindings ps).2) := by
  simp [partitionBindings]

end Strata

end
