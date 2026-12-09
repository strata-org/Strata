/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import Strata.Transform.PassiveVCOverapproxSpec
import all Strata.Util.ListMap
import all Strata.DL.Lambda.LTy
import Strata.Util.OrderedSetProps
import Strata.DL.Lambda.LExprWFProps

/-! The typing precondition `StructuredPre` of the passive VC phase holds for the check of
`procedure P(inout x : int) {}`: `init x : int` (nondeterministic), then the snapshot
`init (old x) : int := x`. The snapshot's unannotated read of `x` is not a typed expression,
so the untyped list is not well typed; the precondition reads the snapshot at `int`. -/

namespace Core.PassiveVC.Test

open Imperative

/-- `procedure P(inout x : int) {}`. -/
def inoutP : Procedure :=
  { header := { name := "P", typeArgs := [], inputs := [("x", .int)], outputs := [("x", .int)] }
    spec := { preconditions := [], postconditions := [] }
    body := .structured [] false }

/-- The check statements of `inoutP`: the parameter declaration and the snapshot. -/
theorem inoutP_verifyStmts : verifyStmts inoutP [] =
    [Statement.init "x" (.forAll [] .int) .nondet #[],
     Statement.init (CoreIdent.mkOld "x") (.forAll [] .int)
       (.det (.fvar (ExprSourceLoc.synthesized "transform") "x" none)) #[]] := by
  simp [verifyStmts, ProcBodyVerify.paramInits, ProcBodyVerify.oldInits, inoutP,
    Procedure.Header.getInoutParams, getInoutParams, Procedure.Header.getOutputOnlyParams,
    Procedure.contractWrapped, Check.assumes, Check.asserts, ListMap.toList, ListMap.keys]

/-- `StructuredPre` holds for the check of `inoutP`. -/
example : StructuredPre (verifyStmts inoutP []) := by
  rw [inoutP_verifyStmts]
  have ht : Expression.Typed (.fvar (ExprSourceLoc.synthesized "transform") "x" (some .int))
      (.forAll [] .int) :=
    ⟨.int, rfl, rfl, fun _ _ h => by
      simp only [Lambda.LExpr.freeVars, List.mem_singleton, Prod.mk.injEq] at h
      exact ⟨_, h.2, rfl⟩, .fvar⟩
  have hg : ∃ τ, (Lambda.LTy.forAll [] .int).toMonoType? = some τ ∧ τ.IsGround := ⟨.int, rfl, rfl⟩
  refine ⟨?_, ⟨⟨?_, ?_, ?_⟩, fun y => y = "x" ∨ y = CoreIdent.mkOld "x", ?_⟩, ?_⟩
  · simp [Block.freeVars, exprFV, HasFvars.getFvars, Strata.Util.OrderedSet.mem_eraseDups,
      Lambda.getVars_eq_freeVars_idents, Lambda.LExpr.freeVars]
  · simp [typeOldSnapshots, Command.typeOldSnapshot, Block.rhsTyped, Stmt.rhsTyped,
      CmdExt.rhsTyped, ht]
  · simp [typeOldSnapshots, Command.typeOldSnapshot, Block.condsTyped, Stmt.condsTyped,
      CmdExt.condsTyped]
  · simp [typeOldSnapshots, Command.typeOldSnapshot, Block.fvarTypesWellAnnotated,
      Stmt.fvarTypesWellAnnotated, VarTyping.annotates, VarTyping.extend, Stmt.typedDefinedVars,
      HasTypedVarsImp.typedReadVars, HasTypedVarsImp.typedDefinedVars, CmdExt.typedReadVars,
      CmdExt.typedDefinedVars, Cmd.getTypedVars, Cmd.typedDefinedVars, ExprOrNondet.getTypedVars,
      HasFvars.getTypedFvars, Expression.typedFvars, Lambda.LExpr.freeVars]
  · simp [typeOldSnapshots, Command.typeOldSnapshot, Block.nondetGround, Stmt.nondetGround,
      CmdExt.nondetGround, ExprOrNondet.feeds, hg]
  · simp [Block.exitsCoveredByBlocks, Stmt.exitsCoveredByBlocks, Block.NoShadow, Stmt.NoShadow,
      Stmt.scopeDefs, Command.definedVars, CmdExt.definedVars, Cmd.definedVars,
      CoreIdent.mkOld, CoreIdent.oldStr]

/-- Without typing the snapshot read the list is not well typed. -/
example : ¬ Statements.WellTyped (fun _ => none) (verifyStmts inoutP []) := by
  rw [inoutP_verifyStmts]
  rintro ⟨⟨hr, -⟩, -⟩
  simp only [Block.rhsTyped, Stmt.rhsTyped, CmdExt.rhsTyped] at hr
  obtain ⟨-, ⟨-, -, -, ha, -⟩, -⟩ := hr
  obtain ⟨_, h, -⟩ := ha "x" none (by simp [Lambda.LExpr.freeVars])
  cases h

end Core.PassiveVC.Test
