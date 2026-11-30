/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import Strata.DL.Semantics.Monadic.VCGen.Tactic
import Strata.DL.Imperative.Monadic.Denote

/-! # The generic VC generator on the machine of the monadic semantics -/

namespace Imperative.Monadic.VCGenStepTest

open Strata.Semantics.Monadic

variable {P : PureExpr} [HasOldIdent P] [HasFvar P] [HasFvars P] [DecidableEq P.Expr]
  [DecidableEq P.Ty] {Hdr : Type} [DecidableEq Hdr] [Inhabited Hdr] [ProcedureHeader P Hdr]
  [ProcedureTypeInstantiation P Hdr]
  (R : Runtime P) (π : String → Option (Procedure P (CmdExt P) Hdr)) (mode : CallMode)
  (chk : R.Event → Bool) (tc : TypeConstructor) (md : MetaData P) (ρ : REnv P R)

/-- The block `b: { type declaration; exit b }`. -/
def prog (tc : TypeConstructor) (md : MetaData P) : Stmt P (CmdExt P) :=
  .block "b" [.typeDecl tc md, .exit "b" md] md

-- The whole run of `prog` ends normally, by the generic VC generator unfolding the machine.
example (s : MState P R) :
    wp (denote R π mode chk "p" (.stmt (.stmt (prog tc md) ρ)) : MachM R (Outcome P R))
      (fun o _ => o = .normal { ρ with store := ρ.store.project ρ.store }) EPost.noFail s := by
  wp_vcgen
  all_goals simp_all

end Imperative.Monadic.VCGenStepTest
