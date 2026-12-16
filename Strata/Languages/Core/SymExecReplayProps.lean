/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.SymExecReplay
import all Strata.Languages.Core.SymExecReplay

/-! # Properties of replay (`Core.SymExecReplay`)

Key theorem: `oracleForW_syms`.
-/

namespace Core.SymExec

public section

/-- A record with no merges is replayed as the plain list of its symbols' values, spending no
    work. -/
theorem oracleForW_syms (pick : Expression.Expr → StateM Nat (Option Bool))
    (val : Expression.Expr → Option Expression.Expr) (w : Nat) :
    ∀ xs : List Expression.Expr, (oracleForW pick val (xs.map .sym)).run w = (xs.mapM val, w)
  | [] => by
    simp only [List.map_nil, oracleForW, StateT.run_pure, List.mapM_nil, Option.pure_def]
    rfl
  | x :: xs => by
    cases hv : val x
    · simp only [List.map_cons, oracleForW, hv, StateT.run_pure, List.mapM_cons,
        Option.pure_def, Option.bind_eq_bind, Option.bind_none]
      rfl
    · simp only [List.map_cons, oracleForW, hv, bind_pure_comp, StateT.run_map,
        oracleForW_syms pick val w xs, List.mapM_cons, Option.pure_def, Option.bind_eq_bind,
        Option.bind_some]
      cases xs.mapM val <;> rfl

end

end Core.SymExec
