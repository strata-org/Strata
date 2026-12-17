/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Analysis.WPPipelineSoundness.NamesAvoid

import all Strata.DL.Imperative.Stmt
import all Strata.DL.Imperative.Cmd
import all Strata.DL.Imperative.CmdCallFormals
import Strata.DL.Imperative.StmtProps

/-! # The typing after the definitions of a statement list

`PrecondElim.extendBlock Γ ss` extends the typing `Γ` with the typed variables each statement of
`ss` defines, in order. It types the variables the list does not define at top level as `Γ` does
(`extendBlock_of_not_mem`).

Key definition: `PrecondElim.extendBlock`. -/

public section

namespace Core.Specification.Analysis.WPPipeline.PrecondElim
open Core.Specification.Analysis.WPPipeline.PrecondElimFacts

open Core Imperative Lambda

/-- The typing after the definitions of the statement list `ss`. -/
@[expose] def extendBlock (Γ : VarTyping Expression) (ss : Statements) : VarTyping Expression :=
  ss.foldl (fun Γ s => Γ.extend (Stmt.typedDefinedVars s)) Γ

/-- The variables a statement defines with their types are among those it defines. -/
private theorem typedDefinedVars_names (s : Statement) :
    ∀ x ∈ (Stmt.typedDefinedVars s).map Prod.fst, x ∈ Stmt.definedVars s true := by
  rcases s with ((x | _ | _ | _ | _) | _) | _ | _ | _ | _ | _ <;>
    simp [Stmt.typedDefinedVars, HasTypedVarsImp.typedDefinedVars, CmdExt.typedDefinedVars,
      Cmd.typedDefinedVars, HasVarsImp.definedVars, CmdExt.definedVars, Cmd.definedVars]

/-- The typing after the definitions of a list types the variables it does not define at top
    level as before. -/
private theorem extendBlock_of_not_mem {Γ : VarTyping Expression} {a : Statements}
    {x : Expression.Ident} (hx : x ∉ Block.definedVars a true) : extendBlock Γ a x = Γ x := by
  induction a generalizing Γ with
  | nil => rfl
  | cons s a ih =>
    simp only [Block.definedVars, List.mem_append, not_or] at hx
    exact (ih hx.2).trans (VarTyping.extend_of_not_mem (hx.1 <| typedDefinedVars_names s x ·))

end Core.Specification.Analysis.WPPipeline.PrecondElim

end -- public section
