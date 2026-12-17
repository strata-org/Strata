/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Analysis.WPPipelineSoundness.NamesAvoid
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.NondetGround

public import Strata.Languages.Core.Analysis.WPPipelineSoundness.PropOpsBase
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.BodyRewrite
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.BodyRewriteBase
public import Strata.Languages.Core.Analysis.WPPipelineSoundness
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.PrefixesRecordedDef
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.UnreservedGate
public import Strata.Languages.Core.Analysis.WPPipelineSoundness.InsertLoopGate
import all Strata.Languages.Core.Analysis.WPPipelineSoundness.LoopElim
import all Strata.Languages.Core.FactoryEvalSoundWF
import Strata.Transform.NondetElimProps
import Strata.Transform.NondetElimCorrect
import Strata.DL.Imperative.StmtProps
import all Strata.Transform.NondetElim
import all Strata.Languages.Core.PipelinePhase
import all Strata.Transform.CoreTransform
import all Strata.DL.Imperative.Stmt
import all Strata.Languages.Core.Statement
import all Strata.DL.Imperative.Cmd
import all Strata.Languages.Core.Procedure
import all Strata.DL.Imperative.Procedure
import all Strata.DL.Lambda.DenoteEval.LExprDenoteEval
import all Strata.DL.Lambda.LTy
import all Strata.Transform.WP.WPCoreProgram
import Strata.Languages.Core.ProgramFactProps
import all Strata.Languages.Core.Program
import Strata.Languages.Core.Analysis.WPPipelineSoundness.TyVarFreeOut
import Strata.Languages.Core.Analysis.WPPipelineSoundness.FreshPrefixUnreserved
import Strata.Languages.Core.Analysis.WPPipelineSoundness.FreshPrefixNames
import Strata.Languages.Core.Analysis.WPPipelineSoundness.CheckedTransport

/-! # Name facts of bodies

The contract-wrapped form of a body (`Procedure.contractWrapped`) mentions no name a selection
picks when the body and the contract mention none
(`NondetElimPhase.blockNamesAvoid_contractWrapped`); a concatenation mentions none when its parts
mention none (`NondetElimPhase.blockNamesAvoid_append`).

Key theorems: `NondetElimPhase.blockNamesAvoid_append`,
`NondetElimPhase.blockNamesAvoid_contractWrapped`. -/

public section

namespace Core.Specification.Analysis.WPPipeline

open Core Imperative Lambda Core.Logic

variable {gb : String}

namespace NondetElimPhase

/-! ## The contract-wrapped body -/

/-- A concatenation mentions no name `N` selects when its parts mention none. -/
theorem blockNamesAvoid_append {N : Expression.Ident → Bool} :
    ∀ {a b : Statements}, blockNamesAvoid N a → blockNamesAvoid N b → blockNamesAvoid N (a ++ b)
  | [], _, _, hb => hb
  | _ :: _, _, ⟨hs, ha⟩, hb => ⟨hs, blockNamesAvoid_append ha hb⟩

/-- Commands reading only the expressions of `es` and writing nothing mention no name `N`
    selects when `es` read none. -/
private theorem blockNamesAvoid_checks {N : Expression.Ident → Bool} {cs : List Command}
    (hc : ∀ c ∈ cs, ∃ l e md, (c = .cmd (.assume l e md) ∨ c = .cmd (.assert l e md)) ∧
      (e = HasBool.tt (P := Expression) ∨ exprsNamesAvoid N [e])) :
    blockNamesAvoid N (cs.map Stmt.cmd) := by
  induction cs with
  | nil => trivial
  | cons c cs ih =>
    refine ⟨?_, ih fun c hc' => hc c (List.mem_cons_of_mem _ hc')⟩
    obtain ⟨l, e, md, hce, he⟩ := hc c List.mem_cons_self
    have hav : exprsNamesAvoid N [e] :=
      he.elim (fun h x hx => by
        obtain rfl := List.mem_singleton.1 hx; subst h
        simp [NamesAvoid, HasFvars.getFvars, HasBool.tt, Core.true, LExpr.boolConst,
          HasFvars.getTypedFvars, Expression.typedFvars]) id
    have hav := hav e List.mem_cons_self
    rcases hce with rfl | rfl <;>
    · intro x hx
      simp only [HasVarsImp.readVars, CmdExt.readVars, Cmd.getVars, HasVarsImp.modifiedVars,
        CmdExt.modifiedVars, Cmd.modifiedVars, HasVarsImp.definedVars, CmdExt.definedVars,
        Cmd.definedVars, HasTypedVarsImp.typedReadVars, CmdExt.typedReadVars,
        Cmd.getTypedVars, List.append_nil, List.mem_append] at hx
      exact hav x (List.mem_append.2 hx)

/-- The contract-wrapped form of a body mentions no name `N` selects when the body and the
    contract mention none. -/
theorem blockNamesAvoid_contractWrapped {N : Expression.Ident → Bool} {q : Core.Procedure}
    {ss : Statements} (hc : ContractNamesAvoid N q) (hb : blockNamesAvoid N ss) :
    blockNamesAvoid N (q.contractWrapped ss) := by
  refine blockNamesAvoid_append (blockNamesAvoid_append (blockNamesAvoid_checks ?_) hb)
    (blockNamesAvoid_checks ?_)
  · intro c hc'
    obtain ⟨⟨l, ch⟩, hm, rfl⟩ := List.mem_map.1 hc'
    exact ⟨l, ch.expr, ch.md, .inl rfl, .inr fun e he => List.mem_singleton.1 he ▸
      hc.2 _ (List.mem_append_left _ (List.mem_map_of_mem (f := (·.2.expr)) hm))⟩
  · intro c hc'
    obtain ⟨⟨l, ch⟩, hm, rfl⟩ := List.mem_map.1 hc'
    dsimp only
    split
    · exact ⟨_, _, _, .inl rfl, .inl rfl⟩
    · exact ⟨_, _, _, .inr rfl, .inr fun e he => List.mem_singleton.1 he ▸
        hc.2 _ (List.mem_append_right _ (List.mem_map_of_mem (f := (·.2.expr)) hm))⟩

end NondetElimPhase

end Core.Specification.Analysis.WPPipeline

end -- public section
