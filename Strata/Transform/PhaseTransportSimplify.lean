/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.PhaseTransportTransfer
public import Strata.Transform.SimplifyCorrect
import all Strata.Transform.Simplify
import all Strata.Transform.Simplify.Precondition
import all Strata.Transform.Simplify.EvalSoundFold
import all Strata.Transform.Simplify.ExprCorrect
import all Strata.Languages.Core.PipelinePhase
import Strata.DL.Lambda.LExprWFProps

/-! # Simplification keeps the precondition of the bracketed CFG contract triple

Simplification rewrites each contract clause by the partial evaluator from a context that
records no value, which brings in no free variable when the context's factory is well-formed
(`Core.Transport.simplifyExpr_getFvars`), and keeps the headers and the CFG bodies. So every
procedure of its output meets `Core.Transport.BracketPre` when every procedure of its input
does and the factory a run builds is well-formed
(`Core.Transport.simplifyPhase_keeps_bracketPre`).

Key theorems: `Core.Transport.simplifyExpr_getFvars`,
`Core.Transport.simplifyProcedure_bracketPre`, `Core.Transport.simplifyPhase_keeps_bracketPre`. -/

namespace Core
namespace Transport

open Lambda Imperative PassiveVC Simplify

public section

/-- **Simplifying an expression from a fresh context introduces no free variable** when the
    context's factory is well-formed: the context records no value, so every variable of the
    result is one of the expression. -/
theorem simplifyExpr_getFvars {base : Ctx} (hfresh : base.Fresh)
    (hwf : Lambda.FactoryWF base.factory) {e : Expression.Expr} {x : Expression.Ident}
    (hx : x ∈ HasFvars.getFvars (P := Expression) (simplifyExpr base e)) :
    x ∈ HasFvars.getFvars (P := Expression) e := by
  have hok : base.FactoriesOK := ⟨hfresh.1, hfresh.1 ▸ factoryWF_withoutInline hwf⟩
  have hnone : ∀ y r, valuesEnv base y = some r → False := fun y r h => by
    simp [valuesEnv, show base.values = [] from hfresh.2, Map.find?] at h
  have hin : (simplifyExpr base e).NamesIn
      (fun y : Expression.Ident => y ∈ HasFvars.getFvars (P := Expression) e) := by
    refine simplifyExpr_inv hok (fun hsub hr hq => hr.namesIn hok.2
      (fun y r hy => (hnone y r (hsub y r hy)).elim) hq) fun y ty hy => ?_
    change y ∈ LExpr.LExpr.getVars e
    rw [getVars_eq_freeVars_idents]
    exact List.mem_map.2 ⟨_, hy, rfl⟩
  change x ∈ LExpr.LExpr.getVars (simplifyExpr base e) at hx
  rw [getVars_eq_freeVars_idents] at hx
  obtain ⟨⟨y, ty⟩, hy, rfl⟩ := List.mem_map.1 hx
  exact hin y ty hy

/-- Simplifying the clauses of a contract from a fresh context with a well-formed factory gives
    clauses that read no more. -/
private theorem rel₂_simplify {base : Ctx} (hfresh : base.Fresh)
    (hwf : Lambda.FactoryWF base.factory) (l : List (String × Procedure.Check)) :
    List.Rel₂ ClauseReadsLe (l.map fun (n, c) => (n, { c with expr := simplifyExpr base c.expr }))
      l :=
  rel₂_map_of fun _ _ => ⟨rfl, fun _ hx => simplifyExpr_getFvars hfresh hwf hx⟩

/-- **A procedure simplified from a fresh context with a well-formed factory keeps
    `BracketPre`.** -/
theorem simplifyProcedure_bracketPre {base : Ctx} (hfresh : base.Fresh)
    (hwf : Lambda.FactoryWF base.factory) {p : Procedure} (hp : BracketPre p) :
    BracketPre (simplifyProcedure base p) := by
  have hs : BracketPre (simplifySpec base p) :=
    hp.transfer rfl rfl (rel₂_simplify hfresh hwf _) (rel₂_simplify hfresh hwf _)
      fun g opq hg => ⟨g, opq, hg, rfl⟩
  unfold simplifyProcedure
  dsimp only
  split
  · exact hs
  · exact hs
  · exact ⟨hs.1, hs.2.1, fun _ _ h => nomatch h⟩

/-- **Simplification keeps `BracketPre` of every procedure**, when the factory a run builds
    from the program and the transform state (`programFactory`) is well-formed
    (`Lambda.FactoryWF`; `Lambda.FactoryG.EvalSoundWF`, which `simplifyPhase_over` assumes,
    gives it). The factory matters: inlining a function whose body reads a variable that is not
    a parameter would bring that variable into a contract. -/
theorem simplifyPhase_keeps_bracketPre {prog out : Program} {s s' : Transform.CoreTransformState}
    {b : Bool} (h : (Core.simplifyPhase.transform prog).run s = (.ok (b, out), s'))
    (hwf : ∀ F s1, (programFactory prog).run.run s = (.ok F, s1) → Lambda.FactoryWF F)
    (hP : EveryProc BracketPre prog) : EveryProc BracketPre out := by
  change (runSimplify prog).run s = _ at h
  unfold runSimplify baseCtx at h
  simp only [bind, ExceptT.bind, ExceptT.mk, ExceptT.run, StateT.bind, pure, ExceptT.pure]
    at h
  rcases hF : programFactory prog s with ⟨_ | F, s1⟩ <;> rw [hF] at h
  · cases h
  · simp only [ExceptT.bindCont, StateT.pure] at h
    obtain ⟨⟨-, rfl⟩, -⟩ := h
    intro q md hq
    obtain ⟨d, hd, hdq⟩ := List.mem_map.1 hq
    rcases d with _ | _ | _ | _ | ⟨p, md'⟩ | _ <;> try cases hdq
    exact simplifyProcedure_bracketPre (Ctx.ofFactory_fresh _ _) (hwf F s' hF) (hP p md hd)

end -- public section

end Transport
end Core
