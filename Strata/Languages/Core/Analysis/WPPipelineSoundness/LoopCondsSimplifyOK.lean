/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Analysis.WPPipelineSoundness.NamesAvoid

import Strata.Languages.Core.StatementCollectExprs

public import Strata.Languages.Core.Analysis.WPPipelineSoundness.InsertLoopSimplifyReady
import Strata.Languages.Core.Analysis.WPPipelineSoundness.BodyRewrite
import Strata.Languages.Core.Analysis.WPPipelineSoundness.BodyRewriteBase
import all Strata.Transform.Simplify.Precondition
import all Strata.Transform.Passive.Typed
import all Strata.Transform.Passive.WellTyped
import all Strata.Transform.Passive.CoreTyped
import all Strata.DL.Imperative.Stmt
import all Strata.DL.Imperative.Cmd
import all Strata.Languages.Core.Statement
import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalProps
import Strata.DL.Lambda.LExprWFProps

/-! # The loop conditions of the inputs of the phase inserting loop checks pass Simplify's check

A loop condition that is typed, whose free-variable annotations agree with the typing at the
loop and whose operators are consistent with a factory passes Simplify's typing check under that
typing (`Block.loopExprsOK_of_typed`). So the typing facts of loop conditions at every ground
instance (`LoopCondsTypedAtInstances`) give the content of `InsertLoopLoopExprsOK`
(`loopExprsOKAtInstances_of_condsTyped`, `insertLoopLoopExprsOK_of_condsTyped`).

Key definition: `LoopExprsOKAtInstances`.
Key theorems: `Block.loopExprsOK_of_typed`, `loopExprsOKAtInstances_of_condsTyped`,
`insertLoopLoopExprsOK_of_condsTyped`. -/

namespace Core.Specification.Analysis.WPPipeline

open Core Lambda Imperative BodyRewrite

public section

/-- A typed expression whose annotations agree with `Γ` and whose operators are consistent with
    `F` passes Simplify's check under `Γ`. -/
private theorem exprOK_of_typedAnn'' {F : Lambda.Factory CoreLParams} {Γ : VarTyping Expression}
    {e : Expression.Expr} {ty : Expression.Ty} (ht : Expression.Typed e ty)
    (ha : Γ.annotates (HasFvars.getTypedFvars (P := Expression) e)) (ho : OpsConsistent F e) :
    Simplify.ExprOK F Γ e ty := by
  obtain ⟨τ, hτ, hg, hfv, hT⟩ := ht
  have key : ∀ x a, (x, a) ∈ LExpr.freeVars e →
      ∃ τx, a = some τx ∧ Γ x = some (.forAll [] τx) := fun x a hx => by
    obtain ⟨τx, rfl, -⟩ := hfv x a hx
    exact ⟨τx, rfl, ha x _ (List.mem_filterMap.2 ⟨(x, some τx), hx, rfl⟩)⟩
  have hself : e.annotateFvars (fun x => (Γ x).bind LTy.toMonoType?) = e :=
    LExpr.annotateFvars_eq_self e fun x a hx => by
      obtain ⟨τx, rfl, h⟩ := key x a hx
      exact ⟨τx, rfl, by simp [h, LTy.toMonoType?]⟩
  refine ⟨⟨τ, hτ, hg, fun x hx => ?_, hself.symm ▸ hT⟩, ho, hself⟩
  obtain ⟨⟨_, a⟩, hm, rfl⟩ := List.mem_map.1 (getVars_eq_freeVars_idents e ▸ hx)
  obtain ⟨τx, -, h⟩ := key _ a hm
  simp [h]

mutual
/-- **The loop conditions of a typed statement pass Simplify's typing check** under the typing
    at each loop (`Stmt.loopExprsOKIn`), when its conditions are Boolean, its free-variable
    annotations agree with `Γ`, its expressions' operators are consistent with `F`, and its
    measures are integers. -/
private theorem Stmt.loopExprsOK_of_typed {F : Lambda.Factory CoreLParams} :
    ∀ (s : Statement) {Γ : VarTyping Expression}, Stmt.condsTyped Expression.Typed s →
      Stmt.fvarTypesWellAnnotated Γ s → (∀ e ∈ Core.Statement.collectExprs s, OpsConsistent F e) →
      (∀ m ∈ Stmt.measures s, Expression.Typed m HasInt.intTy) →
      InsertLoopPhase.Stmt.loopExprsOKIn F Γ s
  | .cmd _, _, _, _, _, _ => trivial
  | .block _ ss _, _, hc, ha, ho, hm => Block.loopExprsOK_of_typed ss hc ha ho hm
  | .ite _ ts es _, _, hc, ha, ho, hm =>
    ⟨Block.loopExprsOK_of_typed ts hc.1 ha.2.1 (fun e he => ho e (by simp [collect_exprs, he]))
        fun m h => hm m (List.mem_append_left _ h),
      Block.loopExprsOK_of_typed es hc.2 ha.2.2 (fun e he => ho e (by simp [collect_exprs, he]))
        fun m h => hm m (List.mem_append_right _ h)⟩
  | .loop g me inv body _, _, hc, ha, ho, hm => by
    refine ⟨fun e hg => ?_, fun e he => ?_, fun lp hlp => ?_,
      Block.loopExprsOK_of_typed body hc.2.2 ha.2.2.2
        (fun e he => ho e (by simp [collect_exprs, he]))
          fun m h => hm m (List.mem_append_right _ h)⟩
    · subst hg
      exact exprOK_of_typedAnn'' hc.1 ha.1 (ho e (by simp [collect_exprs, ExprOrNondet.toList]))
    · rcases me with _ | e' <;> rcases he with _ | ⟨_, ⟨⟩⟩
      exact exprOK_of_typedAnn'' (hm _ (List.mem_append_left _ (.head _))) ha.2.1
        (ho _ (by simp [collect_exprs]))
    · exact exprOK_of_typedAnn'' (hc.2.1 lp hlp)
        (fun x ty hx => ha.2.2.1 x ty (List.mem_flatMap.2 ⟨lp, hlp, hx⟩))
        (ho lp.2 (by simp [collect_exprs, List.mem_map_of_mem hlp]))
  | .exit .., _, _, _, _, _ => trivial

/-- **The loop conditions of a typed statement list pass Simplify's typing check** under the
    typing at each loop (`Block.loopExprsOKIn`), when its conditions are Boolean, its
    free-variable annotations agree with `Γ` and the declarations before each statement, its
    expressions' operators are consistent with `F`, and its measures are integers. -/
theorem Block.loopExprsOK_of_typed {F : Lambda.Factory CoreLParams} :
    ∀ (ss : List Statement) {Γ : VarTyping Expression}, Block.condsTyped Expression.Typed ss →
      Block.fvarTypesWellAnnotated Γ ss → (∀ e ∈ Core.Statements.collectExprs ss,
          OpsConsistent F e) →
      (∀ m ∈ Block.measures ss, Expression.Typed m HasInt.intTy) →
      InsertLoopPhase.Block.loopExprsOKIn F Γ ss
  | [], _, _, _, _, _ => trivial
  | s :: rest, _, hc, ha, ho, hm =>
    ⟨Stmt.loopExprsOK_of_typed s hc.1 ha.1
        (fun e he => ho e (Statements.collectExprs_cons s rest ▸ List.mem_append_left _ he))
        fun m h => hm m (List.mem_append_left _ h),
      Block.loopExprsOK_of_typed rest hc.2 ha.2
        (fun e he => ho e (Statements.collectExprs_cons s rest ▸ List.mem_append_right _ he))
        fun m h => hm m (List.mem_append_right _ h)⟩
end

/-- **The loop conditions of every ground instance pass Simplify's typing check**: in every state
    with the factory of `s`, over Simplify's factory of `p`, the loops of the structured body of
    every ground instance of every procedure of `p` (the procedure itself when it has no type
    parameters) have their conditions accepted under the typing at the loop
    (`Block.loopExprsOKIn`; the content of `InsertLoopLoopExprsOK` at one state and program). -/
@[expose] def LoopExprsOKAtInstances (s : Transform.CoreTransformState) (p : Program) : Prop :=
  ∀ t : Transform.CoreTransformState, t.factory = s.factory →
    ∀ F t₁, (Core.Simplify.programFactory p).run t = (.ok F, t₁) →
    ∀ q md, Decl.proc q md ∈ p.decls → ∀ tys qi, q.instantiateTypes tys = some qi →
      (∀ t ∈ tys, ∃ m, t.toMonoType? = some m ∧ m.IsGround) →
      ∀ ss opq, qi.body = .structured ss opq →
        InsertLoopPhase.Block.loopExprsOKIn F (fun x => qi.paramTys.lookup x) ss

/-- **The loop conditions of every ground instance pass Simplify's typing check when they are
    typed for it** (`LoopCondsTypedAtInstances` gives `LoopExprsOKAtInstances`). -/
theorem loopExprsOKAtInstances_of_condsTyped {s : Transform.CoreTransformState} {p : Program}
    (h : LoopCondsTypedAtInstances s p) : LoopExprsOKAtInstances s p := by
  intro t ht F t₁ hr q md hq tys qi hi hg ss opq hb
  obtain ⟨hc, ha, ho, hm⟩ := h t ht F t₁ hr q md hq tys qi hi hg ss opq hb
  exact Block.loopExprsOK_of_typed ss hc ha (allExprs_eq_blockExprs ss ▸ ho) hm

/-- **`InsertLoopLoopExprsOK` from the typing facts of loop conditions at every state and program
    of the invariant of `.totalized`** (`LoopCondsTypedAtInstances`). -/
theorem insertLoopLoopExprsOK_of_condsTyped
    (h : ∀ (moreFns : Lambda.Factory CoreLParams) s p, Inv moreFns .totalized s p →
      LoopCondsTypedAtInstances s p) : InsertLoopPhase.InsertLoopLoopExprsOK :=
  fun moreFns s p hI => loopExprsOKAtInstances_of_condsTyped (h moreFns s p hI)

end -- public section

end Core.Specification.Analysis.WPPipeline
