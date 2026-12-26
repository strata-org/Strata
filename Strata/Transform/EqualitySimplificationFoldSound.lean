/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.EqualitySimplificationCorrect
public import Strata.Transform.EqualitySimplificationConnectives
public import Strata.Transform.EqualitySimplificationWitness
import Strata.Transform.EqualitySimplificationBvAndCore
import Strata.Languages.Core.FactoryEvalSoundWF
import all Strata.Transform.EqualitySimplification
import all Strata.Transform.EqualitySimplificationRulesCorrect
import all Strata.DL.Lambda.DenoteEval.LExprDenoteEval
import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalProps
import Strata.DL.Lambda.LExprAnnotateBinder
import Strata.DL.Lambda.FactoryWFProps
import all Strata.Transform.Simplify.FoldFactory

/-! # Folding a goal keeps its value

`foldTerm` folds a goal with the reducer and then rewrites it bottom up with equality
simplification's node rules, opening every binder onto a fresh variable. Each step relates its
input to its output under every annotation of the free variables (`AnnRel`): the fold
(`fold_stepRelUntyped`), the connective, bitvector `and`, unused-quantifier and witness rules
(`connectiveValue_annRel`, `bvAndRule_annRel`, `unusedQuantRule_annRel`, `witnessRule_annRel`). The
denotational evaluation in a store annotates by the stored values' sorts, so a related output has
the input's value in every store
(`AnnRel.denoteEval`). This proves `FoldSound` from the folding factory's conditions and the
soundness of the regular-expression rule, a condition on the model (`foldSound_of`).

Key theorems: `foldTerm_stepRelUntyped`, `AnnRel.denoteEval`, `foldSound_of`,
`foldSound_runCtx`, `foldSound_coreFactory`.
-/

namespace Core.EqualitySimplification

public section

open Lambda

/-- **`foldTerm` relates a goal to its result and keeps `P`**, when the fold and every node
    rule it uses do and `P` is read node by node. -/
theorem foldTerm_stepRelUntyped {R : Expression.Expr → Expression.Expr → Prop}
    (hR : RewriteRelUntyped R)
    {P : Expression.Expr → Prop} (hP : UpInv P) {F : Lambda.Factory CoreLParams} {fs : Facts}
    {fuel : Nat} (hfold : StepRelUntyped R P (Simplify.fold F fuel))
    (hrules : ∀ r ∈ factFreeRules F ++ [witnessRule F fs fuel], RuleRelUntyped R P r) :
    StepRelUntyped R P (foldTerm F fs fuel) := by
  intro e hp
  unfold foldTerm
  split
  · exact hfold e hp
  · refine evalAndRewrite_relUntyped hR hP (fun r hr => hrules r ?_) hfold foldRounds e hp
    split at hr
    · exact List.mem_append_left _ hr
    · exact hr

/-- **A related expression has the value of the original in every store**: the denotational
    evaluation annotates by the stored values' sorts, an annotation that covers every free
    variable of an expression with a value. -/
theorem AnnRel.denoteEval {M : Expression.Factory} {e e' : Expression.Expr}
    (h : AnnRel M.model.tcInterp M.model.opInterp e e') {σ : Imperative.SemanticStore Expression}
    {v : SemValue} (hv : e.denoteEval M σ = some v) : e'.denoteEval M σ = some v := by
  obtain ⟨hdef, τ, hτ, hg, rfl⟩ := (LExpr.denoteEval_eq_some_iff (T := CoreLParams)).mp hv
  have hcov : ∀ y ∈ LExpr.LExpr.getVars e, (ValStore.ann (T := CoreLParams) σ y).isSome :=
    fun y hy => by
      obtain ⟨w, hw, -⟩ := hdef y hy
      simp [ValStore.ann, hw]
  obtain ⟨hτ', hden⟩ := h.2 _ hcov τ hτ
  have hdef' : ValStore.Defines σ M.model.tcInterp e' := fun y hy => hdef y (h.1 y hy)
  rw [LExpr.denoteEval_of_hasTypeA hdef' hτ' hg]
  congr 1
  unfold LExpr.denoteEvalResult
  congr 1
  letI := M.model.allInhabited
  exact hden _ _ .nil

/-- **Folding a goal is sound**, with a folding factory `F` that meets the conditions of
    evaluator soundness, whose evaluators do not read free-variable annotations, that holds its
    connectives under their names and whose bitvector `and`s are Core's, and that the runtime
    factory's model interprets consistently, when the regular-expression rule relates under
    every covering annotation (`hre`).

    `hre` is a condition on the model: the rule decides `str.in_re` on literals by matching, so
    the model must interpret the `regex` sort and `Str.InRegEx` by matching. Mainline's
    `factoryInterp` does not (it interprets `regex` as `Unit`), so the theorem is vacuous for
    it. `Core.Model` leaves the regex carrier open, but no model on mainline discharges `hre`
    yet; one that interprets regexes as their languages discharges it with the matcher's
    correctness (`matches?_sound`). -/
theorem foldSound_of {F : Lambda.Factory CoreLParams} {Fs : Expression.Factory} {fuel : Nat}
    (hlaws : Lambda.FactoryG.EvalSoundWF F) (hEA : Lambda.FactoryG.EvalAnnotates F)
    (hIC : Lambda.FactoryG.InterpConsistent Fs.model.tcInterp Fs.model.opInterp F)
    (hCC : Lambda.ConstrInterpConsistent Fs.model.tcInterp Fs.model.opInterp F)
    (hcf : ConnFactory F) (hbv : BvAndOps F)
    (hre : RuleRelUntyped (AnnRel Fs.model.tcInterp Fs.model.opInterp)
        (OpsConsistentR F) inRegexRule) :
    FoldSound F Fs fuel := by
  letI := Fs.model.allInhabited
  have hfold := fold_stepRelUntyped hlaws hEA hIC hCC fuel
  have hff : ∀ r ∈ factFreeRules F,
      RuleRelUntyped (AnnRel Fs.model.tcInterp Fs.model.opInterp) (OpsConsistentR F) r := by
    intro r hr
    simp only [factFreeRules, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact connectiveValue_annRel hIC hcf
    · exact bvAndRule_annRel hIC hbv
    · exact hre
    · exact unusedQuantRule_annRel F
  intro fs e hfs he
  have hst := foldTerm_stepRelUntyped (annRel_relUntyped _ _) (opsConsistentR_upInv F) (fs := fs)
    hfold (fun r hr => by
      rcases List.mem_append.mp hr with hr | hr
      · exact hff r hr
      · simp only [List.mem_singleton] at hr; subst hr
        exact witnessRule_annRel hfold hff hfs) e he
  exact ⟨hst.2, fun σ v _ hv => AnnRel.denoteEval hst.1 hv⟩

/-- **Folding a goal is sound with the folding factory of a run** over the factory `F0`, for
    every runtime factory over `F0`, when `F0` meets the conditions of evaluator soundness, has
    evaluators that do not read free-variable annotations, holds Core's connectives under their
    names and has Core's bitvector `and`s, when the regular-expression rule of the folding
    factory relates under every covering annotation, which no model on mainline discharges yet
    (see `foldSound_of`). The folding factory is `F0` with its `inline`
    attributes weakened, which keeps these conditions and the models of `F0`. -/
theorem foldSound_runCtx (program : Program) {F0 : Lambda.Factory CoreLParams}
    {Fs : Expression.Factory} (hFs : Fs.factory = F0) (hlaws : Lambda.FactoryG.EvalSoundWF F0)
    (hEA : Lambda.FactoryG.EvalAnnotates F0) (hcn : ConnNames F0) (hbv : BvAndOps F0)
    (hre : RuleRelUntyped (AnnRel Fs.model.tcInterp Fs.model.opInterp)
      (OpsConsistentR (FoldAxioms.runCtx program F0).foldFactory) inRegexRule) :
    FoldSound (FoldAxioms.runCtx program F0).foldFactory Fs
      (FoldAxioms.runCtx program F0).evalFuel := by
  subst hFs
  exact foldSound_of (Simplify.evalSoundWF_withoutInline hlaws)
    (Simplify.evalAnnotates_withoutInline hEA)
    (Simplify.Interp.withoutInline _ Fs.model).interpConsistent
    (Simplify.Interp.withoutInline _ Fs.model).constrConsistent
    (connFactory_of_names (connNames_withoutInline _ hcn)) (bvAndOps_withoutInline _ hbv) hre

/-- **Folding a goal is sound with `Core.Factory`**, for every runtime factory over it, when the
    regular-expression rule of the folding factory relates under every covering annotation:
    `Core.Factory` meets the folding factory's other conditions. The theorem is vacuous for
    mainline's `factoryInterp`, which interprets `regex` as `Unit`, and no model on mainline
    discharges `hre` yet (see `foldSound_of`). -/
theorem foldSound_coreFactory (program : Program) {Fs : Expression.Factory}
    (hFs : Fs.factory = Core.Factory)
    (hre : RuleRelUntyped (AnnRel Fs.model.tcInterp Fs.model.opInterp)
      (OpsConsistentR (FoldAxioms.runCtx program Core.Factory).foldFactory) inRegexRule) :
    FoldSound (FoldAxioms.runCtx program Core.Factory).foldFactory Fs
      (FoldAxioms.runCtx program Core.Factory).evalFuel :=
  foldSound_runCtx program hFs Core.factory_evalSoundWF Core.factory_evalAnnotates
    connNames_coreFactory bvAndOps_coreFactory hre

end -- public section

end Core.EqualitySimplification
