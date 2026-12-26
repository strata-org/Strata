/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import Strata.Languages.Core.Factory
import all Strata.Languages.Core.Factory
import all Strata.Languages.Core.AggregateTypesFactory
import all Strata.DL.Lambda.LExprWF
import Strata.Util.HMap

/-! # The operators the axioms of `Core.Factory` read

Every annotated operator of an axiom of `Core.Factory` is named in `coreAxiomOpNames`
(`core_axiom_ops`). A list of axioms is checked by the kernel, except for the copies the factory
makes with an operator renamed (`renameOpIn`), which go through a hash map: those read the
original's operators and the new name (`axNames_renameOpIn`). -/

public section

namespace Core.FactoryAxiomOps

open Lambda

/-- The operators the axioms of `Core.Factory` read. -/
@[expose] def coreAxiomOpNames : List String :=
  ["select", "mapConst", "update", "Set.contains", "Set.empty", "Set.insert", "Bool.Or",
   "Set.remove", "Bool.And", "Bool.Not", "Set.union", "Set.intersect", "Set.difference",
   "Sequence.length", "Int.Ge", "Sequence.empty", "Sequence.append", "Int.Add",
   "Sequence.select", "Int.Lt", "Int.Sub", "Sequence.select!", "Int.Le", "Sequence.build",
   "Sequence.update", "Sequence.update!", "Sequence.contains", "Sequence.take", "Sequence.take!",
   "Sequence.drop", "Sequence.drop!", "Set#diff", "Bool.Implies", "Map.split", "Map.sepConj",
   "Map.sepImp"]

/-- Every annotated operator of every formula of `axs` is named in `coreAxiomOpNames`, and no
    formula of `axs` holds a datatype value. -/
@[expose] def AxNames (axs : List Expression.Expr) : Prop :=
  ∀ ax ∈ axs, (∀ p ∈ ax.opAnnots, p.1.name ∈ coreAxiomOpNames) ∧
    ∀ c ∈ ax.getConsts, c.dataOps = []

/-- A list of axioms whose operators the decided check finds in `coreAxiomOpNames`, with no
    datatype value, satisfies `AxNames`. -/
private theorem AxNames.of_check {axs : List Expression.Expr}
    (h : (axs.all fun ax => (ax.opAnnots.all fun p => coreAxiomOpNames.contains p.1.name) &&
      ax.getConsts.all (·.dataOps.isEmpty)) = true) :
    AxNames axs := by
  intro ax hax
  have h1 := List.all_eq_true.1 h ax hax
  simp only [Bool.and_eq_true] at h1
  refine ⟨fun p hp => ?_, fun c hc => ?_⟩
  · have := List.all_eq_true.1 h1.1 p hp
    simpa using this
  · have := List.all_eq_true.1 h1.2 c hc
    simpa using this

/-- Two lists of axioms satisfying `AxNames` append to one that does. -/
private theorem AxNames.append {l1 l2 : List Expression.Expr} (h1 : AxNames l1) (h2 : AxNames l2) :
    AxNames (l1 ++ l2) := by
  intro ax hax
  rcases List.mem_append.1 hax with h | h
  · exact h1 ax h
  · exact h2 ax h

/-- The operators of an expression with one operator renamed are its own and the new name. -/
private theorem opAnnots_substOps_rename (m : ExprSourceLoc) («from» to : String) :
    ∀ (e : Expression.Expr), ∀ p ∈ (e.substOps (Strata.Util.HMap.ofList
      [((⟨«from», ()⟩ : Expression.Ident),
        fun ty => (.op m ⟨to, ()⟩ ty : Expression.Expr))])).opAnnots,
      (∃ ty, (p.1, ty) ∈ e.opAnnots) ∨ p.1.name = to := by
  intro e
  unfold LExpr.substOps
  split
  · intro p hp; exact .inl ⟨p.2, hp⟩
  · induction e with
    | const | bvar | read => intro p hp; simp [LExpr.substOps.substOpsAux] at hp
    | op m' name ty =>
      intro p hp
      simp only [LExpr.substOps.substOpsAux] at hp
      split at hp
      · rename_i mk hf
        have hv := Strata.Util.HMap.mem_values_ofList _ _ (Strata.Util.HMap.find?_mem_values _ hf)
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at hv
        subst hv
        simp only [LExpr.opAnnots, Option.toList] at hp
        cases ty <;> simp_all
      · exact .inl ⟨p.2, hp⟩
    | abs _ _ _ _ ih =>
      intro p hp
      simp only [LExpr.substOps.substOpsAux, LExpr.opAnnots] at hp ⊢
      exact ih p hp
    | quant _ _ _ _ _ _ iht ihe =>
      intro p hp
      simp only [LExpr.substOps.substOpsAux, LExpr.opAnnots, List.mem_append] at hp ⊢
      rcases hp with hp | hp
      · rcases iht p hp with ⟨ty, h⟩ | h
        · exact .inl ⟨ty, .inl h⟩
        · exact .inr h
      · rcases ihe p hp with ⟨ty, h⟩ | h
        · exact .inl ⟨ty, .inr h⟩
        · exact .inr h
    | app _ _ _ ihf iha | eq _ _ _ ihf iha =>
      intro p hp
      simp only [LExpr.substOps.substOpsAux, LExpr.opAnnots, List.mem_append] at hp ⊢
      rcases hp with hp | hp
      · rcases ihf p hp with ⟨ty, h⟩ | h
        · exact .inl ⟨ty, .inl h⟩
        · exact .inr h
      · rcases iha p hp with ⟨ty, h⟩ | h
        · exact .inl ⟨ty, .inr h⟩
        · exact .inr h
    | ite _ _ _ _ ihc iht ihe =>
      intro p hp
      simp only [LExpr.substOps.substOpsAux, LExpr.opAnnots, List.mem_append] at hp ⊢
      rcases hp with (hp | hp) | hp
      · rcases ihc p hp with ⟨ty, h⟩ | h
        · exact .inl ⟨ty, .inl (.inl h)⟩
        · exact .inr h
      · rcases iht p hp with ⟨ty, h⟩ | h
        · exact .inl ⟨ty, .inl (.inr h)⟩
        · exact .inr h
      · rcases ihe p hp with ⟨ty, h⟩ | h
        · exact .inl ⟨ty, .inr h⟩
        · exact .inr h

/-- Renaming an operator keeps an expression's constants. -/
private theorem getConsts_substOps_rename (m : ExprSourceLoc) («from» to : String) :
    ∀ (e : Expression.Expr), (e.substOps (Strata.Util.HMap.ofList
      [((⟨«from», ()⟩ : Expression.Ident),
        fun ty => (.op m ⟨to, ()⟩ ty : Expression.Expr))])).getConsts = e.getConsts := by
  intro e
  unfold LExpr.substOps
  split
  · rfl
  · induction e with
    | const | bvar | read => simp [LExpr.substOps.substOpsAux]
    | op m' name ty =>
      simp only [LExpr.substOps.substOpsAux]
      split
      · rename_i mk hf
        have hv := Strata.Util.HMap.mem_values_ofList _ _ (Strata.Util.HMap.find?_mem_values _ hf)
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at hv
        subst hv
        simp
      · rfl
    | abs _ _ _ _ ih => simp only [LExpr.substOps.substOpsAux, LExpr.getConsts, ih]
    | quant _ _ _ _ _ _ iht ihe =>
      simp only [LExpr.substOps.substOpsAux, LExpr.getConsts, iht, ihe]
    | app _ _ _ ihf iha => simp only [LExpr.substOps.substOpsAux, LExpr.getConsts, ihf, iha]
    | ite _ _ _ _ ihc iht ihe =>
      simp only [LExpr.substOps.substOpsAux, LExpr.getConsts, ihc, iht, ihe]
    | eq _ _ _ iha ihb => simp only [LExpr.substOps.substOpsAux, LExpr.getConsts, iha, ihb]

/-- `AxNames` of a list with an operator renamed into a name of `coreAxiomOpNames`. -/
private theorem AxNames.renameOpIn {«from» to : String} (hto : to ∈ coreAxiomOpNames)
    {axs : List Expression.Expr} (h : AxNames axs) : AxNames (renameOpIn «from» to axs) := by
  intro ax hax
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hax
  refine ⟨fun p hp => ?_, fun c hc => ?_⟩
  · rcases opAnnots_substOps_rename _ «from» to e p hp with ⟨ty, h'⟩ | h'
    · exact (h e he).1 (p.1, ty) h'
    · rw [h']; exact hto
  · rw [getConsts_substOps_rename] at hc
    exact (h e he).2 c hc

/-- `AxNames` of a list with its `Sequence.select!` copies. -/
private theorem AxNames.withSelectBang {axs : List Expression.Expr} (h : AxNames axs) :
    AxNames (withSelectBang axs) :=
  h.append (AxNames.renameOpIn (by decide) h)

/-- A list of axioms satisfying `AxNames` still does without its last axiom. -/
private theorem AxNames.dropLast {axs : List Expression.Expr} (h : AxNames axs) :
    AxNames axs.dropLast :=
  fun ax hax => h ax ((List.dropLast_sublist _).subset hax)

/-- The kernel's check of a list of axioms. -/
local macro "ax_check" : tactic => `(tactic| (apply AxNames.of_check; decide +kernel))

/-- The axioms of `Sequence.append` read only the names of `coreAxiomOpNames`. -/
private theorem ax_seqAppend : AxNames seqAppendFunc.func.axioms := by
  rw [show seqAppendFunc.func.axioms = [seqAppendFunc.func.axioms[0]!] ++
      withSelectBang [seqAppendFunc.func.axioms[1]!, seqAppendFunc.func.axioms[2]!] from rfl]
  exact AxNames.append (by ax_check) (AxNames.withSelectBang (by ax_check))

/-- The axioms of `Sequence.build` read only the names of `coreAxiomOpNames`. -/
private theorem ax_seqBuild : AxNames seqBuildFunc.func.axioms := by
  rw [show seqBuildFunc.func.axioms = [seqBuildFunc.func.axioms[0]!] ++
      withSelectBang [seqBuildFunc.func.axioms[1]!, seqBuildFunc.func.axioms[2]!] from rfl]
  exact AxNames.append (by ax_check) (AxNames.withSelectBang (by ax_check))

/-- The axioms of `Sequence.update` read only the names of `coreAxiomOpNames`. -/
private theorem ax_seqUpdate : AxNames seqUpdateFunc.func.axioms := by
  rw [show seqUpdateFunc.func.axioms = [seqUpdateFunc.func.axioms[0]!] ++
      withSelectBang [seqUpdateFunc.func.axioms[1]!, seqUpdateFunc.func.axioms[2]!] ++
      [seqUpdateFunc.func.axioms[5]!] from rfl]
  exact (AxNames.append (by ax_check) (AxNames.withSelectBang (by ax_check))).append
    (by ax_check)

/-- The axioms of `Sequence.take` read only the names of `coreAxiomOpNames`. -/
private theorem ax_seqTake : AxNames seqTakeFunc.func.axioms := by
  rw [show seqTakeFunc.func.axioms = [seqTakeFunc.func.axioms[0]!] ++
      withSelectBang [seqTakeFunc.func.axioms[1]!] ++ [seqTakeFunc.func.axioms[3]!] from rfl]
  exact (AxNames.append (by ax_check) (AxNames.withSelectBang (by ax_check))).append
    (by ax_check)

/-- The axioms of `Sequence.drop` read only the names of `coreAxiomOpNames`. -/
private theorem ax_seqDrop : AxNames seqDropFunc.func.axioms := by
  rw [show seqDropFunc.func.axioms = [seqDropFunc.func.axioms[0]!] ++
      withSelectBang [seqDropFunc.func.axioms[1]!] ++ [seqDropFunc.func.axioms[3]!] from rfl]
  exact (AxNames.append (by ax_check) (AxNames.withSelectBang (by ax_check))).append
    (by ax_check)

/-- The axioms of `Sequence.contains` read only the names of `coreAxiomOpNames`. -/
private theorem ax_seqContains : AxNames seqContainsFunc.func.axioms := by
  rw [show seqContainsFunc.func.axioms = withSelectBang [seqContainsFunc.func.axioms[0]!] from rfl]
  exact AxNames.withSelectBang (by ax_check)

/-- **Every axiom of `Core.Factory` reads only the names of `coreAxiomOpNames`.** -/
theorem core_axiom_ops : ∀ wf ∈ Core.WFFactoryArray.toList, AxNames wf.func.axioms := by
  unfold Core.WFFactoryArray
  simp only [Array.toList_appendList, List.forall_mem_append]
  repeat' apply And.intro
  all_goals
    repeat (refine List.forall_mem_cons.mpr ⟨?_, ?_⟩; rotate_left)
    exact List.forall_mem_nil _
  all_goals
    first
    | exact ax_seqAppend
    | exact ax_seqBuild
    | exact ax_seqUpdate
    | exact ax_seqTake
    | exact ax_seqDrop
    | exact ax_seqContains
    | (simp only [seqUpdateUnsafeFunc, polyLitOp]
       exact AxNames.renameOpIn (by decide) ax_seqUpdate.dropLast)
    | (simp only [seqTakeUnsafeFunc, polyLitOp]
       exact AxNames.renameOpIn (by decide) ax_seqTake.dropLast)
    | (simp only [seqDropUnsafeFunc, polyLitOp]
       exact AxNames.renameOpIn (by decide) ax_seqDrop.dropLast)
    | ax_check

end Core.FactoryAxiomOps

end
