/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PathExplorer
public import Strata.Languages.Core.SymExecTree
public import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalProps
public import Strata.DL.Lambda.LExprProps
public import Strata.Languages.Core.SymExecProps
public import Strata.Languages.Core.PathExplorerFresh
public import Strata.DL.Lambda.LExprEvalSound
public import Strata.DL.Lambda.LExprEvalFuelProps
public import Strata.DL.Imperative.StmtSemantics
public import Strata.DL.Imperative.CmdSemanticsProps
public import Strata.DL.Imperative.InterpreterCallSound
public import Strata.DL.Imperative.InterpreterTowerProps
public import Strata.DL.Imperative.CFGSemantics
public import Strata.DL.Imperative.BigStep.Sem
import all Strata.DL.Imperative.Interpreter
import all Strata.DL.Imperative.InterpreterCFG
import all Strata.Languages.Core.SymExec
import all Strata.Languages.Core.PathExplorer
import all Strata.DL.Lambda.LExpr
import all Strata.DL.Lambda.DenoteEval.LExprDenoteEval
import all Strata.DL.Lambda.Denote.Assumptions
import all Strata.Languages.Core.PathExplorerFresh
import all Strata.Languages.Core.SymExecProps
import all Strata.Languages.Core.PathExplorerProps
import all Strata.Languages.Core.PathExplorerComplete
import Strata.Languages.Core.IdentifiersProps
import Strata.DL.Lambda.LExprWFProps
import Strata.Util.ListUtilsProps
import Strata.DL.Imperative.InterpreterConfigProps
public import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalCongr
import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalMeta

/-! # The path explorer against Core's reference semantics: commands and stores

The generic theorem (`RefSim.failure_matched`, `PathExplorer/RefSim`): for any body shape, any
reference semantics and any client, a sound step simulation (`RefSim.Sound`) makes every failing
check of a tracked reference run match an obligation of a complete run of the path explorer
(`--vcgen symexec`) that never merges. Its instances are `structuredRefSim`
(`PathExplorer/RefSimStructured`) and `cfgRefSim` (`PathExplorer/RefSimCFG`).

This file has the shape-independent part of such a simulation against Core's reference
semantics: what a path's model keeps, and how one command of either kind of body (structured or
CFG) steps from a tracked store.

Public, so that an instance for another body shape can use them: the shape-independent
building blocks `forkBranch_tracks`, `resolveGuard_tracks`, `baseCmd_tracks`, `cmd_tracks` and
`boolLit_mkSym` (a fresh Boolean symbol is no Boolean literal),
and the definitions their statements mention (`mixStore`, `absStoreV`,
`IEnv.absV`, `StoreDenotesV`, `StoreTypedV`, `StoreAnnGround`, `StoreOK`, `ExprOK`, `CmdOK`,
`CommandOK`, `TypesOK`, `VBelow`, `DefsWF`, `SortedIn`, `PathWF`,
`ObMatches`, `EvsMatch`, `OblSorted`, `SortedTerm`, `OblDataBelow`, `OblVars`, `extendV`,
`ExplorerFactoryOK`, `Factory.KeepsAnnGround`). The start of a run is in
`PathExplorer/RefSimStart`. `StoreTypedV` is public but
not exposed, since its body reads the non-public `Lambda.Env.StepWF`; for the same reason
`symEval_tracks`, which `resolveGuard_tracks` and `baseCmd_tracks` go through, is private. The
other lemmas are private; `import all` of this module reaches them.

* The model of a path is a modeled factory and a store of semantic values for its symbols,
  under which a condition holds when it denotes `true` (`DenTrue`, with `denTrue_negate`,
  `denTrue_locInsensitive` and `denTrue_not_false`, in `PathExplorerProps`).
* `denoteEval_eq_denote`: on a term whose free-variable annotations are the sorts of the values
  a store gives them, `denoteEval` at that store is the term's denotation at its own annotations
  (`denote`), under the store's valuation.
* `symEval_tracks`: let a symbolic store track a store of the reference run under a model `V` of
  the symbols (each stored term evaluates under `V` to the run's value). Then `symEval`'s result
  for a well-typed expression without symbols evaluates under `V` exactly as the reference
  evaluator (`denoteEval`) evaluates the expression in the run's store.
* `mixStore`: the store of semantic values of a tracked configuration, the model's values for
  symbols and the run's for program variables.
* `absStoreV`, `IEnv.absV`: the store and environment of the reference semantics an explorer
  store and environment stand for under a model `V` of the symbols, with each stored term
  replaced by its value under `V`.
* `VBelow`, `StoreDenotesV`, `StoreTypedV`: what a model of a path keeps along the path: it binds
  only symbols below the path's counter, to values of the modeled factory; every stored term has
  a value under it; each environment's store is well formed for evaluation with a type map that
  gives every variable and symbol the sort of its value.
* `absStoreV_agree`, `storeDenotesV_agree`: changing the model only at symbols at or above a
  counter changes nothing about data below it.
* `ExprOK`, `StoreOK`: the facts about an expression still to run, and about a tracked store,
  that evaluation agreement needs; `resolveGuard_tracks`: a deterministic guard that the
  reference evaluates to a Boolean is resolved by some outcome to the same Boolean, or the path
  stops.
* `DefsWF`, `SortedIn`, `PathWF`: each definition's symbol is an annotated free variable the
  model binds at that sort, and the path condition and definitions are annotated at the model's
  sorts.
* `check_tracks`, `assume_tracks`, `assert_tracks`, `assign_tracks`, `havoc_tracks`,
  `nameAssign_tracks`, `initDet_tracks`, `setDet_tracks`, `initNondet_tracks`, `setNondet_tracks`:
  each kind of base command steps from a tracked store to a tracked store standing for the
  reference's new store,
  with the model unchanged or extended at the fresh symbol by the reference's chosen value; or
  the path stops.
* `TypesOK`, `CmdOK`, `CommandOK`, `ObMatches`, `EvsMatch`, `baseCmd_tracks`, `cmd_tracks`: one
  reference step of a Core command (`EvalCommandE`) is matched by an outcome of the explorer's
  command step that keeps the store tracked, with the step's new obligations matching the
  step's events; or the path stops (a call always does); or the command is an `assume` or an
  `assert` whose condition is not true (the escape case).
* `absStoreV_project`, `storeOK_project`: leaving a block projects a tracked store through its
  parent; the semantic store is projected alike and the store stays tracked.
* `OblDataBelow`, `OblVars`, `EvsMatch.append`, `EvsMatch.congr`, `EvsMatch.agree`,
  `evsMatch_last`, `VBelow.mono`: facts for running a step lemma along a path.
* `forkBranch_tracks`: at a branch whose recorded guard has a Boolean value under the path's
  model, some outcome takes that branch and keeps the path condition true under the model.
-/

namespace Core.SymExec

open Imperative Lambda

public section

/-! ## `denoteEval` and `denote` -/

/-- Let `W` bind every free variable of `e` to a value of `M`, at the sort `e` annotates it with,
    and let `e` have the ground type `τ`. Then `denoteEval` of `e` at `W` is the denotation of
    `e` itself at `τ`, under the valuation that reads `W`. -/
private theorem denoteEval_eq_denote {M : ModeledFactory CoreLParams} {W : ValStore CoreLParams}
    {e : Expression.Expr} {τ : LMonoTy} (hd : W.Defines M.model.tcInterp e)
    (hann : ∀ x ty, (x, ty) ∈ e.freeVars → ∃ t, ty = some t ∧ W.ann x = some t)
    (h : LExpr.HasTypeA [] e τ) (hg : τ.IsGround) :
    letI := M.model.allInhabited
    e.denoteEval M W = some ⟨M.model.tcInterp, τ.substTyVars M.tyVarVal,
      LExpr.denote M.model.tcInterp M.model.opInterp (W.fvarVal M.model.tcInterp)
        M.tyVarVal .nil e τ h⟩ := by
  letI := M.model.allInhabited
  have he : e.annotateFvars W.ann = e := LExpr.annotateFvars_eq_self e hann
  have h' : (e.annotateFvars W.ann).HasTypeA [] τ := by rw [he]; exact h
  rw [LExpr.denoteEval_of_hasTypeA hd h' hg]
  unfold LExpr.denoteEvalResult
  congr 2
  have key : ∀ (e' : Expression.Expr) (h₁ : e'.HasTypeA [] τ), e' = e →
      LExpr.denote M.model.tcInterp M.model.opInterp (W.fvarVal M.model.tcInterp)
          M.tyVarVal .nil e' τ h₁ =
        LExpr.denote M.model.tcInterp M.model.opInterp (W.fvarVal M.model.tcInterp)
          M.tyVarVal .nil e τ h := by
    rintro _ _ rfl; rfl
  exact key _ _ he

/-! ## Ground annotations

Rewriting a recorded guard or assumption over the path's named values (`Memo.rewrite`) keeps its
value when its operator, abstraction and quantifier annotations are ground (`LExpr.AnnGround`,
the premise of `denoteEval`'s congruence lemmas). The stored terms keep that property along a
path when the factory does (`Factory.KeepsAnnGround`). -/

/-- What the path explorer needs of a factory for evaluation to keep ground annotations
    (`LExpr.AnnGround`): at a call whose annotations are ground and whose operators are annotated
    at instances of their functions' types (`OpsConsistent`), so that the callee carries a ground
    instance of its function's type, inlining the function's body (`Step.expand_fn`) and the
    function's concrete evaluator (`Step.eval_fn`) give terms with ground annotations. A body
    whose annotations mention only the function's type parameters, each of which occurs in the
    function's type, inlines to ground annotations. -/
@[expose] def Factory.KeepsAnnGround (F : Lambda.Factory CoreLParams) : Prop :=
  (∀ (e callee fnbody : Expression.Expr) args fn tySubst,
    F.callOfLFunc e = some (callee, args, fn) → fn.body = some fnbody →
    LFuncG.computeTypeSubst fn callee args = some tySubst → e.AnnGround → OpsConsistent F e →
    (LExpr.substFvarsLifting (fnbody.applyTypeSubst tySubst)
      (fn.inputs.keys.zip args)).AnnGround) ∧
  (∀ (e callee e' : Expression.Expr) args fn denotefn m,
    F.callOfLFunc e = some (callee, args, fn) → fn.concreteEval = some denotefn →
    some e' = denotefn m callee.opTy? args → e.AnnGround → OpsConsistent F e → e'.AnnGround)

/-- What the path explorer's link to the reference semantics needs of a factory: the conditions
    of evaluator soundness (`Factory.EvalSoundWF`), and evaluation keeps ground annotations
    (`Factory.KeepsAnnGround`). -/
structure ExplorerFactoryOK (F : Lambda.Factory CoreLParams) : Prop where
  sound : Lambda.FactoryG.EvalSoundWF F
  ground : Factory.KeepsAnnGround F

/-- A factory meeting `ExplorerFactoryOK` is well formed. -/
private theorem ExplorerFactoryOK.wf {F : Lambda.Factory CoreLParams} (h : ExplorerFactoryOK F) :
    FactoryWF F :=
  (show Lambda.FactoryG.EvalSoundWFS F from h.sound).wf.choose_spec.factoryWF

/-- Every term the store `σ` holds has ground annotations. -/
@[expose] def StoreAnnGround (σ : RStore Expression) : Prop :=
  ∀ x u, σ x = some u → u.AnnGround

/-- Binding a name to a term with ground annotations keeps a store's terms ground. -/
private theorem storeAnnGround_update {σ : RStore Expression} {x : CoreIdent} {t : Expression.Expr}
    (hσ : StoreAnnGround σ) (ht : t.AnnGround) : StoreAnnGround (RStore.update σ x t) :=
  fun y u hy => by
    by_cases hyx : y = x
    · subst hyx; simp only [RStore.update, ↓reduceIte, Option.some.injEq] at hy; subst hy; exact ht
    · simp only [RStore.update, hyx, ↓reduceIte] at hy; exact hσ y u hy

/-- One evaluation step from a term with ground, consistent operator annotations keeps ground
    annotations, in a store whose terms have them, under a factory that keeps them. -/
private theorem step_annGround {F : Lambda.Factory CoreLParams} {σ : RStore Expression}
    (hK : Factory.KeepsAnnGround F) (hσ : StoreAnnGround σ) :
    ∀ {e e' : Expression.Expr}, Lambda.Step F σ e e' → e.AnnGround → OpsConsistent F e →
      e'.AnnGround := by
  intro e e' h
  induction h with
  | expand_fvar x u hx => intro _ _; exact LExpr.AnnGround.replaceMetadata1 (hσ x u hx)
  | beta e1 e2 eres heq => intro h _; subst heq; exact LExpr.AnnGround.betaReduceK h.2 h.1.2
  | reduce_2 _ _ _ _ ih => intro h ho; exact ⟨h.1, ih h.2 ho.2⟩
  | reduce_1 _ _ _ _ ih => intro h ho; exact ⟨ih h.1 ho.1, h.2⟩
  | ite_reduce_then => intro h _; exact h.2.1
  | ite_reduce_else => intro h _; exact h.2.2
  | ite_reduce_cond _ _ _ _ _ ih => intro h ho; exact ⟨ih h.1 ho.1, h.2⟩
  | ite_reduce_then_branch _ _ _ _ _ ih => intro h ho; exact ⟨h.1, ih h.2.1 ho.2.1, h.2.2⟩
  | ite_reduce_else_branch _ _ _ _ _ ih => intro h ho; exact ⟨h.1, h.2.1, ih h.2.2 ho.2.2⟩
  | eq_reduce_true => intro _ _; trivial
  | eq_reduce_false => intro _ _; trivial
  | eq_reduce_lhs _ _ _ _ ih => intro h ho; exact ⟨ih h.1 ho.1, h.2⟩
  | eq_reduce_rhs _ _ _ _ ih => intro h ho; exact ⟨h.1, ih h.2 ho.2⟩
  | expand_fn _ _ _ _ _ _ _ h1 h2 h3 h4 =>
    intro h ho; subst h4; exact hK.1 _ _ _ _ _ _ h1 h2 h3 h ho
  | eval_fn _ _ _ _ _ _ h1 h2 h3 => intro h ho; exact hK.2 _ _ _ _ _ _ _ h1 h2 h3 h ho
  | abs_subst_fvars =>
    intro h _; exact ⟨h.1, LExpr.AnnGround.substFvarsFromEnv (T := CoreLParams) hσ h.2⟩
  | quant_subst_fvars_body =>
    intro h _; exact ⟨h.1, h.2.1, LExpr.AnnGround.substFvarsFromEnv (T := CoreLParams) hσ h.2.2⟩
  | quant_subst_fvars_trigger =>
    intro h _; exact ⟨h.1, LExpr.AnnGround.substFvarsFromEnv (T := CoreLParams) hσ h.2.1, h.2.2⟩

/-- The explorer's evaluation (`symEval`) of a term with ground, consistent operator
    annotations, in a store whose terms have them, under a factory meeting `ExplorerFactoryOK`,
    gives a term with ground annotations. -/
private theorem symEval_annGround {cfg : ExploreCfg} {F : Lambda.Factory CoreLParams}
    {σ : RStore Expression} {e t : Expression.Expr} (hF : ExplorerFactoryOK F)
    (hσ : StoreAnnGround σ) (hσops : ∀ x u, σ x = some u → OpsConsistent F u)
    (he : e.AnnGround) (hops : OpsConsistent F e)
    (hsym : symEval cfg F σ e = some t) : t.AnnGround := by
  have hFS : Lambda.FactoryG.EvalSoundWFS F := hF.sound
  have ht : t = (LExpr.eval cfg.simpFuel F σ e).fst := by
    unfold symEval at hsym
    split at hsym
    · exact (Option.some.inj hsym).symm
    · cases hsym
  obtain ⟨e', hsteps, herase⟩ := eval_StepStar F σ e _ cfg.simpFuel hF.wf ht
  refine LExpr.AnnGround.of_eraseMetadata herase ?_
  clear herase ht hsym
  induction hsteps with
  | refl => exact he
  | step _ _ _ hs _ ih =>
    exact ih (step_annGround hF.ground hσ hs he hops)
      (Step.OpsConsistent_preservedOn hs hops hσops (hFS.step []).bodyOps (hFS.step []).evalOps)

/-! ## Evaluation under tracking -/

/-- The store of semantic values of a configuration the explorer tracks: the model `V`'s values
    for symbols (names with the prefix `pre`), the reference run's values `σc` for the program's
    own variables. -/
@[expose] def mixStore (pre : String) (V σc : ValStore CoreLParams) : ValStore CoreLParams :=
  fun x => if isSymName pre x then V x else σc x

/-- A term annotated by the type map `Γ` (`fvars_annotated_by`) annotates every free-variable
    occurrence, with `Γ`'s type where `Γ` has one. -/
private theorem freeVars_of_annotated {Γ : Map CoreIdent LMonoTy} :
    ∀ {e : Expression.Expr}, fvars_annotated_by Γ e → ∀ x ty, (x, ty) ∈ e.freeVars →
      ∃ s, ty = some s ∧ ∀ s', Map.find? Γ x = some s' → s = s' := by
  intro e
  induction e with
  | read m y ty =>
    intro h x ty' hx
    simp only [LExpr.freeVars, LocShape.toVar?_identifier, Option.toList_some, List.map_cons,
      List.map_nil, LocShape.children_identifier, List.attach_nil, List.flatMap_nil,
      List.append_nil, List.mem_singleton, Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    cases ty' with
    | none => exact h.elim
    | some s => exact ⟨s, rfl, h⟩
  | const | op | bvar => intro _ x ty hx; simp at hx
  | abs _ _ _ _ ih => intro h x ty hx; exact ih h x ty (by simpa using hx)
  | app _ _ _ ih1 ih2 =>
    intro h x ty hx
    simp only [LExpr.freeVars, List.mem_append] at hx
    rcases hx with hx | hx
    · exact ih1 h.1 x ty hx
    · exact ih2 h.2 x ty hx
  | quant _ _ _ _ _ _ ih1 ih2 =>
    intro h x ty hx
    simp only [LExpr.freeVars, List.mem_append] at hx
    rcases hx with hx | hx
    · exact ih1 h.1 x ty hx
    · exact ih2 h.2 x ty hx
  | eq _ _ _ ih1 ih2 =>
    intro h x ty hx
    simp only [LExpr.freeVars, List.mem_append] at hx
    rcases hx with hx | hx
    · exact ih1 h.1 x ty hx
    · exact ih2 h.2 x ty hx
  | ite _ _ _ _ ih1 ih2 ih3 =>
    intro h x ty hx
    simp only [LExpr.freeVars, List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · exact ih1 h.1 x ty hx
    · exact ih2 h.2.1 x ty hx
    · exact ih3 h.2.2 x ty hx

/-- If the type map `Γ` gives every variable the store `W` binds the sort of its value, a term
    annotated by `Γ` whose variables `W` binds annotates each with the sort of its value. -/
private theorem annotByStore {Γ : Map CoreIdent LMonoTy} {W : ValStore CoreLParams}
    {e : Expression.Expr}
    (hΓ : ∀ x w, W x = some w → Map.find? Γ x = some w.sort.toMonoTy)
    (hd : ∀ x ∈ LExpr.LExpr.getVars e, (W x).isSome) (ha : fvars_annotated_by Γ e) :
    ∀ x ty, (x, ty) ∈ e.freeVars → ∃ t, ty = some t ∧ W.ann x = some t := by
  intro x ty hx
  obtain ⟨s, rfl, hs⟩ := freeVars_of_annotated ha x ty hx
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hd x (LExpr.mem_getVars_of_mem_freeVars hx))
  refine ⟨s, rfl, ?_⟩
  rw [hs _ (hΓ x w hw)]
  simp [ValStore.ann, hw]

/-- A variable of a term below the counter `n` is a symbol below `n`. -/
private theorem symBelow_of_getVars {pre : String} {n : Nat} {u : Expression.Expr}
    {y : CoreIdent} (h : SymsBelow pre n u) (hy : y ∈ LExpr.LExpr.getVars u) :
    SymBelow pre n y := by
  rw [getVars_eq_freeVars_idents, List.mem_map] at hy
  obtain ⟨p, hp, rfl⟩ := hy
  exact h p hp

/-- A term annotated with a type at each free-variable occurrence, `Γ`'s type where `Γ` has one,
    is annotated by `Γ` (`fvars_annotated_by`). -/
private theorem annotated_of_freeVars {Γ : Map CoreIdent LMonoTy} :
    ∀ {e : Expression.Expr}, (∀ x ty, (x, ty) ∈ e.freeVars →
      ∃ s, ty = some s ∧ ∀ s', Map.find? Γ x = some s' → s = s') → fvars_annotated_by Γ e := by
  intro e
  induction e with
  | read m y ty =>
    intro h
    obtain ⟨s, rfl, hs⟩ := h y ty (by simp)
    exact hs
  | const | op | bvar => intro _; trivial
  | abs _ _ _ _ ih => exact fun h => ih fun x ty hx => h x ty (by simpa using hx)
  | app _ _ _ ih1 ih2 | eq _ _ _ ih1 ih2 | quant _ _ _ _ _ _ ih1 ih2 =>
    intro h
    exact ⟨ih1 fun x ty hx => h x ty (by simp [hx]),
      ih2 fun x ty hx => h x ty (by simp [hx])⟩
  | ite _ _ _ _ ih1 ih2 ih3 =>
    intro h
    exact ⟨ih1 fun x ty hx => h x ty (by simp [hx]),
      ih2 fun x ty hx => h x ty (by simp [hx]),
      ih3 fun x ty hx => h x ty (by simp [hx])⟩

/-- Under a well-formed factory, a variable of `symEval`'s result for an expression without
    symbols, on a store below the counter `n` (`StoreBelow`) each of whose terms has a value
    under `V`, is a symbol that `V` binds to a value of `M`. -/
private theorem symEval_vars {M : ModeledFactory CoreLParams} {cfg : ExploreCfg} {n : Nat}
    {σs : RStore Expression} {V : ValStore CoreLParams} {e t : Expression.Expr}
    (hWF : FactoryWF M.factory) (hσ : StoreBelow cfg.pre n σs)
    (hden : ∀ x u, σs x = some u → ∃ w, u.denoteEval M V = some w)
    (hns : exprNoSym cfg.pre e = true)
    (hsym : symEval cfg M.factory σs e = some t) :
    ∀ y ∈ LExpr.LExpr.getVars t, isSymName cfg.pre y = true ∧
      ∃ w, V y = some w ∧ w.tc = M.model.tcInterp := by
  unfold symEval at hsym
  split at hsym
  · rename_i hall
    cases hsym
    intro y hy
    rcases eval_getVars_origin (fun _ _ h => coreIdent_eq_of_name h) M.factory σs cfg.simpFuel e
      hWF (storeBelow_idempotent hσ) y hy
      with ⟨hye, hnone⟩ | ⟨x, u, _, hxu, hyu⟩
    · exfalso
      rw [getVars_eq_freeVars_idents, List.mem_map] at hye
      obtain ⟨⟨y', ty⟩, hmem, rfl⟩ := hye
      have h1 := List.all_eq_true.mp hall _ hmem
      have h2 := List.all_eq_true.mp hns _ hmem
      simp only [hnone, Option.isSome_none, Bool.or_false] at h1
      simp [h1] at h2
    · refine ⟨(symBelow_of_getVars (hσ x u hxu).2 hyu).isSymName, ?_⟩
      obtain ⟨w, hu⟩ := hden x u hxu
      exact LExpr.denoteEval_defines hu y hyu
  · cases hsym

/-- `LExpr.eval`, under a factory meeting the conditions of evaluator soundness and on a store
    well formed for it, keeps a well-typed, consistently annotated term annotated by the store's
    type map. -/
private theorem eval_annotated {F : Lambda.Factory CoreLParams} {σ : RStore Expression}
    {e : Expression.Expr} {τ : LMonoTy} (n : Nat) (hF : Lambda.FactoryG.EvalSoundWF F)
    (hEnvWF : Lambda.Env.StepWF F σ) (h₁ : LExpr.HasTypeA [] e τ) (hOps : OpsConsistent F e)
    (hA : fvars_annotated_by hEnvWF.typed.tyMap e) :
    ∀ x ty, (x, ty) ∈ (LExpr.eval n F σ e).fst.freeVars →
      ∃ s, ty = some s ∧ ∀ s', Map.find? hEnvWF.typed.tyMap x = some s' → s = s' := by
  have hFS : Lambda.FactoryG.EvalSoundWFS F := hF
  obtain ⟨e', hsteps, herase⟩ := eval_StepStar F σ e _ n hFS.wf.choose_spec.factoryWF rfl
  obtain ⟨-, -, hA'⟩ := StepStar.type_preservedOn hsteps h₁ hEnvWF (hFS.step _) hOps hA
  intro x ty hx
  rw [← LExpr.freeVars_of_eraseMetadata_eq _ _ herase] at hx
  exact freeVars_of_annotated hA' x ty hx

/-- Let the symbolic store `σs` be below the counter `n` (it binds no symbol and its terms
    mention only symbols below `n`), and track the reference store `σc` under `V` (each stored
    term evaluates under `V` to the value `σc` gives its variable), with a type map that gives
    every variable `mixStore` binds the sort of its value. Then every stored term denotes the
    value `mixStore`'s valuation gives its variable (`Env.InterpConsistentAt`). -/
private theorem interpConsistentAt_of_tracks {M : ModeledFactory CoreLParams} {pre : String}
    {n : Nat} {σs : RStore Expression} {V σc : ValStore CoreLParams}
    (hEnvWF : Lambda.Env.StepWF M.factory σs)
    (hΓ : ∀ x w, mixStore pre V σc x = some w →
      Map.find? hEnvWF.typed.tyMap x = some w.sort.toMonoTy)
    (hσ : StoreBelow pre n σs)
    (htrack : ∀ x u, σs x = some u → ∃ w, σc x = some w ∧ u.denoteEval M V = some w) :
    letI := M.model.allInhabited
    Env.InterpConsistentAt M.model.tcInterp M.model.opInterp
      ((mixStore pre V σc).fvarVal M.model.tcInterp) M.tyVarVal σs := by
  letI := M.model.allInhabited
  intro x u ty hx h
  obtain ⟨w, hw, hu⟩ := htrack x u hx
  have hWV : ∀ y ∈ LExpr.LExpr.getVars u, mixStore pre V σc y = V y := fun y hy => by
    simp [mixStore, (symBelow_of_getVars (hσ x u hx).2 hy).isSymName]
  have hcongr : u.denoteEval M (mixStore pre V σc) = u.denoteEval M V :=
    LExpr.denoteEval_congr u fun y _ hy => hWV y (LExpr.mem_getVars_of_mem_freeVars hy)
  have hdV := LExpr.denoteEval_defines hu
  have hdW : ValStore.Defines (mixStore pre V σc) M.model.tcInterp u := fun y hy => by
    rw [hWV y hy]; exact hdV y hy
  have hann := annotByStore hΓ (fun y hy => by
    obtain ⟨w', hw', _⟩ := hdW y hy; simp [hw']) (hEnvWF.annot x u hx)
  -- `u`'s own type is the ground type `denoteEval` checks it at.
  obtain ⟨-, τ', hτ', hg', -⟩ := (LExpr.denoteEval_eq_some_iff (T := CoreLParams)).mp
    (hcongr.trans hu)
  rw [LExpr.annotateFvars_eq_self u hann] at hτ'
  obtain rfl := HasTypeA_unique hτ' h
  have hb := denoteEval_eq_denote hdW hann h hg'
  rw [hcongr, hu] at hb
  simp only [ValStore.fvarVal, mixStore, (hσ x u hx).1, Bool.false_eq_true, ↓reduceIte, hw,
    Option.some.inj hb, Option.bind_some]
  rw [SemValue.read_self ⟨M.model.tcInterp, _, _⟩, Option.getD_some]

/-- **Evaluation agreement.** Let the symbolic store `σs` be below the counter `n` (it binds no
    symbol and its terms mention only symbols below `n`), each term evaluating under the model `V`
    to the value the reference store
    `σc` gives its variable; let `σs` be well formed for evaluation, with a type map that gives
    every variable `mixStore` binds the sort of its value, under a factory meeting the conditions
    of evaluator soundness. Let `e` be an expression without symbols, with consistent operator
    and free-variable annotations, of a ground type, whose variables `σc` binds. If `symEval`
    evaluates `e` to `t`, then `t` evaluates under `V` exactly as the reference evaluator
    (`denoteEval`) evaluates `e` in `σc`. -/
private theorem symEval_tracks {M : ModeledFactory CoreLParams} {cfg : ExploreCfg} {n : Nat}
    {σs : RStore Expression} {V σc : ValStore CoreLParams} {e t : Expression.Expr} {τ : LMonoTy}
    (hF : ExplorerFactoryOK M.factory) (hEnvWF : Lambda.Env.StepWF M.factory σs)
    (hΓ : ∀ x w, mixStore cfg.pre V σc x = some w →
      Map.find? hEnvWF.typed.tyMap x = some w.sort.toMonoTy)
    (hσ : StoreBelow cfg.pre n σs)
    (htrack : ∀ x u, σs x = some u → ∃ w, σc x = some w ∧ u.denoteEval M V = some w)
    (hns : exprNoSym cfg.pre e = true) (hOps : OpsConsistent M.factory e)
    (hA : fvars_annotated_by hEnvWF.typed.tyMap e)
    (hdc : ValStore.Defines σc M.model.tcInterp e) (h₁ : LExpr.HasTypeA [] e τ)
    (hg : τ.IsGround) (hsym : symEval cfg M.factory σs e = some t) :
    t.denoteEval M V = e.denoteEval M σc := by
  letI := M.model.allInhabited
  have hFS : Lambda.FactoryG.EvalSoundWFS M.factory := hF.sound
  have hnsym : ∀ x ty, (x, ty) ∈ e.freeVars → isSymName cfg.pre x = false := fun x ty hx => by
    have := List.all_eq_true.mp hns _ hx
    simpa using this
  -- On `e`, `mixStore` is the reference store.
  have hWe : e.denoteEval M (mixStore cfg.pre V σc) = e.denoteEval M σc :=
    LExpr.denoteEval_congr e fun x ty hx => by simp [mixStore, hnsym x ty hx]
  have hdW : ValStore.Defines (mixStore cfg.pre V σc) M.model.tcInterp e := fun x hx => by
    rw [getVars_eq_freeVars_idents, List.mem_map] at hx
    obtain ⟨⟨x', ty⟩, hmem, rfl⟩ := hx
    simp only [mixStore, hnsym x' ty hmem, Bool.false_eq_true, ↓reduceIte]
    exact hdc x' (LExpr.mem_getVars_of_mem_freeVars hmem)
  have hannE := annotByStore hΓ (fun x hx => by
    obtain ⟨w, hw, _⟩ := hdW x hx; simp [hw]) hA
  -- `symEval` keeps the denotation at `mixStore`'s valuation.
  obtain ⟨h₂, hden⟩ := symEval_denote M.model.tcInterp M.model.opInterp
    ((mixStore cfg.pre V σc).fvarVal M.model.tcInterp) M.tyVarVal hsym h₁
    M.model.interpConsistent M.model.constrConsistent
    ⟨hEnvWF, hFS.step _, hFS.wf,
      interpConsistentAt_of_tracks hEnvWF hΓ hσ htrack, hOps, hA⟩
  -- The result's variables are symbols bound by `V`, annotated with their sorts.
  have hvars := symEval_vars hFS.wf.choose_spec.factoryWF hσ
    (fun x u hx => (htrack x u hx).elim fun w h => ⟨w, h.2⟩) hns hsym
  have ht : t = (LExpr.eval cfg.simpFuel M.factory σs e).fst := by
    unfold symEval at hsym
    split at hsym
    · exact (Option.some.inj hsym).symm
    · cases hsym
  have hdWt : ValStore.Defines (mixStore cfg.pre V σc) M.model.tcInterp t := fun y hy => by
    obtain ⟨hs, hV⟩ := hvars y hy
    simpa [mixStore, hs] using hV
  have hannT : ∀ x ty, (x, ty) ∈ t.freeVars →
      ∃ s, ty = some s ∧ (mixStore cfg.pre V σc).ann x = some s := by
    intro x ty hx
    obtain ⟨s, rfl, hs⟩ := eval_annotated cfg.simpFuel hF.sound hEnvWF h₁ hOps hA x ty (ht ▸ hx)
    obtain ⟨w, hw, _⟩ := hdWt x (LExpr.mem_getVars_of_mem_freeVars hx)
    refine ⟨s, rfl, ?_⟩
    rw [hs _ (hΓ x w hw)]
    simp [ValStore.ann, hw]
  have hVt : t.denoteEval M V = t.denoteEval M (mixStore cfg.pre V σc) :=
    LExpr.denoteEval_congr t fun y _ hy => by
      simp [mixStore, (hvars y (LExpr.mem_getVars_of_mem_freeVars hy)).1]
  rw [hVt, denoteEval_eq_denote hdWt hannT h₂ hg, ← hWe,
    denoteEval_eq_denote hdW hannE h₁ hg, hden]

/-! ## The configuration an explorer configuration stands for -/

/-- The store of semantic values a symbolic store stands for under the modeled factory `M` and
    the model `V` of the symbols: each stored term replaced by its value under `V`
    (`denoteEval`); a term without one leaves its variable undefined. -/
@[expose] def absStoreV (M : ModeledFactory CoreLParams) (V : ValStore CoreLParams)
    (σ : RStore Expression) : SemanticStore Expression :=
  fun x => (σ x).bind fun r => r.denoteEval M V

/-- The environment of the reference semantics an explorer environment stands for under `M` and
    `V`: its store under `absStoreV`, with the factory `M`. -/
@[expose] def IEnv.absV {c : ExploreCfg} (M : ModeledFactory CoreLParams)
    (V : ValStore CoreLParams) (e : @IEnv Expression (symLang c)) : Imperative.Env Expression :=
  letI := symLang c
  { store := absStoreV M V e.store.get, factory := M }


/-! ## What a path's model keeps -/

/-- The model `V` binds only symbols below the counter `n` (names `mkSym` gives with the prefix
    `pre`), each to a value of `M`. A model built by finitely many extensions binds finitely many
    symbols, as a typed store (`StoreTypedV`) requires. -/
@[expose] def VBelow (M : ModeledFactory CoreLParams) (pre : String) (n : Nat)
    (V : ValStore CoreLParams) : Prop :=
  ∀ x w, V x = some w → SymBelow pre n x ∧ w.tc = M.model.tcInterp

/-- Every term the symbolic store `σ` holds has a value under `M` and `V`. -/
@[expose] def StoreDenotesV (M : ModeledFactory CoreLParams) (V : ValStore CoreLParams)
    (σ : RStore Expression) : Prop :=
  ∀ x u, σ x = some u → ∃ w, u.denoteEval M V = some w

/-- The symbolic store `σ` is well formed for evaluation under `M`'s factory, with a type map
    that gives each program variable the sort of the value `σ` stands for under `V`
    (`absStoreV`), and each symbol `V` binds the sort of its value. -/
def StoreTypedV (M : ModeledFactory CoreLParams) (pre : String) (V : ValStore CoreLParams)
    (σ : RStore Expression) : Prop :=
  ∃ h : Lambda.Env.StepWF M.factory σ, ∀ x w, mixStore pre V (absStoreV M V σ) x = some w →
    Map.find? h.typed.tyMap x = some w.sort.toMonoTy

/-- An expression without symbols whose variables the semantic store `absStoreV M V σ` binds at
    the sorts it annotates them with is annotated by the type map of a typed store
    (`StoreTypedV`). -/
private theorem annotated_of_storeTyped {M : ModeledFactory CoreLParams} {pre : String}
    {V : ValStore CoreLParams} {σ : RStore Expression} {e : Expression.Expr}
    (hEnvWF : Lambda.Env.StepWF M.factory σ)
    (hΓ : ∀ x w, mixStore pre V (absStoreV M V σ) x = some w →
      Map.find? hEnvWF.typed.tyMap x = some w.sort.toMonoTy)
    (hns : exprNoSym pre e = true)
    (hann : ∀ x ty, (x, ty) ∈ e.freeVars →
      ∃ s, ty = some s ∧ ValStore.ann (T := CoreLParams) (absStoreV M V σ) x = some s)
    (hdc : ValStore.Defines (T := CoreLParams) (absStoreV M V σ) M.model.tcInterp e) :
    fvars_annotated_by hEnvWF.typed.tyMap e := annotated_of_freeVars fun x ty hx => by
  obtain ⟨s, rfl, hs⟩ := hann x ty hx
  refine ⟨s, rfl, fun s' hs' => ?_⟩
  obtain ⟨w, hw, _⟩ := hdc x (LExpr.mem_getVars_of_mem_freeVars hx)
  have hx' : isSymName pre x = false := by
    have := List.all_eq_true.mp hns _ hx
    simpa using this
  have hm := hΓ x w (by simp [mixStore, hx', hw])
  rw [hm] at hs'
  simp only [ValStore.ann, hw, Option.map_some, Option.some.injEq] at hs
  exact hs.symm.trans (Option.some.inj hs')

/-- `symEval_tracks` for the store a tracked environment stands for: on a symbolic store below
    the counter `n` whose terms have values under `V` (`StoreDenotesV`) and which is typed
    (`StoreTypedV`), under a factory meeting the conditions of evaluator soundness, `symEval`'s
    result for an expression without symbols, with consistent operator annotations, of a ground
    type, whose variables the semantic store `absStoreV M V σs` binds at the sorts it annotates
    them with, evaluates under `V` exactly as the reference evaluator evaluates the expression in
    that store. -/
private theorem symEval_tracks_absV {M : ModeledFactory CoreLParams} {cfg : ExploreCfg} {n : Nat}
    {σs : RStore Expression} {V : ValStore CoreLParams} {e t : Expression.Expr} {τ : LMonoTy}
    (hF : ExplorerFactoryOK M.factory) (hσ : StoreBelow cfg.pre n σs)
    (hden : StoreDenotesV M V σs) (hT : StoreTypedV M cfg.pre V σs)
    (hns : exprNoSym cfg.pre e = true) (hOps : OpsConsistent M.factory e)
    (hann : ∀ x ty, (x, ty) ∈ e.freeVars →
      ∃ s, ty = some s ∧ ValStore.ann (T := CoreLParams) (absStoreV M V σs) x = some s)
    (hdc : ValStore.Defines (T := CoreLParams) (absStoreV M V σs) M.model.tcInterp e)
    (h₁ : LExpr.HasTypeA [] e τ) (hg : τ.IsGround)
    (hsym : symEval cfg M.factory σs e = some t) :
    t.denoteEval M V = e.denoteEval M (absStoreV M V σs) := by
  obtain ⟨hEnvWF, hΓ⟩ := hT
  have htrack : ∀ x u, σs x = some u →
      ∃ w, absStoreV M V σs x = some w ∧ u.denoteEval M V = some w := fun x u hx => by
    obtain ⟨w, hw⟩ := hden x u hx
    exact ⟨w, by simp [absStoreV, hx, hw], hw⟩
  have hA := annotated_of_storeTyped hEnvWF hΓ hns hann hdc
  exact symEval_tracks hF hEnvWF hΓ hσ htrack hns hOps hA hdc h₁ hg hsym

/-! ## Changing the model above the counter -/

/-- On a store below the counter `n` (`StoreBelow`), two models that agree on the symbols below
    `n` give the same semantic store. -/
private theorem absStoreV_agree {M : ModeledFactory CoreLParams} {V V' : ValStore CoreLParams}
    {pre : String} {n : Nat} {σ : RStore Expression} (hσ : StoreBelow pre n σ)
    (h : ∀ x, SymBelow pre n x → V' x = V x) : absStoreV M V' σ = absStoreV M V σ := by
  funext x
  unfold absStoreV
  cases hx : σ x with
  | none => rfl
  | some u => simp only [Option.bind_some]; exact denoteEval_agree_below (hσ x u hx).2 h

/-- On a store below the counter `n`, two models that agree on the symbols below `n` give every
    stored term a value alike. -/
private theorem storeDenotesV_agree {M : ModeledFactory CoreLParams} {V V' : ValStore CoreLParams}
    {pre : String} {n : Nat} {σ : RStore Expression} (hσ : StoreBelow pre n σ)
    (h : ∀ x, SymBelow pre n x → V' x = V x) : StoreDenotesV M V' σ ↔ StoreDenotesV M V σ := by
  unfold StoreDenotesV
  refine forall_congr' fun x => forall_congr' fun u => imp_congr_right fun hx => ?_
  rw [denoteEval_agree_below (hσ x u hx).2 h]

/-! ## Branches -/

/-- A condition the path condition refutes (`pcRefutes`) is false where the path condition holds
    under `M` and `V`. -/
private theorem not_denTrue_of_refutes {M : ModeledFactory CoreLParams} {V : ValStore CoreLParams}
    {st : PathState} {g : Expression.Expr} (hpc : PCHolds (DenTrue M V) st)
    (h : pcRefutes (pcExprs st.pc) g = true) : ¬ DenTrue M V g := by
  simp only [pcRefutes, pcExprs, List.any_map, List.any_eq_true, Function.comp_apply,
    Bool.or_eq_true] at h
  obtain ⟨p, hp, h | h⟩ := h
  · exact denTrue_negate (denTrue_locInsensitive M V _ _ h (hpc p hp))
  · intro hg
    exact denTrue_negate (denTrue_locInsensitive M V _ _ h hg) (hpc p hp)

/-- Each definition's symbol is a free variable annotated with the sort of the value the model
    `V` binds it to. -/
@[expose] def DefsWF (V : ValStore CoreLParams) (defs : List Def) : Prop :=
  ∀ d ∈ defs, ∃ m y s, d.sym = .read m y (some s) ∧ ∃ w, V y = some w ∧ w.sort.toMonoTy = s

/-- Every free-variable occurrence of `e` is annotated, with the sort of the value the model `V`
    binds the variable to. -/
@[expose] def SortedIn (V : ValStore CoreLParams) (e : Expression.Expr) : Prop :=
  ∀ x ty, (x, ty) ∈ e.freeVars → ∃ s w, ty = some s ∧ V x = some w ∧ w.sort.toMonoTy = s

/-- `SortedIn` holds under a model that agrees below a counter, for a term whose free variables
    are below it. -/
private theorem SortedIn.agree {pre : String} {n : Nat} {V V' : ValStore CoreLParams}
    {e : Expression.Expr} (hb : SymsBelow pre n e) (h : ∀ y, SymBelow pre n y → V' y = V y)
    (hs : SortedIn V e) : SortedIn V' e := fun x ty hx => by
  obtain ⟨s, w, hty, hV, hw⟩ := hs x ty hx
  exact ⟨s, w, hty, (h x (hb (x, ty) hx)).trans hV, hw⟩

/-- Negating a condition keeps `SortedIn`. -/
private theorem SortedIn.negate {V : ValStore CoreLParams} {g : Expression.Expr}
    (hs : SortedIn V g) : SortedIn V (negate g) := fun x ty hx => by
  have : LExpr.freeVars (SymExec.negate g) = LExpr.freeVars g := by
    unfold SymExec.negate; simp [Core.false, Core.true, LExpr.boolConst]
  rw [this] at hx
  exact hs x ty hx

/-- Replacing subterms by symbols of definitions each a free variable annotated with the sort of
    its value under `V` (`DefsWF`) keeps `SortedIn`. -/
private theorem Replaced.sortedIn {V : ValStore CoreLParams} {defs : List Def}
    (hwf : DefsWF V defs) :
    ∀ {e e' : Expression.Expr}, Replaced defs e e' → SortedIn V e → SortedIn V e'
  | _, _, .refl _, h => h
  | _, _, .sym _ ⟨_, _, hd, _⟩, _ => by
    obtain ⟨m, y, s, hs, w, hVy, hsort⟩ := hwf _ hd
    simp only at hs
    rw [hs]
    intro x ty hx
    simp only [LExpr.freeVars, LocShape.toVar?_identifier, Option.toList_some, List.map_cons,
      List.map_nil, LocShape.children_identifier, List.attach_nil, List.flatMap_nil,
      List.append_nil, List.mem_singleton, Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    exact ⟨s, w, rfl, hVy, hsort⟩
  | _, _, .app hf ha, h => fun x ty hx => by
    simp only [LExpr.freeVars, List.mem_append] at hx
    rcases hx with hx | hx
    · exact Replaced.sortedIn hwf hf (fun x ty hx => h x ty (by simp [hx])) x ty hx
    · exact Replaced.sortedIn hwf ha (fun x ty hx => h x ty (by simp [hx])) x ty hx
  | _, _, .ite hc ht hf, h => fun x ty hx => by
    simp only [LExpr.freeVars, List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · exact Replaced.sortedIn hwf hc (fun x ty hx => h x ty (by simp [hx])) x ty hx
    · exact Replaced.sortedIn hwf ht (fun x ty hx => h x ty (by simp [hx])) x ty hx
    · exact Replaced.sortedIn hwf hf (fun x ty hx => h x ty (by simp [hx])) x ty hx
  | _, _, .eq hx hy, h => fun x ty hx' => by
    simp only [LExpr.freeVars, List.mem_append] at hx'
    rcases hx' with hx' | hx'
    · exact Replaced.sortedIn hwf hx (fun x ty hx => h x ty (by simp [hx])) x ty hx'
    · exact Replaced.sortedIn hwf hy (fun x ty hx => h x ty (by simp [hx])) x ty hx'

/-- The data of the path state `st` is well sorted under the model `V`: each definition's
    symbol is a free variable annotated with the sort of its value under `V` (`DefsWF`), and each
    definition's value and each entry of the path condition is `SortedIn` the model. -/
@[expose] def PathWF (V : ValStore CoreLParams) (st : PathState) : Prop :=
  DefsWF V st.defs ∧ (∀ d ∈ st.defs, SortedIn V d.value) ∧ ∀ p ∈ st.pc, SortedIn V p.2.1

/-- Replacing subterms by symbols (`Replaced`) keeps ground annotations, when each definition's
    symbol is a free variable (`DefsWF`). -/
private theorem Replaced.annGround {V : ValStore CoreLParams} {defs : List Def}
    (hwf : DefsWF V defs) :
    ∀ {e e' : Expression.Expr}, Replaced defs e e' → e.AnnGround → e'.AnnGround
  | _, _, .refl _, h => h
  | _, _, .sym _ ⟨_, _, hd, _⟩, _ => by
    obtain ⟨m, y, s, hs, -⟩ := hwf _ hd
    simp only at hs
    rw [hs]; trivial
  | _, _, .app hf ha, h => ⟨Replaced.annGround hwf hf h.1, Replaced.annGround hwf ha h.2⟩
  | _, _, .ite hc ht hf, h => ⟨Replaced.annGround hwf hc h.1, Replaced.annGround hwf ht h.2.1,
      Replaced.annGround hwf hf h.2.2⟩
  | _, _, .eq hx hy, h => ⟨Replaced.annGround hwf hx h.1, Replaced.annGround hwf hy h.2⟩

/-- Replacing subterms of a term with ground annotations by symbols of definitions (`Replaced`)
    that hold under the modeled factory `M` and the model `V` (`DefsTrue`), each symbol a free
    variable (`DefsWF`), keeps the term's value under `M` and `V`: the semantic counterpart of
    `Memo.rewrite_replaced`. -/
private theorem denoteEval_replaced {M : ModeledFactory CoreLParams} {V : ValStore CoreLParams}
    {defs : List Def} (hdefs : DefsTrue M V defs) (hwf : DefsWF V defs) :
    ∀ {e e' : Expression.Expr}, Replaced defs e e' → e.AnnGround →
      e'.denoteEval M V = e.denoteEval M V
  | _, _, .refl _, _ => rfl
  | _, _, .sym hr ⟨v, i, hd, hb⟩, h => by
    obtain ⟨w, hv, ht⟩ := hdefs _ hd
    simp only at hv ht
    rw [← denoteEval_replaced hdefs hwf hr h, ht, ← hv]
    exact LExpr.denoteEval_eqModuloMeta (T := CoreLParams)
      (LExpr.eqModuloMeta_iff (T := CoreLParams).2
      (LExpr.eraseMetadata_eq_of_beqIgnoringMetadata hb))
  | _, _, .app hf ha, h =>
    LExpr.denoteEval_app_congr ⟨"x", ()⟩ ⟨"y", ()⟩ (by simp) h.1 (Replaced.annGround hwf hf h.1)
      (denoteEval_replaced hdefs hwf hf h.1) (denoteEval_replaced hdefs hwf ha h.2)
  | _, _, .ite hc ht hf, h =>
    LExpr.denoteEval_ite_congr (denoteEval_replaced hdefs hwf hc h.1)
      (denoteEval_replaced hdefs hwf ht h.2.1) (denoteEval_replaced hdefs hwf hf h.2.2)
  | _, _, .eq hx hy, h =>
    LExpr.denoteEval_eq_congr ⟨"x", ()⟩ ⟨"y", ()⟩ (by simp) h.1 (Replaced.annGround hwf hx h.1)
      (denoteEval_replaced hdefs hwf hx h.1) (denoteEval_replaced hdefs hwf hy h.2)

/-- A term with ground annotations, recorded over a path's named values (`Memo.rewrite`), has the
    same value under `M` and `V` as the term itself, when the path's memo is sound for its
    definitions (`MemoSound`) and the definitions hold under `M` and `V` (`DefsTrue`, `DefsWF`). -/
private theorem denoteEval_rewrite {M : ModeledFactory CoreLParams} {V : ValStore CoreLParams}
    {st : PathState} (hm : MemoSound st.memo st.defs) (hdefs : DefsTrue M V st.defs)
    (hwf : PathWF V st) {e : Expression.Expr} (he : e.AnnGround) :
    (st.memo.rewrite e).denoteEval M V = e.denoteEval M V :=
  denoteEval_replaced hdefs hwf.1 (Memo.rewrite_replaced hm e) he

/-- At a branch on a guard `g` whose recorded form (over the path's named values,
    `st.memo.rewrite g`) has the Boolean value `b` under `M` and `V`, from a path state whose path
    condition holds under them, some outcome of `branch` takes `b`, keeps the path condition true,
    and has the shape `BranchOutcome` for the recorded guard. -/
theorem forkBranch_tracks {M : ModeledFactory CoreLParams} {V : ValStore CoreLParams}
    (c : ExploreCfg) (F : Lambda.Factory CoreLParams) (σ : RStore Expression)
    (g : Expression.Expr) (cfg : ExploreCfg) (st : PathState) (b : Bool)
    (hpc : PCHolds (DenTrue M V) st)
    (hg : (st.memo.rewrite g).denoteEval M V = some (SemValue.ofBool M.model.tcInterp b)) :
    ∃ o ∈ forkBranch c F σ g cfg st, o.1 = .ok b ∧ PCHolds (DenTrue M V) o.2 ∧
      BranchOutcome st (st.memo.rewrite g) o := by
  have hshape := (forkBranch_outcomes c F σ g cfg st).1
  have hfork := forkBranch_fork c F σ g cfg st
  have heq := forkBranch_eq c F σ g cfg st
  generalize st.memo.rewrite g = r at hg hshape hfork heq ⊢
  have htrue : b = true → DenTrue M V r := by rintro rfl; exact hg
  have hfalse : DenTrue M V r → b = true := fun h => by
    unfold DenTrue at h
    rw [hg] at h
    exact SemValue.ofBool_injective (Option.some.inj h)
  by_cases h1 : pcContains (pcExprs st.pc) r = true
  · have hb := hfalse (holds_of_contains (denTrue_locInsensitive M V) hpc h1)
    subst hb
    have hm : ((.ok true, st) : Out Bool × PathState) ∈ forkBranch c F σ g cfg st := by
      rw [heq]; simp [h1]
    exact ⟨_, hm, rfl, hpc, hshape _ hm⟩
  · by_cases h2 : pcRefutes (pcExprs st.pc) r = true
    · have hb : b = false := by
        cases b
        · rfl
        · exact absurd (htrue rfl) (not_denTrue_of_refutes hpc h2)
      subst hb
      have hm : ((.ok false, st) : Out Bool × PathState) ∈ forkBranch c F σ g cfg st := by
        rw [heq]; simp [h1, h2]
      exact ⟨_, hm, rfl, hpc, hshape _ hm⟩
    · simp only [Bool.not_eq_true] at h1 h2
      obtain ⟨lt, lf, he⟩ := hfork h1 h2
      cases b
      · have hm : ((.ok false, { st with pc := (lf, negate r, #[]) :: st.pc }) :
            Out Bool × PathState) ∈ forkBranch c F σ g cfg st := by rw [he]; simp
        refine ⟨_, hm, rfl, ?_, hshape _ hm⟩
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact denTrue_negate_iff.2 hg
        · exact hpc p hp
      · have hm : ((.ok true, { st with pc := (lt, r, #[]) :: st.pc }) :
            Out Bool × PathState) ∈ forkBranch c F σ g cfg st := by rw [he]; simp
        refine ⟨_, hm, rfl, ?_, hshape _ hm⟩
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact hg
        · exact hpc p hp

/-- A term the explorer reads as the Boolean literal `b` (`InterpLang.boolLit?` under
    `symLang`) evaluates to `b` under every modeled factory and store. -/
private theorem denoteEval_of_boolLit {c : ExploreCfg} {M : ModeledFactory CoreLParams}
    {V : ValStore CoreLParams} {v : Expression.Expr} {b : Bool}
    (h : @InterpLang.boolLit? Expression _ (symLang c) v = some b) :
    v.denoteEval M V = some (SemValue.ofBool M.model.tcInterp b) := by
  have key : ∀ b' : Bool, LExpr.eqModuloMeta v (LExpr.boolConst valueLoc b') = true →
      v.denoteEval M V = some (SemValue.ofBool M.model.tcInterp b') := by
    intro b' hb'
    have : ∃ m, v = LExpr.boolConst m b' := by
      unfold LExpr.eqModuloMeta BEq.beq instBEqLExprOfIdentifier at hb'
      cases v <;> simp_all [LExpr.eraseMetadata, LExpr.replaceMetadata, LExpr.boolConst, LExpr.beq]
    obtain ⟨m, rfl⟩ := this
    exact LExpr.denoteEval_boolConst (T := CoreLParams)
  unfold InterpLang.boolLit? at h
  split at h
  · rename_i h1; cases h; exact key true h1
  · split at h
    · rename_i h2; cases h; exact key false h2
    · cases h

/-- The fresh Boolean symbol a nondeterministic choice draws is no Boolean literal
    (`InterpLang.boolLit?` under `symLang`). -/
theorem boolLit_mkSym {c : ExploreCfg} (n : Nat) :
    @InterpLang.boolLit? Expression _ (symLang c) (mkSym c.pre n .bool "") = none := by
  letI := symLang c
  have key : ∀ b, LExpr.eqModuloMeta (mkSym c.pre n .bool "")
      (LExpr.boolConst valueLoc b) = false := by
    intro b
    unfold LExpr.eqModuloMeta BEq.beq instBEqLExprOfIdentifier
    simp [mkSym, LExpr.eraseMetadata, LExpr.replaceMetadata, LExpr.beq]
  unfold InterpLang.boolLit?
  change (if LExpr.eqModuloMeta (mkSym c.pre n .bool "")
      (LExpr.boolConst valueLoc true : Expression.Expr) = true then _ else
    if LExpr.eqModuloMeta (mkSym c.pre n .bool "")
      (LExpr.boolConst valueLoc false : Expression.Expr) = true then _ else _) = _
  rw [key true, key false]
  rfl

/-! ## Guards -/

/-- What evaluation agreement needs of an expression still to run, at the semantic store `σc`:
    ground annotations (`LExpr.AnnGround`: of operators, abstractions and quantifiers),
    consistent operator annotations, every free variable annotated with the sort of
    the value `σc` binds it to (of `M`), and a ground type. -/
@[expose] def ExprOK (M : ModeledFactory CoreLParams) (σc : SemanticStore Expression)
    (e : Expression.Expr) : Prop :=
  e.AnnGround ∧ OpsConsistent M.factory e ∧
    (∀ x ty, (x, ty) ∈ e.freeVars →
      ∃ s, ty = some s ∧ ValStore.ann (T := CoreLParams) σc x = some s) ∧
    ValStore.Defines (T := CoreLParams) σc M.model.tcInterp e ∧
    ∃ τ, LExpr.HasTypeA [] e τ ∧ τ.IsGround

/-- What evaluation agreement needs of a tracked symbolic store: below the counter `n`, every term
    with a value under `V`, typed, and with ground annotations. -/
@[expose] def StoreOK (M : ModeledFactory CoreLParams) (pre : String) (n : Nat)
    (V : ValStore CoreLParams) (σ : RStore Expression) : Prop :=
  StoreBelow pre n σ ∧ StoreDenotesV M V σ ∧ StoreTypedV M pre V σ ∧ StoreAnnGround σ

/-- Every term a tracked store holds has consistent operator annotations. -/
private theorem storeOK_ops {M : ModeledFactory CoreLParams} {pre : String} {n : Nat}
    {V : ValStore CoreLParams} {σ : RStore Expression} (hσ : StoreOK M pre n V σ) :
    ∀ x u, σ x = some u → OpsConsistent M.factory u :=
  hσ.2.2.1.elim fun h _ => h.ops

/-- Every term a tracked store holds is `SortedIn` the model. -/
private theorem storeOK_sortedIn {M : ModeledFactory CoreLParams} {pre : String} {n : Nat}
    {V : ValStore CoreLParams} {σ : RStore Expression} (hσ : StoreOK M pre n V σ) {x : CoreIdent}
    {u : Expression.Expr} (hx : σ x = some u) : SortedIn V u := by
  obtain ⟨hb, hd, ⟨hEnvWF, hΓ⟩, -⟩ := hσ
  obtain ⟨wu, hwu⟩ := hd x u hx
  have hdef := LExpr.denoteEval_defines hwu
  intro y ty hy
  obtain ⟨s, rfl, hs⟩ := freeVars_of_annotated (hEnvWF.annot x u hx) y ty hy
  obtain ⟨w, hVy, -⟩ := hdef y (LExpr.mem_getVars_of_mem_freeVars hy)
  have hys : isSymName pre y = true := ((hb x u hx).2 (y, some s) hy).isSymName
  have hm := hΓ y w (by simp [mixStore, hys, hVy])
  exact ⟨s, w, rfl, hVy, (hs _ hm).symm⟩

/-- On a tracked store (`StoreOK`), under a factory meeting `ExplorerFactoryOK`, `symEval`'s result
    for an expression without symbols that meets `ExprOK` in the store the tracked store stands
    for evaluates under `V` exactly as the reference evaluator evaluates the expression there. -/
private theorem symEval_tracks_ok {M : ModeledFactory CoreLParams} {cfg : ExploreCfg} {n : Nat}
    {σs : RStore Expression} {V : ValStore CoreLParams} {e t : Expression.Expr}
    (hF : ExplorerFactoryOK M.factory) (hσ : StoreOK M cfg.pre n V σs)
    (hns : exprNoSym cfg.pre e = true) (he : ExprOK M (absStoreV M V σs) e)
    (hsym : symEval cfg M.factory σs e = some t) :
    t.denoteEval M V = e.denoteEval M (absStoreV M V σs) := by
  obtain ⟨-, hOps, hann, hdc, τ, h₁, hg⟩ := he
  exact symEval_tracks_absV hF hσ.1 hσ.2.1 hσ.2.2.1 hns hOps hann hdc h₁ hg hsym

/-! ## Stores well formed for evaluation, after an update -/

/-- Terms equal up to metadata have consistent operator annotations alike. -/
private theorem opsConsistent_of_erase {F : Lambda.Factory CoreLParams} :
    ∀ {a b : Expression.Expr}, a.eraseMetadata = b.eraseMetadata → OpsConsistent F a →
      OpsConsistent F b := by
  intro a
  induction a with
  | op m n ty =>
    intro b h ha
    cases b <;> simp only [LExpr.eraseMetadata, LExpr.replaceMetadata, reduceCtorEq] at h
    simp only [LExpr.op.injEq, true_and] at h
    obtain ⟨rfl, rfl⟩ := h
    unfold OpsConsistent at ha ⊢
    simpa [LFuncG.opTypeSubst] using ha
  | const | bvar | read =>
    intro b h _
    cases b <;> simp_all [LExpr.eraseMetadata, LExpr.replaceMetadata, OpsConsistent]
  | app m f x ih1 ih2 =>
    intro b h ha
    cases b <;> simp only [LExpr.eraseMetadata, LExpr.replaceMetadata, reduceCtorEq] at h
    simp only [LExpr.app.injEq] at h
    exact ⟨ih1 h.2.1 ha.1, ih2 h.2.2 ha.2⟩
  | abs m n ty e ih =>
    intro b h ha
    cases b <;> simp only [LExpr.eraseMetadata, LExpr.replaceMetadata, reduceCtorEq] at h
    simp only [LExpr.abs.injEq] at h
    exact (ih (b := _) h.2.2.2 ha :)
  | quant m k n ty tr e ih1 ih2 =>
    intro b h ha
    cases b <;> simp only [LExpr.eraseMetadata, LExpr.replaceMetadata, reduceCtorEq] at h
    simp only [LExpr.quant.injEq] at h
    exact ⟨ih1 h.2.2.2.2.1 ha.1, ih2 h.2.2.2.2.2 ha.2⟩
  | ite m c t f ih1 ih2 ih3 =>
    intro b h ha
    cases b <;> simp only [LExpr.eraseMetadata, LExpr.replaceMetadata, reduceCtorEq] at h
    simp only [LExpr.ite.injEq] at h
    exact ⟨ih1 h.2.1 ha.1, ih2 h.2.2.1 ha.2.1, ih3 h.2.2.2 ha.2.2⟩
  | eq m x y ih1 ih2 =>
    intro b h ha
    cases b <;> simp only [LExpr.eraseMetadata, LExpr.replaceMetadata, reduceCtorEq] at h
    simp only [LExpr.eq.injEq] at h
    exact ⟨ih1 h.2.1 ha.1, ih2 h.2.2 ha.2⟩

/-- Changing a type map at a name a term does not mention keeps the term annotated by it. -/
private theorem annotated_insert_of_not_mem {Γ : Map CoreIdent LMonoTy} {x : CoreIdent}
    {ty : LMonoTy} {u : Expression.Expr} (hu : fvars_annotated_by Γ u)
    (hx : x ∉ LExpr.LExpr.getVars u) : fvars_annotated_by (Γ.insert x ty) u :=
  annotated_of_freeVars fun z tz hz => by
    obtain ⟨s, rfl, hs⟩ := freeVars_of_annotated hu z tz hz
    refine ⟨s, rfl, fun s' hs' => hs s' ?_⟩
    have hzx : z ≠ x := fun h => hx (h ▸ LExpr.mem_getVars_of_mem_freeVars hz)
    rwa [Map.find?_insert_ne _ _ _ _ hzx] at hs'

/-- `LExpr.eval`, under a factory meeting the conditions of evaluator soundness and on a store
    well formed for evaluation, keeps a term of type `τ` with consistent operator annotations and
    annotated by the store's type map: the result has the same three properties. -/
private theorem eval_wf {F : Lambda.Factory CoreLParams} {σ : RStore Expression}
    {e : Expression.Expr} {τ : LMonoTy} (n : Nat) (hF : Lambda.FactoryG.EvalSoundWF F)
    (hEnvWF : Lambda.Env.StepWF F σ) (h₁ : LExpr.HasTypeA [] e τ) (hOps : OpsConsistent F e)
    (hA : fvars_annotated_by hEnvWF.typed.tyMap e) :
    LExpr.HasTypeA [] (LExpr.eval n F σ e).fst τ ∧ OpsConsistent F (LExpr.eval n F σ e).fst ∧
      fvars_annotated_by hEnvWF.typed.tyMap (LExpr.eval n F σ e).fst := by
  have hFS : Lambda.FactoryG.EvalSoundWFS F := hF
  obtain ⟨e', hsteps, herase⟩ := eval_StepStar F σ e _ n hFS.wf.choose_spec.factoryWF rfl
  obtain ⟨hty', hops', -⟩ := StepStar.type_preservedOn hsteps h₁ hEnvWF (hFS.step _) hOps hA
  refine ⟨?_, opsConsistent_of_erase herase hops',
    annotated_of_freeVars (eval_annotated n hF hEnvWF h₁ hOps hA)⟩
  rw [LExpr.HasTypeA_iff_typeCheck, replaceMetadata_typeCheck (fun _ => ()), ← LExpr.eraseMetadata,
    ← herase, LExpr.eraseMetadata, ← replaceMetadata_typeCheck, ← LExpr.HasTypeA_iff_typeCheck]
  exact hty'

/-- A store well formed for evaluation stays so when the name `x` is bound to a locally closed,
    consistently operator-annotated term of type `ty`, annotated by the type map with `x` at `ty`,
    provided no other stored term mentions `x`; its type map gains `x` at `ty`. -/
private def stepWF_update {F : Lambda.Factory CoreLParams} {σ : RStore Expression}
    (h : Lambda.Env.StepWF F σ) (x : CoreIdent) (t : Expression.Expr) (ty : LMonoTy)
    (ht : LExpr.HasTypeA [] t ty) (hlc : LExpr.lcAt 0 t = true) (hops : OpsConsistent F t)
    (hannT : fvars_annotated_by (h.typed.tyMap.insert x ty) t)
    (hfresh : ∀ y u, σ y = some u → y ≠ x → x ∉ LExpr.LExpr.getVars u) :
    Lambda.Env.StepWF F (RStore.update σ x t) where
  typed :=
    { tyMap := h.typed.tyMap.insert x ty
      wt := fun y u ty' hy hty => by
        by_cases hyx : y = x
        · subst hyx
          simp only [RStore.update, ↓reduceIte, Option.some.injEq] at hy
          rw [Map.find?_insert_self] at hty
          subst hy; cases hty; exact ht
        · simp only [RStore.update, hyx, ↓reduceIte] at hy
          rw [Map.find?_insert_ne _ _ _ _ hyx] at hty
          exact h.typed.wt y u ty' hy hty
      cover := fun y u hy => by
        by_cases hyx : y = x
        · subst hyx; exact ⟨ty, Map.find?_insert_self _ _ _⟩
        · simp only [RStore.update, hyx, ↓reduceIte] at hy
          rw [Map.find?_insert_ne _ _ _ _ hyx]
          exact h.typed.cover y u hy }
  lc := fun y u hy => by
    by_cases hyx : y = x
    · subst hyx; simp only [RStore.update, ↓reduceIte, Option.some.injEq] at hy; subst hy; exact hlc
    · simp only [RStore.update, hyx, ↓reduceIte] at hy; exact h.lc y u hy
  ops := fun y u hy => by
    by_cases hyx : y = x
    · subst hyx; simp only [RStore.update, ↓reduceIte, Option.some.injEq] at hy; subst hy
      exact hops
    · simp only [RStore.update, hyx, ↓reduceIte] at hy; exact h.ops y u hy
  annot := fun y u hy => by
    by_cases hyx : y = x
    · subst hyx; simp only [RStore.update, ↓reduceIte, Option.some.injEq] at hy; subst hy
      exact hannT
    · simp only [RStore.update, hyx, ↓reduceIte] at hy
      exact annotated_insert_of_not_mem (h.annot y u hy) (hfresh y u hy hyx)

/-- A store well formed for evaluation stays so with its type map extended at a name `s` it
    does not bind and no stored term mentions. -/
private def stepWF_insertTy {F : Lambda.Factory CoreLParams} {σ : RStore Expression}
    (h : Lambda.Env.StepWF F σ) (s : CoreIdent) (ty : LMonoTy) (hs : σ s = none)
    (hfresh : ∀ y u, σ y = some u → s ∉ LExpr.LExpr.getVars u) : Lambda.Env.StepWF F σ where
  typed :=
    { tyMap := h.typed.tyMap.insert s ty
      wt := fun y u ty' hy hty => by
        have hys : y ≠ s := fun e => by subst e; rw [hs] at hy; cases hy
        rw [Map.find?_insert_ne _ _ _ _ hys] at hty
        exact h.typed.wt y u ty' hy hty
      cover := fun y u hy => by
        have hys : y ≠ s := fun e => by subst e; rw [hs] at hy; cases hy
        rw [Map.find?_insert_ne _ _ _ _ hys]
        exact h.typed.cover y u hy }
  lc := h.lc
  ops := h.ops
  annot := fun y u hy => annotated_insert_of_not_mem (h.annot y u hy) (hfresh y u hy)

/-- A value of a ground type `τ` that `denoteEval` gives a term annotated by its store has the
    sort `τ`. -/
private theorem sort_of_denoteEval {M : ModeledFactory CoreLParams} {W : ValStore CoreLParams}
    {e : Expression.Expr} {τ : LMonoTy} {w : SemValue} (hd : W.Defines M.model.tcInterp e)
    (hann : ∀ x ty, (x, ty) ∈ e.freeVars → ∃ t, ty = some t ∧ W.ann x = some t)
    (h : LExpr.HasTypeA [] e τ) (hg : τ.IsGround) (hw : e.denoteEval M W = some w) :
    w.sort.toMonoTy = τ := by
  rw [denoteEval_eq_denote hd hann h hg] at hw
  cases hw
  show (τ.substTyVars M.tyVarVal).toMonoTy = τ
  rw [hg.substTyVars_eq M.tyVarVal refTyVarVal]
  exact hg

/-- After the program variable `x` is bound to `symEval`'s result `t` for an expression `e`
    without symbols, typed and annotated at the store's values (`ExprOK`), a tracked store
    (`StoreOK`) is still typed (`StoreTypedV`), under a factory meeting the conditions of
    evaluator soundness. -/
private theorem storeTypedV_update {M : ModeledFactory CoreLParams} {cfg : ExploreCfg}
    {n : Nat} {σ : RStore Expression} {V : ValStore CoreLParams} {x : CoreIdent}
    {e t : Expression.Expr} (hF : ExplorerFactoryOK M.factory) (hσ : StoreOK M cfg.pre n V σ)
    (hns : exprNoSym cfg.pre e = true) (he : ExprOK M (absStoreV M V σ) e)
    (hsym : symEval cfg M.factory σ e = some t) (hx : isSymName cfg.pre x = false) :
    StoreTypedV M cfg.pre V (RStore.update σ x t) := by
  obtain ⟨hb, hd, ⟨hEnvWF, hΓ⟩, hag⟩ := hσ
  obtain ⟨-, hOps, hann, hdc, τ, h₁, hg⟩ := he
  have hFS : Lambda.FactoryG.EvalSoundWFS M.factory := hF.sound
  have hA := annotated_of_storeTyped hEnvWF hΓ hns hann hdc
  have ht : t = (LExpr.eval cfg.simpFuel M.factory σ e).fst := by
    unfold symEval at hsym
    split at hsym
    · exact (Option.some.inj hsym).symm
    · cases hsym
  obtain ⟨hty, hops, hannT⟩ := eval_wf cfg.simpFuel hF.sound hEnvWF h₁ hOps hA
  rw [← ht] at hty hops hannT
  have hvars := symEval_vars hFS.wf.choose_spec.factoryWF hb hd hns hsym
  have hxt : x ∉ LExpr.LExpr.getVars t := fun h => by
    have := (hvars x h).1; rw [hx] at this; cases this
  -- `t`'s value is the reference value of `e`, of sort `τ`.
  obtain ⟨w, hw⟩ : ∃ w, e.denoteEval M (absStoreV M V σ) = some w :=
    ⟨_, denoteEval_eq_denote hdc hann h₁ hg⟩
  have htw : t.denoteEval M V = some w :=
    (symEval_tracks_absV hF hb hd ⟨hEnvWF, hΓ⟩ hns hOps hann hdc h₁ hg hsym).trans hw
  have hsort := sort_of_denoteEval hdc hann h₁ hg hw
  refine ⟨stepWF_update hEnvWF x t τ hty (HasTypeA_nil_lcAt hty) hops
    (annotated_insert_of_not_mem hannT hxt) fun y u hy _ hxu => ?_, fun y w' hy => ?_⟩
  · have := (symBelow_of_getVars (hb y u hy).2 hxu).isSymName
    rw [hx] at this; cases this
  · by_cases hyx : y = x
    · subst hyx
      simp only [mixStore, hx, Bool.false_eq_true, ↓reduceIte, absStoreV, RStore.update,
        Option.bind_some, htw, Option.some.injEq] at hy
      subst hy
      show Map.find? (hEnvWF.typed.tyMap.insert y τ) y = _
      rw [Map.find?_insert_self, hsort]
    · show Map.find? (hEnvWF.typed.tyMap.insert x τ) y = _
      rw [Map.find?_insert_ne _ _ _ _ hyx]
      apply hΓ y w'
      unfold mixStore at hy ⊢
      split
      · simpa [*] using hy
      · simpa [absStoreV, RStore.update, hyx, *] using hy

/-- The explorer's evaluation (`symEval`) of an expression without symbols, typed and annotated at
    the values a tracked store (`StoreOK`) stands for (`ExprOK`), gives a term `SortedIn` the
    model. -/
private theorem symEval_sortedIn {M : ModeledFactory CoreLParams} {cfg : ExploreCfg} {n : Nat}
    {σ : RStore Expression} {V : ValStore CoreLParams} {e t : Expression.Expr}
    (hF : ExplorerFactoryOK M.factory) (hσ : StoreOK M cfg.pre n V σ)
    (hns : exprNoSym cfg.pre e = true) (he : ExprOK M (absStoreV M V σ) e)
    (hsym : symEval cfg M.factory σ e = some t) : SortedIn V t := by
  obtain ⟨hb, hd, ⟨hEnvWF, hΓ⟩, -⟩ := hσ
  obtain ⟨-, hOps, hann, hdc, τ, h₁, -⟩ := he
  have hA := annotated_of_storeTyped hEnvWF hΓ hns hann hdc
  have ht : t = (LExpr.eval cfg.simpFuel M.factory σ e).fst := by
    unfold symEval at hsym
    split at hsym
    · exact (Option.some.inj hsym).symm
    · cases hsym
  obtain ⟨-, -, hannT⟩ := eval_wf cfg.simpFuel hF.sound hEnvWF h₁ hOps hA
  rw [← ht] at hannT
  have hvars := symEval_vars hF.wf hb hd hns hsym
  intro x ty hx
  obtain ⟨s, rfl, hs⟩ := freeVars_of_annotated hannT x ty hx
  obtain ⟨hxs, w, hVx, -⟩ := hvars x (LExpr.mem_getVars_of_mem_freeVars hx)
  have hm := hΓ x w (by simp [mixStore, hxs, hVx])
  exact ⟨s, w, rfl, hVx, (hs _ hm).symm⟩
/-- Resolving a deterministic guard `g` from an explorer environment whose store is tracked
    (`StoreOK`) with `M`'s factory, where the reference evaluator gives `g` the Boolean `b` in the
    store the environment stands for, from a path state whose memo is sound and whose
    definitions hold under `V`: some outcome takes `b`, keeps the path condition true under
    `V` and changes the path state only as `branch` does (`BranchOutcome`), or the path stops. -/
theorem resolveGuard_tracks {c : ExploreCfg} {M : ModeledFactory CoreLParams} {n : Nat}
    {V : ValStore CoreLParams} (fuel : Nat) (env : @IEnv Expression (symLang c))
    (g : Expression.Expr) (cfg : ExploreCfg) (st : PathState) (b : Bool)
    (hF : ExplorerFactoryOK M.factory)
    (hσ : StoreOK M c.pre n V
      (@IStore.get Expression (symLang c) _ (@IEnv.store _ (symLang c) env)))
    (hfac : @IEnv.factory _ (symLang c) env = M.factory) (hns : exprNoSym c.pre g = true)
    (he : ExprOK M
      (absStoreV M V (@IStore.get Expression (symLang c) _ (@IEnv.store _ (symLang c) env))) g)
    (hev : g.denoteEval M
      (absStoreV M V (@IStore.get Expression (symLang c) _ (@IEnv.store _ (symLang c) env))) =
        some (SemValue.ofBool M.model.tcInterp b))
    (hpc : PCHolds (DenTrue M V) st) (hm : MemoSound st.memo st.defs)
    (hdefs : DefsTrue M V st.defs) (hwf : PathWF V st) :
    ∃ o ∈ @resolveGuard Expression ForkM _ _ (symLang c) _ (forkEffects c) _ _ fuel env (.det g)
        cfg st,
      (o.1 = .ok b ∧ PCHolds (DenTrue M V) o.2 ∧ o.2 = { st with pc := o.2.pc } ∧
        ∀ p ∈ o.2.pc, SortedIn V p.2.1) ∨
        ∃ r, o.1 = .stop r := by
  letI := symLang c
  generalize hσdef : env.store.get = σ at hσ he hev
  have hb : InterpLang.boundedEval (P := Expression) fuel env.factory σ g =
      symEval c M.factory σ g := by rw [hfac, ← hσdef]; rfl
  simp only [resolveGuard, InterpMeter.evalE_unmetered, hσdef, hb]
  cases hsym : symEval c M.factory σ g with
  | none => exact ⟨(.stop .expressionDidNotEvaluate, st), List.mem_singleton_self _,
      Or.inr ⟨_, rfl⟩⟩
  | some v =>
    have hv : v.denoteEval M V = some (SemValue.ofBool M.model.tcInterp b) :=
      (symEval_tracks_ok hF hσ hns he hsym).trans hev
    cases hl : InterpLang.boolLit? (P := Expression) v with
    | some bb =>
      have := (denoteEval_of_boolLit (c := c) (M := M) (V := V) hl).symm.trans hv
      obtain rfl := SemValue.ofBool_injective (Option.some.inj this)
      refine ⟨(.ok bb, st), ?_, Or.inl ⟨rfl, hpc, rfl, hwf.2.2⟩⟩
      cases bb <;> simp only [hl] <;> exact List.mem_singleton_self _
    | none =>
      simp only [hl]
      have hv' := (denoteEval_rewrite hm hdefs hwf
        (symEval_annGround hF hσ.2.2.2 (storeOK_ops hσ) he.1 he.2.1 hsym)).trans hv
      obtain ⟨o, ho, h1, h2, h3⟩ := forkBranch_tracks c env.factory σ v cfg st b hpc hv'
      have hg' : SortedIn V (st.memo.rewrite v) := Replaced.sortedIn hwf.1
        (Memo.rewrite_replaced hm v) (symEval_sortedIn hF hσ hns he hsym)
      refine ⟨o, ho, Or.inl ⟨h1, h2, ?_, ?_⟩⟩
      · rcases h3 with ⟨l, rfl⟩ | ⟨_, rfl⟩ | ⟨l, rfl⟩ | ⟨_, rfl⟩ <;> rfl
      · rcases h3 with ⟨l, rfl⟩ | ⟨_, rfl⟩ | ⟨l, rfl⟩ | ⟨_, rfl⟩
        · intro p hp
          rcases List.mem_cons.1 hp with rfl | hp
          · exact hg'
          · exact hwf.2.2 p hp
        · exact hwf.2.2
        · intro p hp
          rcases List.mem_cons.1 hp with rfl | hp
          · exact hg'.negate
          · exact hwf.2.2 p hp
        · exact hwf.2.2

/-! ## Havoc -/

/-- The model `V` with the symbol `x` bound to `v`. -/
@[expose] def extendV (V : ValStore CoreLParams) (x : CoreIdent) (v : SemValue) :
    ValStore CoreLParams :=
  fun y => if y = x then some v else V y

/-- The `k`-th symbol is not below a counter at most `k`. -/
private theorem not_symBelow_symIdent {pre : String} {n k : Nat} {name : String} (hk : n ≤ k) :
    ¬ SymBelow pre n (symIdent pre k name) := by
  rintro ⟨j, hj, a, h⟩
  have := symIdent_index_inj pre k j name a h
  omega

/-- Extending a model at the `k`-th symbol changes nothing below a counter at most `k`. -/
private theorem extendV_agree {pre : String} {n k : Nat} {name : String} {V : ValStore CoreLParams}
    {v : SemValue} (hk : n ≤ k) :
    ∀ x, SymBelow pre n x → extendV V (symIdent pre k name) v x = V x := by
  intro x hx
  have : x ≠ symIdent pre k name := fun h => not_symBelow_symIdent hk (h ▸ hx)
  simp [extendV, this]

/-- After the program variable `x` is bound to the fresh `k`-th symbol, at a counter `n ≤ k`, of
    a ground type `mty`, with the model extended at that symbol by a value of `M` of sort `mty`,
    a tracked store (`StoreOK`) is still typed (`StoreTypedV`). -/
private theorem storeTypedV_havoc {M : ModeledFactory CoreLParams} {pre : String} {n k : Nat}
    {name : String} {σ : RStore Expression} {V : ValStore CoreLParams} {x : CoreIdent}
    {mty : LMonoTy} {v : SemValue} (hσ : StoreOK M pre n V σ) (hk : n ≤ k)
    (hx : isSymName pre x = false) (hvtc : v.tc = M.model.tcInterp)
    (hvs : v.sort.toMonoTy = mty) :
    StoreTypedV M pre (extendV V (symIdent pre k name) v)
      (RStore.update σ x (mkSym pre k mty name)) := by
  obtain ⟨hb, hd, ⟨hEnvWF, hΓ⟩, hag⟩ := hσ
  have hs_sym : isSymName pre (symIdent pre k name) = true := isSymName_symIdent pre k name
  have hxs : x ≠ (symIdent pre k name) := fun h => by rw [h, hs_sym] at hx; cases hx
  have hσs : σ (symIdent pre k name) = none := by
    cases h : σ (symIdent pre k name) with
    | none => rfl
    | some u => have := (hb (symIdent pre k name) u h).1; rw [hs_sym] at this; cases this
  have hfresh : ∀ y u, σ y = some u → symIdent pre k name ∉ LExpr.LExpr.getVars u :=
    fun y u hy hsu =>
    not_symBelow_symIdent hk (symBelow_of_getVars (hb y u hy).2 hsu)
  let h1 := stepWF_insertTy hEnvWF (symIdent pre k name) mty hσs hfresh
  have hannT : fvars_annotated_by (h1.typed.tyMap.insert x mty) (mkSym pre k mty name) := by
    rw [mkSym_eq]
    intro ty' hty'
    show mty = ty'
    have : Map.find? ((hEnvWF.typed.tyMap.insert (symIdent pre k name) mty).insert x mty)
        (symIdent pre k name) = some mty := by
      rw [Map.find?_insert_ne _ _ _ _ (Ne.symm hxs), Map.find?_insert_self]
    exact Option.some.inj (this.symm.trans hty')
  refine ⟨stepWF_update h1 x (mkSym pre k mty name) mty (by
      rw [mkSym_eq]
      exact .read (by intro c hc; simp [Lambda.LocShape.children_identifier] at hc))
    (by rw [mkSym_eq]; simp [LExpr.lcAt]) (by rw [mkSym_eq]; trivial) hannT fun y u hy _ hxu => ?_,
    fun y w' hy => ?_⟩
  · have := (symBelow_of_getVars (hb y u hy).2 hxu).isSymName
    rw [hx] at this; cases this
  · show Map.find? ((hEnvWF.typed.tyMap.insert (symIdent pre k name) mty).insert x mty) y = _
    by_cases hyx : y = x
    · subst hyx
      have hden :
          (mkSym pre k mty name).denoteEval M (extendV V (symIdent pre k name) v) = some v := by
        rw [mkSym_eq]
        exact LExpr.denoteEval_fvar (T := CoreLParams) (by simp [extendV]) hvtc
      simp only [mixStore, hx, Bool.false_eq_true, ↓reduceIte, absStoreV, RStore.update,
        Option.bind_some, hden, Option.some.injEq] at hy
      subst hy
      rw [Map.find?_insert_self, hvs]
    · rw [Map.find?_insert_ne _ _ _ _ hyx]
      by_cases hys : y = (symIdent pre k name)
      · subst hys
        simp only [mixStore, hs_sym, ↓reduceIte, extendV, Option.some.injEq] at hy
        subst hy
        rw [Map.find?_insert_self, hvs]
      · rw [Map.find?_insert_ne _ _ _ _ hys]
        apply hΓ y w'
        unfold mixStore at hy ⊢
        split
        · rename_i hyp
          simpa [extendV, hys, hyp] using hy
        · rename_i hyp
          have hagree := absStoreV_agree (M := M) hb (extendV_agree (V := V) (v := v) (name := name)
            (pre := pre) hk)
          simp only [hyp, Bool.false_eq_true, ↓reduceIte] at hy
          rw [← hagree]
          simpa [absStoreV, RStore.update, hyx] using hy

/-! ## Checks -/

/-- Under a factory meeting `ExplorerFactoryOK`, a check command `cmd` (the command
    `kind.checkCmd`) whose condition mentions no symbol and is typed and annotated at the store's
    values (`ExprOK`) steps, from an
    explorer environment whose store is tracked with `M`'s factory, either to a stop or, keeping
    the store, to the path state with one obligation recorded: of the check's kind, label,
    metadata, path condition and definitions, whose condition is `SortedIn` the model and evaluates
    under `V` exactly as the reference evaluator evaluates the check's condition in the store the
    environment stands for. -/
private theorem check_tracks {c : ExploreCfg} {M : ModeledFactory CoreLParams} {n : Nat}
    {V : ValStore CoreLParams} (fuel : Nat) (env : @IEnv Expression (symLang c))
    (kind : OblKind) (l : String) (e : Expression.Expr) (md : MetaData Expression)
    (st : PathState) (hF : ExplorerFactoryOK M.factory)
    (hσ : StoreOK M c.pre n V
      (@IStore.get Expression (symLang c) _ (@IEnv.store _ (symLang c) env)))
    (hfac : @IEnv.factory _ (symLang c) env = M.factory) (hns : exprNoSym c.pre e = true)
    (he : ExprOK M
      (absStoreV M V (@IStore.get Expression (symLang c) _ (@IEnv.store _ (symLang c) env))) e)
    (cmd : Cmd Expression) (hcmd : cmd = kind.checkCmd l e md) :
    ∃ o ∈ stepBase c fuel env cmd c st,
      (∃ ob, o = (.ok (@IEnv.store _ (symLang c) env), { st with segment := ob :: st.segment }) ∧
        ob.kind = kind ∧ ob.label = l ∧ ob.md = md ∧ ob.pc = st.pc ∧ ob.defs = st.defs ∧
        ob.cond.denoteEval M V = e.denoteEval M
          (absStoreV M V (@IStore.get Expression (symLang c) _ (@IEnv.store _ (symLang c) env))) ∧
        SortedIn V ob.cond) ∨
      ∃ r, o.1 = .stop r := by
  letI := symLang c
  generalize hσdef : env.store.get = σ at hσ he
  have hb : env.factory = M.factory := hfac
  cases hsym : symEval c M.factory env.store.get e with
  | none =>
    refine ⟨(.stop (.interrupted (symEvalFailure c.pre env.store.get e)), st), ?_, Or.inr ⟨_, rfl⟩⟩
    subst hcmd; cases kind <;>
      simp [OblKind.checkCmd, stepBase, stepBaseCmdStore, Cmd.rEmittedEvents, List.forM_cons,
        List.forM_nil, bind, pure, evalCond, record, hb, hsym, InterpEffects.emit, detAssigned]
  | some t =>
    refine ⟨_, ?_, Or.inl ⟨Obl.mk kind l st.pc t md st.defs st.choices st.merged
      (if !c.recordVarsAt then [] else st.types.keys.filterMap fun x => match env.store.get x with
        | some (.read _ s _) => if isSymName c.pre s then some (x, s) else none
        | _ => none), rfl, rfl, rfl,
      rfl, rfl, rfl, ?_, ?_⟩⟩
    · subst hcmd; cases kind <;>
        simp [OblKind.checkCmd, stepBase, stepBaseCmdStore, Cmd.rEmittedEvents, List.forM_cons,
          List.forM_nil, bind, pure, evalCond, record, hb, hsym, InterpEffects.emit,
          detAssigned] <;>
        rfl
    · rw [hσdef] at hsym
      exact symEval_tracks_ok hF hσ hns he hsym
    · rw [hσdef] at hsym
      exact symEval_sortedIn hF hσ hns he hsym

/-- Under a factory meeting `ExplorerFactoryOK`, an `assume` with label `l`, condition `e`
    (without symbols, typed and annotated at the store's values) and metadata `md`, from an
    explorer environment whose store is tracked with `M`'s factory, where the reference evaluator
    gives `e` the value `true` in the store the environment stands for, steps from a path state
    whose path condition holds under `V`, whose memo is sound and whose definitions hold under
    `V`, either to a stop or, keeping the store and changing only the path condition, to a path
    state whose path condition holds under `V`. -/
private theorem assume_tracks {c : ExploreCfg} {M : ModeledFactory CoreLParams} {n : Nat}
    {V : ValStore CoreLParams} (fuel : Nat) (env : @IEnv Expression (symLang c))
    (l : String) (e : Expression.Expr) (md : MetaData Expression)
    (st : PathState) (hF : ExplorerFactoryOK M.factory)
    (hσ : StoreOK M c.pre n V
      (@IStore.get Expression (symLang c) _ (@IEnv.store _ (symLang c) env)))
    (hfac : @IEnv.factory _ (symLang c) env = M.factory) (hns : exprNoSym c.pre e = true)
    (he : ExprOK M
      (absStoreV M V (@IStore.get Expression (symLang c) _ (@IEnv.store _ (symLang c) env))) e)
    (hev : e.denoteEval M
      (absStoreV M V (@IStore.get Expression (symLang c) _ (@IEnv.store _ (symLang c) env))) =
        some (SemValue.ofBool M.model.tcInterp true))
    (hpc : PCHolds (DenTrue M V) st) (hm : MemoSound st.memo st.defs)
    (hdefs : DefsTrue M V st.defs) (hwf : PathWF V st) :
    ∃ o ∈ stepBase c fuel env (.assume l e md) c st,
      (o.1 = .ok (@IEnv.store _ (symLang c) env) ∧ o.2 = { st with pc := o.2.pc } ∧
        PCHolds (DenTrue M V) o.2 ∧ ∀ p ∈ o.2.pc, SortedIn V p.2.1) ∨ ∃ r, o.1 = .stop r := by
  letI := symLang c
  generalize hσdef : env.store.get = σ at hσ he hev
  have hb : env.factory = M.factory := hfac
  cases hsym : symEval c M.factory env.store.get e with
  | none =>
    refine ⟨(.stop (.interrupted (symEvalFailure c.pre env.store.get e)), st), ?_, Or.inr ⟨_, rfl⟩⟩
    simp [stepBase, stepBaseCmdStore, Cmd.rEmittedEvents, List.forM_cons, List.forM_nil, bind,
      pure, evalCond, hb, hsym, InterpEffects.emit, detAssigned]
  | some t =>
    have ht : DenTrue M V (st.memo.rewrite t) := by
      rw [hσdef] at hsym
      exact (denoteEval_rewrite hm hdefs hwf
        (symEval_annGround hF hσ.2.2.2 (storeOK_ops hσ) he.1 he.2.1 hsym)).trans
        ((symEval_tracks_ok hF hσ hns he hsym).trans hev)
    by_cases hkeep : ((LExpr.isTrue _ (st.memo.rewrite t) && !isAbstractionMarker l) ||
        st.pc.any (fun (l', d, _) => l' == l && d.beqIgnoringMetadata (st.memo.rewrite t))) = true
    · refine ⟨(.ok env.store, st), ?_, Or.inl ⟨rfl, rfl, hpc, hwf.2.2⟩⟩
      simp [stepBase, stepBaseCmdStore, Cmd.rEmittedEvents, List.forM_cons, List.forM_nil,
        bind, pure, InterpEffects.emit, evalCond, hb, hsym, assumeCond, hkeep, detAssigned]
    · refine ⟨(.ok env.store, { st with pc := (l, st.memo.rewrite t, md) :: st.pc }), ?_,
        Or.inl ⟨rfl, rfl, ?_, ?_⟩⟩
      · simp only [Bool.not_eq_true] at hkeep
        simp [stepBase, stepBaseCmdStore, Cmd.rEmittedEvents, List.forM_cons,
          List.forM_nil, bind, pure, InterpEffects.emit, evalCond, hb, hsym, assumeCond, hkeep,
          detAssigned]
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ht
        · exact hpc p hp
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · rw [hσdef] at hsym
          exact Replaced.sortedIn hwf.1 (Memo.rewrite_replaced hm t)
            (symEval_sortedIn hF hσ hns he hsym)
        · exact hwf.2.2 p hp

/-- Under a factory meeting `ExplorerFactoryOK`, an `assert` with label `l`, condition `e`
    (without symbols, typed and annotated at the store's values) and metadata `md`, from an
    explorer environment whose store is tracked with `M`'s factory, where the reference evaluator
    gives `e` the value `true` in the store the environment stands for, steps from a path state
    whose path condition holds under `V`, whose memo is sound and whose definitions hold under
    `V`, either to a stop or, keeping the store, to a path state with one obligation recorded (as
    `check_tracks` records it) and otherwise only the path condition changed, which holds under
    `V`: the assertion is checked, then assumed. -/
private theorem assert_tracks {c : ExploreCfg} {M : ModeledFactory CoreLParams} {n : Nat}
    {V : ValStore CoreLParams} (fuel : Nat) (env : @IEnv Expression (symLang c))
    (l : String) (e : Expression.Expr) (md : MetaData Expression)
    (st : PathState) (hF : ExplorerFactoryOK M.factory)
    (hσ : StoreOK M c.pre n V
      (@IStore.get Expression (symLang c) _ (@IEnv.store _ (symLang c) env)))
    (hfac : @IEnv.factory _ (symLang c) env = M.factory) (hns : exprNoSym c.pre e = true)
    (he : ExprOK M
      (absStoreV M V (@IStore.get Expression (symLang c) _ (@IEnv.store _ (symLang c) env))) e)
    (hev : e.denoteEval M
      (absStoreV M V (@IStore.get Expression (symLang c) _ (@IEnv.store _ (symLang c) env))) =
        some (SemValue.ofBool M.model.tcInterp true))
    (hpc : PCHolds (DenTrue M V) st) (hm : MemoSound st.memo st.defs)
    (hdefs : DefsTrue M V st.defs) (hwf : PathWF V st) :
    ∃ o ∈ stepBase c fuel env (.assert l e md) c st,
      (∃ ob, o.1 = .ok (@IEnv.store _ (symLang c) env) ∧
        o.2 = { st with segment := ob :: st.segment, pc := o.2.pc } ∧
        ob.kind = .assert ∧ ob.label = l ∧ ob.md = md ∧ ob.pc = st.pc ∧ ob.defs = st.defs ∧
        ob.cond.denoteEval M V = e.denoteEval M
          (absStoreV M V (@IStore.get Expression (symLang c) _ (@IEnv.store _ (symLang c) env))) ∧
        SortedIn V ob.cond ∧ PCHolds (DenTrue M V) o.2 ∧ ∀ p ∈ o.2.pc, SortedIn V p.2.1) ∨
      ∃ r, o.1 = .stop r := by
  letI := symLang c
  generalize hσdef : env.store.get = σ at hσ he hev
  have hb : env.factory = M.factory := hfac
  cases hsym : symEval c M.factory env.store.get e with
  | none =>
    refine ⟨(.stop (.interrupted (symEvalFailure c.pre env.store.get e)), st), ?_, Or.inr ⟨_, rfl⟩⟩
    simp [stepBase, stepBaseCmdStore, Cmd.rEmittedEvents, List.forM_cons, List.forM_nil, bind,
      pure, evalCond, hb, hsym, InterpEffects.emit, detAssigned]
  | some t =>
    have hsym' := hsym
    rw [hσdef] at hsym'
    have ht : DenTrue M V (st.memo.rewrite t) :=
      (denoteEval_rewrite hm hdefs hwf
        (symEval_annGround hF hσ.2.2.2 (storeOK_ops hσ) he.1 he.2.1 hsym')).trans
        ((symEval_tracks_ok hF hσ hns he hsym').trans hev)
    have hcond := symEval_tracks_ok hF hσ hns he hsym'
    have hsrt := symEval_sortedIn hF hσ hns he hsym'
    let ob : Obl := Obl.mk .assert l st.pc t md st.defs st.choices st.merged
      (if !c.recordVarsAt then [] else st.types.keys.filterMap fun x => match env.store.get x with
        | some (.read _ s _) => if isSymName c.pre s then some (x, s) else none
        | _ => none)
    by_cases hkeep : ((LExpr.isTrue _ (st.memo.rewrite t) && !isAbstractionMarker l) ||
        st.pc.any (fun (l', d, _) => l' == l && d.beqIgnoringMetadata (st.memo.rewrite t))) = true
    · refine ⟨(.ok env.store, { st with segment := ob :: st.segment }), ?_,
        Or.inl ⟨ob, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcond, hsrt, hpc, hwf.2.2⟩⟩
      simp [stepBase, stepBaseCmdStore, Cmd.rEmittedEvents, List.forM_cons, List.forM_nil,
        bind, pure, InterpEffects.emit, evalCond, record, hb, hsym, assumeCond, hkeep,
        detAssigned, ob] <;> rfl
    · refine ⟨(.ok env.store,
          { st with segment := ob :: st.segment, pc := (l, st.memo.rewrite t, md) :: st.pc }), ?_,
        Or.inl ⟨ob, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcond, hsrt, ?_, ?_⟩⟩
      · simp only [Bool.not_eq_true] at hkeep
        simp [stepBase, stepBaseCmdStore, Cmd.rEmittedEvents, List.forM_cons,
          List.forM_nil, bind, pure, InterpEffects.emit, evalCond, record, hb, hsym, assumeCond,
          hkeep, detAssigned, ob] <;> rfl
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ht
        · exact hpc p hp
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact Replaced.sortedIn hwf.1 (Memo.rewrite_replaced hm t) hsrt
        · exact hwf.2.2 p hp

/-! ## Assignments -/

/-- Binding the program variable `x` to `symEval`'s result `t` for an expression `e` without
    symbols, typed and annotated at the store's values (`ExprOK`), on a tracked store
    (`StoreOK`), under a factory meeting `ExplorerFactoryOK`: the store stays
    tracked, and stands for the semantic store with `x` bound to the reference value of `e`. -/
private theorem assign_tracks {M : ModeledFactory CoreLParams} {cfg : ExploreCfg} {n : Nat}
    {σ : RStore Expression} {V : ValStore CoreLParams} {x : CoreIdent} {e t : Expression.Expr}
    {v : SemValue} (hF : ExplorerFactoryOK M.factory) (hσ : StoreOK M cfg.pre n V σ)
    (hns : exprNoSym cfg.pre e = true) (he : ExprOK M (absStoreV M V σ) e)
    (hsym : symEval cfg M.factory σ e = some t) (hx : isSymName cfg.pre x = false)
    (hev : e.denoteEval M (absStoreV M V σ) = some v) :
    StoreOK M cfg.pre n V (RStore.update σ x t) ∧
      absStoreV M V (RStore.update σ x t) =
        fun y => if y = x then some v else absStoreV M V σ y := by
  have hFS : Lambda.FactoryG.EvalSoundWFS M.factory := hF.sound
  have htv : t.denoteEval M V = some v := (symEval_tracks_ok hF hσ hns he hsym).trans hev
  have htb : SymsBelow cfg.pre n t :=
    symEval_symsBelow hFS.wf.choose_spec.factoryWF hσ.1 hns hsym
  refine ⟨⟨fun y u hy => ?_, fun y u hy => ?_, storeTypedV_update hF hσ hns he hsym hx,
    storeAnnGround_update hσ.2.2.2
      (symEval_annGround hF hσ.2.2.2 (storeOK_ops hσ) he.1 he.2.1 hsym)⟩, ?_⟩
  · by_cases hyx : y = x
    · subst hyx
      simp only [RStore.update, ↓reduceIte, Option.some.injEq] at hy
      subst hy
      exact ⟨hx, htb⟩
    · simp only [RStore.update, hyx, ↓reduceIte] at hy
      exact hσ.1 y u hy
  · by_cases hyx : y = x
    · subst hyx
      simp only [RStore.update, ↓reduceIte, Option.some.injEq] at hy
      subst hy
      exact ⟨v, htv⟩
    · simp only [RStore.update, hyx, ↓reduceIte] at hy
      exact hσ.2.1 y u hy
  · funext y
    by_cases hyx : y = x
    · subst hyx; simp [absStoreV, RStore.update, htv]
    · simp [absStoreV, RStore.update, hyx]

/-- Binding the program variable `x` to the fresh `k`-th symbol of a ground type `mty`, on a
    store tracked at a counter `n ≤ k` (`StoreOK`), with the model extended at the symbol by a
    value `v` of `M` of sort `mty`: the store is tracked at the counter `k + 1` under the extended
    model, and stands for the semantic store with `x` bound to `v`. -/
private theorem havoc_tracks {M : ModeledFactory CoreLParams} {pre : String} {n k : Nat}
    {name : String} {σ : RStore Expression} {V : ValStore CoreLParams} {x : CoreIdent}
    {mty : LMonoTy} {v : SemValue} (hσ : StoreOK M pre n V σ) (hk : n ≤ k)
    (hx : isSymName pre x = false) (hvtc : v.tc = M.model.tcInterp)
    (hvs : v.sort.toMonoTy = mty) :
    StoreOK M pre (k + 1) (extendV V (symIdent pre k name) v)
        (RStore.update σ x (mkSym pre k mty name)) ∧
      absStoreV M (extendV V (symIdent pre k name) v) (RStore.update σ x (mkSym pre k mty name)) =
        fun y => if y = x then some v else absStoreV M V σ y := by
  have hagree := extendV_agree (V := V) (v := v) (name := name) (pre := pre) hk
  have hden : (mkSym pre k mty name).denoteEval M (extendV V (symIdent pre k name) v) =
      some v := by
    rw [mkSym_eq]
    exact LExpr.denoteEval_fvar (T := CoreLParams) (by simp [extendV]) hvtc
  have hsymb : SymsBelow pre (k + 1) (mkSym pre k mty name) := by
    rw [mkSym_eq]
    intro p hp
    simp only [LExpr.freeVars, LocShape.toVar?_identifier, Option.toList_some, List.map_cons,
      List.map_nil, LocShape.children_identifier, List.attach_nil, List.flatMap_nil,
      List.append_nil, List.mem_singleton] at hp
    subst hp
    exact ⟨k, by omega, name, rfl⟩
  refine ⟨⟨fun y u hy => ?_, fun y u hy => ?_, storeTypedV_havoc hσ hk hx hvtc hvs,
    storeAnnGround_update hσ.2.2.2 (by rw [mkSym_eq]; trivial)⟩, ?_⟩
  · by_cases hyx : y = x
    · subst hyx
      simp only [RStore.update, ↓reduceIte, Option.some.injEq] at hy
      subst hy
      exact ⟨hx, hsymb⟩
    · simp only [RStore.update, hyx, ↓reduceIte] at hy
      exact ⟨(hσ.1 y u hy).1, (hσ.1 y u hy).2.mono (by omega)⟩
  · by_cases hyx : y = x
    · subst hyx
      simp only [RStore.update, ↓reduceIte, Option.some.injEq] at hy
      subst hy
      exact ⟨v, hden⟩
    · simp only [RStore.update, hyx, ↓reduceIte] at hy
      rw [denoteEval_agree_below (hσ.1 y u hy).2 hagree]
      exact hσ.2.1 y u hy
  · funext y
    by_cases hyx : y = x
    · subst hyx; simp [absStoreV, RStore.update, hden]
    · simp only [hyx, ↓reduceIte]
      rw [← absStoreV_agree hσ.1 hagree]
      simp [absStoreV, RStore.update, hyx]

/-! ## Naming an assigned value -/

/-- After the program variable `x` is bound in a tracked store `σ` (`StoreOK` at the path's
    counter) to a term `t` with value `w` under `V`, naming it (`nameValue`), from a path state
    whose path condition and definitions hold under `V` (`PCTrue`, `DefsTrue`, `DefsWF`), whose
    data is below its counter (`PathBelow`), and whose declared type of `x`, if any, is `w`'s sort,
    gives a term `t'` and a model `V'` that agrees with `V` below the counter and binds only
    symbols below the new counter, such that the store with `x` bound to `t'` is tracked under
    `V'` and stands for the same semantic store, and the new path state's path condition and
    definitions hold under `V'`. The step keeps the path condition, the obligations and the
    types, and never lowers the counter. -/
private theorem nameAssign_tracks {M : ModeledFactory CoreLParams} {c : ExploreCfg}
    {σ : RStore Expression} {V : ValStore CoreLParams} {x : CoreIdent} {t : Expression.Expr}
    {w : SemValue} {st : PathState} (hσ : StoreOK M c.pre st.next V σ) (hxt : σ x = some t)
    (hxs : isSymName c.pre x = false) (hw : t.denoteEval M V = some w)
    (htypes : ∀ ty, st.types[x]? = some ty → w.sort.toMonoTy = ty)
    (hV : VBelow M c.pre st.next V) (hpc : PCTrue M V st.pc) (hdefs : DefsTrue M V st.defs)
    (hwf : PathWF V st) (hb : PathBelow c.pre st.next st) :
    ∀ o ∈ nameValue x t c st, ∃ t' V', o.1 = .ok t' ∧
      (∀ y, SymBelow c.pre st.next y → V' y = V y) ∧ VBelow M c.pre o.2.next V' ∧
      StoreOK M c.pre o.2.next V' (RStore.update σ x t') ∧
      absStoreV M V' (RStore.update σ x t') = absStoreV M V σ ∧
      PCTrue M V' o.2.pc ∧ DefsTrue M V' o.2.defs ∧ PathWF V' o.2 ∧
      st.next ≤ o.2.next ∧ o.2.pc = st.pc ∧ o.2.segment = st.segment ∧ o.2.types = st.types := by
  intro o ho
  have hupd : ∀ u, σ x = some u → RStore.update σ x u = σ := fun u hu => by
    funext y; by_cases hyx : y = x
    · subst hyx; simp [RStore.update, hu]
    · simp [RStore.update, hyx]
  rcases nameValue_spec x t c st with hn | ⟨ty, t', -, hf, hn⟩ | ⟨ty, hty, -, hn⟩ <;>
    rw [hn] at ho <;> simp only [List.mem_singleton] at ho <;> subst ho
  · -- The value is kept.
    refine ⟨t, V, rfl, fun _ _ => rfl, hV, ?_, ?_, hpc, hdefs, hwf, Nat.le_refl _, rfl, rfl, rfl⟩
    · rw [hupd t hxt]; exact hσ
    · rw [hupd t hxt]
  · -- The memo gives the symbol of an earlier definition of an equal value.
    obtain ⟨v', i, hi, hbeq⟩ := hb.memo.find? hf
    obtain ⟨w0, hw1, hw2⟩ := hdefs _ hi
    have hw0 : w0 = w := by
      rw [denoteEval_of_beqIgnoringMetadata hbeq, hw] at hw1
      exact (Option.some.inj hw1).symm
    subst hw0
    obtain ⟨m, y, s, hsym, w', hVy, hsort⟩ := hwf.1 _ hi
    simp only at hsym
    subst hsym
    have hVw : w' = w0 := by
      have := LExpr.denoteEval_fvar (T := CoreLParams) (m := m) (ty := some s) (M := M) hVy
        (hV y w' hVy).2
      rw [this] at hw2
      exact Option.some.inj hw2
    subst hVw
    have hyb : SymBelow c.pre st.next y := (hV y w' hVy).1
    have hyx : y ≠ x := fun h => by rw [← h, hyb.isSymName] at hxs; cases hxs
    obtain ⟨hbel, hden, ⟨hEnvWF, hΓ⟩, hag⟩ := hσ
    have hfresh : ∀ z u, σ z = some u → z ≠ x → x ∉ LExpr.LExpr.getVars u := fun z u hz _ hxu => by
      have := (symBelow_of_getVars (hbel z u hz).2 hxu).isSymName
      rw [hxs] at this; cases this
    have hann : fvars_annotated_by (hEnvWF.typed.tyMap.insert x s) (LExpr.read m y (some s)) := by
      intro ty' hty'
      rw [Map.find?_insert_ne _ _ _ _ hyx] at hty'
      have := hΓ y w' (by simp [mixStore, hyb.isSymName, hVy])
      rw [this] at hty'
      exact hsort.symm.trans (Option.some.inj hty')
    have habs : absStoreV M V (RStore.update σ x (LExpr.read m y (some s))) = absStoreV M V σ := by
      funext z; by_cases hzx : z = x
      · subst hzx
        simp only [absStoreV, RStore.update, ↓reduceIte, Option.bind_some, hxt]
        rw [hw2, hw]
      · simp [absStoreV, RStore.update, hzx]
    refine ⟨_, V, rfl, fun _ _ => rfl, hV, ⟨fun z u hz => ?_, fun z u hz => ?_,
      ⟨stepWF_update hEnvWF x _ s
        (.read (by intro c hc; simp [Lambda.LocShape.children_identifier] at hc))
        (by simp [LExpr.lcAt]) trivial hann hfresh, fun z w2 hz => ?_⟩,
      storeAnnGround_update hag trivial⟩, habs,
      hpc, hdefs, hwf, Nat.le_refl _, rfl, rfl, rfl⟩
    · by_cases hzx : z = x
      · subst hzx
        simp only [RStore.update, ↓reduceIte, Option.some.injEq] at hz
        subst hz
        refine ⟨hxs, fun p hp => ?_⟩
        simp only [LExpr.freeVars, LocShape.toVar?_identifier, Option.toList_some, List.map_cons,
          List.map_nil, LocShape.children_identifier, List.attach_nil, List.flatMap_nil,
          List.append_nil, List.mem_singleton] at hp
        subst hp; exact hyb
      · simp only [RStore.update, hzx, ↓reduceIte] at hz; exact hbel z u hz
    · by_cases hzx : z = x
      · subst hzx
        simp only [RStore.update, ↓reduceIte, Option.some.injEq] at hz
        subst hz; exact ⟨_, hw2⟩
      · simp only [RStore.update, hzx, ↓reduceIte] at hz; exact hden z u hz
    · show Map.find? (hEnvWF.typed.tyMap.insert x s) z = _
      rw [habs] at hz
      by_cases hzx : z = x
      · subst hzx
        rw [Map.find?_insert_self]
        simp only [mixStore, hxs, Bool.false_eq_true, ↓reduceIte, absStoreV, hxt,
          Option.bind_some, hw, Option.some.injEq] at hz
        subst hz; rw [hsort]
      · rw [Map.find?_insert_ne _ _ _ _ hzx]; exact hΓ z w2 hz
  · -- A fresh symbol for the value, defined as it.
    have hagree := extendV_agree (V := V) (v := w) (name := x.name) (pre := c.pre)
      (Nat.le_refl st.next)
    obtain ⟨hok, habs⟩ := havoc_tracks (name := x.name) hσ (Nat.le_refl _) hxs
      (LExpr.denoteEval_tc hw) (htypes ty hty)
    have hden_sym : (mkSym c.pre st.next ty x.name).denoteEval M
        (extendV V (symIdent c.pre st.next x.name) w) = some w := by
      rw [mkSym_eq]
      exact LExpr.denoteEval_fvar (T := CoreLParams) (by simp [extendV]) (LExpr.denoteEval_tc hw)
    refine ⟨_, extendV V (symIdent c.pre st.next x.name) w, rfl, hagree, ?_, hok, ?_,
      fun p hp => ?_, fun d hd => ?_, ⟨fun d hd => ?_, fun d hd => ?_, fun p hp => ?_⟩,
      Nat.le_succ _, rfl, rfl, rfl⟩
    · intro y w' hy
      by_cases hys : y = symIdent c.pre st.next x.name
      · subst hys
        simp only [extendV, ↓reduceIte, Option.some.injEq] at hy
        subst hy
        exact ⟨⟨st.next, Nat.lt_succ_self _, x.name, rfl⟩, LExpr.denoteEval_tc hw⟩
      · simp only [extendV, hys, ↓reduceIte] at hy
        exact ⟨(hV y w' hy).1.mono (Nat.le_succ _), (hV y w' hy).2⟩
    · rw [habs]
      funext y; by_cases hyx : y = x
      · subst hyx; simp [absStoreV, hxt, hw]
      · simp [hyx]
    · rw [denoteEval_agree_below (hb.pc p hp) hagree]; exact hpc p hp
    · rcases List.mem_cons.mp hd with rfl | hd
      · refine ⟨w, ?_, hden_sym⟩
        rw [denoteEval_agree_below ((hσ.1 x t hxt).2) hagree]; exact hw
      · obtain ⟨w', h1, h2⟩ := hdefs d hd
        exact ⟨w', (denoteEval_agree_below (hb.defs d hd).2 hagree).trans h1,
          (denoteEval_agree_below (hb.defs d hd).1 hagree).trans h2⟩
    · rcases List.mem_cons.mp hd with rfl | hd
      · exact ⟨symExecLoc, _, ty, mkSym_eq _ _ _ _, w, by simp [extendV], htypes ty hty⟩
      · obtain ⟨m, y, s, hsym, w', hVy, hsort⟩ := hwf.1 d hd
        have hyb : SymBelow c.pre st.next y := (hV y w' hVy).1
        exact ⟨m, y, s, hsym, w', (hagree y hyb).trans hVy, hsort⟩
    · rcases List.mem_cons.mp hd with rfl | hd
      · exact (storeOK_sortedIn hσ hxt).agree (hσ.1 x t hxt).2 hagree
      · exact (hwf.2.1 d hd).agree (hb.defs d hd).2 hagree
    · exact (hwf.2.2 p hp).agree (hb.pc p hp) hagree

/-! ## Deterministic initialization -/

/-- An outcome of the first computation of a bind, `ok` with `a`, followed by an outcome of the
    continuation at `a`, is an outcome of the bind. -/
private theorem mem_bind_ok {α β : Type} {x : ForkM α} {f : α → ForkM β} {cfg : ExploreCfg}
    {st st₁ : PathState} {a : α} {o : Out β × PathState} (h₁ : (.ok a, st₁) ∈ x cfg st)
    (h₂ : o ∈ f a cfg st₁) : o ∈ (x >>= f) cfg st :=
  List.mem_flatMap.2 ⟨(.ok a, st₁), h₁, h₂⟩

/-- A stop of the first computation of a bind is a stop of the bind. -/
private theorem mem_bind_stop {α β : Type} {x : ForkM α} {f : α → ForkM β} {cfg : ExploreCfg}
    {st st₁ : PathState} {r : StopReason} (h₁ : (.stop r, st₁) ∈ x cfg st) :
    ((.stop r, st₁) : Out β × PathState) ∈ (x >>= f) cfg st :=
  List.mem_flatMap.2 ⟨(.stop r, st₁), h₁, List.mem_singleton_self _⟩

/-- Under a factory meeting `ExplorerFactoryOK`, for `x` not a symbol and `e`
    without symbols, typed and annotated at the store's values: `var x := e` from an explorer
    environment whose store is tracked (`StoreOK` at the path's
    counter) with `M`'s factory, where the reference initializes `x` to the value `v` of `e` (`x`
    unbound in the store the environment stands for), from a path state whose path condition and
    definitions hold under `V`, whose data is below its counter, and whose declared type of `x`,
    if any, is `v`'s sort: some outcome stops, or binds `x` in a store tracked under a model `V'`
    that agrees with `V` below the counter, standing for the reference store with `x` bound to
    `v`, with the path condition and definitions true under `V'`; the step keeps the path
    condition, the obligations and the types, and never lowers the counter. -/
private theorem initDet_tracks {c : ExploreCfg} {M : ModeledFactory CoreLParams}
    {V : ValStore CoreLParams} (fuel : Nat) (env : @IEnv Expression (symLang c))
    (x : CoreIdent) (ty : Expression.Ty) (e : Expression.Expr) (md : MetaData Expression)
    (st : PathState) (v : SemValue) (hF : ExplorerFactoryOK M.factory)
    (hσ : StoreOK M c.pre st.next V
      (@IStore.get Expression (symLang c) _ (@IEnv.store _ (symLang c) env)))
    (hfac : @IEnv.factory _ (symLang c) env = M.factory) (hxs : isSymName c.pre x = false)
    (hns : exprNoSym c.pre e = true)
    (he : ExprOK M
      (absStoreV M V (@IStore.get Expression (symLang c) _ (@IEnv.store _ (symLang c) env))) e)
    (hnone : absStoreV M V
      (@IStore.get Expression (symLang c) _ (@IEnv.store _ (symLang c) env)) x = none)
    (hev : e.denoteEval M
      (absStoreV M V (@IStore.get Expression (symLang c) _ (@IEnv.store _ (symLang c) env))) =
        some v)
    (htypes : ∀ ty', st.types[x]? = some ty' → v.sort.toMonoTy = ty')
    (hV : VBelow M c.pre st.next V) (hpc : PCTrue M V st.pc) (hdefs : DefsTrue M V st.defs)
    (hwf : PathWF V st) (hb : PathBelow c.pre st.next st) :
    ∃ o ∈ stepBase c fuel env (.init x ty (.det e) md) c st,
      (∃ s' V', o.1 = .ok s' ∧
        (∀ y, SymBelow c.pre st.next y → V' y = V y) ∧ VBelow M c.pre o.2.next V' ∧
        StoreOK M c.pre o.2.next V' (@IStore.get Expression (symLang c) _ s') ∧
        absStoreV M V' (@IStore.get Expression (symLang c) _ s') = (fun y => if y = x then some v
          else absStoreV M V
            (@IStore.get Expression (symLang c) _ (@IEnv.store _ (symLang c) env)) y) ∧
        PCTrue M V' o.2.pc ∧ DefsTrue M V' o.2.defs ∧ PathWF V' o.2 ∧
        st.next ≤ o.2.next ∧ o.2.pc = st.pc ∧ o.2.segment = st.segment ∧
          o.2.types = st.types) ∨
      ∃ r, o.1 = .stop r := by
  letI := symLang c
  generalize hσdef : env.store.get = σ at hσ he hnone hev
  have hb' : env.factory = M.factory := hfac
  have hσx : σ x = none := by
    cases h : σ x with
    | none => rfl
    | some u =>
      obtain ⟨w, hw⟩ := hσ.2.1 x u h
      simp [absStoreV, h, hw] at hnone
  cases hsym : symEval c M.factory σ e with
  | none =>
    refine ⟨(.stop .expressionDidNotEvaluate, st), ?_, Or.inr ⟨_, rfl⟩⟩
    refine mem_bind_stop ?_
    simp [stepBaseCmdStore, InterpLang.boundedEval, hb', hσdef, hsym, hσx, throw]
  | some t =>
    obtain ⟨hok1, habs1⟩ := assign_tracks hF hσ hns he hsym hxs hev
    have hw : t.denoteEval M V = some v := (symEval_tracks_ok hF hσ hns he hsym).trans hev
    obtain ⟨o, ho⟩ : ∃ o, o ∈ nameValue x t c st := by
      rcases nameValue_spec x t c st with hn | ⟨_, _, -, -, hn⟩ | ⟨_, -, -, hn⟩ <;>
        exact ⟨_, by rw [hn]; exact List.mem_singleton_self _⟩
    obtain ⟨t', V', hot, hag, hVb, hok, habs, hpc', hdefs', hwf', hle, hpc'', hseg, hty⟩ :=
      nameAssign_tracks (x := x) hok1 (by simp [RStore.update]) hxs hw htypes hV hpc hdefs hwf
        hb o ho
    refine ⟨(.ok ((env.store.update x t).update x t'), o.2), ?_, Or.inl ⟨_, V', rfl, hag, hVb,
      ?_, ?_, hpc', hdefs', hwf', hle, hpc'', hseg, hty⟩⟩
    · refine mem_bind_ok (a := env.store.update x t) (st₁ := st) ?_ ?_
      · have hops : (InterpLang.ops (P := Expression)).isValue M.factory t = true ∧
            (InterpLang.ops (P := Expression)).hasType M.factory t ty = true := ⟨rfl, rfl⟩
        simp only [stepBaseCmdStore, InterpMeter.evalE_unmetered, hσdef, hσx, Option.isSome_none,
          Bool.false_eq_true, ↓reduceIte, InterpLang.boundedEval, hb', hsym, hops, Bool.and_self]
        exact List.mem_singleton_self _
      · simp only [detAssigned, IStore.get_update, RStore.update, ↓reduceIte]
        exact mem_bind_ok (a := t') (st₁ := o.2) (by rw [← hot]; exact ho)
          (List.mem_singleton_self _)
    · rw [IStore.get_update, IStore.get_update, hσdef]
      exact hok
    · rw [IStore.get_update, IStore.get_update, hσdef, habs, habs1]

/-- Under a factory meeting `ExplorerFactoryOK`, for `x` not a symbol and `e`
    without symbols, typed and annotated at the store's values: `x := e` (`set`) from an explorer
    environment whose store is tracked (`StoreOK` at the path's
    counter) with `M`'s factory, where the reference assigns `x` the value `v` of `e` (`x` bound
    in the store the environment stands for), from a path state whose path condition and
    definitions hold under `V`, whose data is below its counter, and whose declared type of `x`,
    if any, is `v`'s sort: some outcome stops, or binds `x` in a store tracked under a model `V'`
    that agrees with `V` below the counter, standing for the reference store with `x` bound to
    `v`, with the path condition and definitions true under `V'`; the step keeps the path
    condition, the obligations and the types, and never lowers the counter. -/
private theorem setDet_tracks {c : ExploreCfg} {M : ModeledFactory CoreLParams}
    {V : ValStore CoreLParams} (fuel : Nat) (env : @IEnv Expression (symLang c))
    (x : CoreIdent) (e : Expression.Expr) (md : MetaData Expression)
    (st : PathState) (v : SemValue) (hF : ExplorerFactoryOK M.factory)
    (hσ : StoreOK M c.pre st.next V
      (@IStore.get Expression (symLang c) _ (@IEnv.store _ (symLang c) env)))
    (hfac : @IEnv.factory _ (symLang c) env = M.factory) (hxs : isSymName c.pre x = false)
    (hns : exprNoSym c.pre e = true)
    (he : ExprOK M
      (absStoreV M V (@IStore.get Expression (symLang c) _ (@IEnv.store _ (symLang c) env))) e)
    (hsome : (absStoreV M V
      (@IStore.get Expression (symLang c) _ (@IEnv.store _ (symLang c) env)) x).isSome)
    (hev : e.denoteEval M
      (absStoreV M V (@IStore.get Expression (symLang c) _ (@IEnv.store _ (symLang c) env))) =
        some v)
    (htypes : ∀ ty', st.types[x]? = some ty' → v.sort.toMonoTy = ty')
    (hV : VBelow M c.pre st.next V) (hpc : PCTrue M V st.pc) (hdefs : DefsTrue M V st.defs)
    (hwf : PathWF V st) (hb : PathBelow c.pre st.next st) :
    ∃ o ∈ stepBase c fuel env (.set x (.det e) md) c st,
      (∃ s' V', o.1 = .ok s' ∧
        (∀ y, SymBelow c.pre st.next y → V' y = V y) ∧ VBelow M c.pre o.2.next V' ∧
        StoreOK M c.pre o.2.next V' (@IStore.get Expression (symLang c) _ s') ∧
        absStoreV M V' (@IStore.get Expression (symLang c) _ s') = (fun y => if y = x then some v
          else absStoreV M V
            (@IStore.get Expression (symLang c) _ (@IEnv.store _ (symLang c) env)) y) ∧
        PCTrue M V' o.2.pc ∧ DefsTrue M V' o.2.defs ∧ PathWF V' o.2 ∧
        st.next ≤ o.2.next ∧ o.2.pc = st.pc ∧ o.2.segment = st.segment ∧
          o.2.types = st.types) ∨
      ∃ r, o.1 = .stop r := by
  letI := symLang c
  generalize hσdef : env.store.get = σ at hσ he hsome hev
  have hb' : env.factory = M.factory := hfac
  obtain ⟨u0, hσx⟩ : ∃ u0, σ x = some u0 := by
    cases h : σ x with
    | none => simp [absStoreV, h] at hsome
    | some u => exact ⟨u, rfl⟩
  cases hsym : symEval c M.factory σ e with
  | none =>
    refine ⟨(.stop .expressionDidNotEvaluate, st), ?_, Or.inr ⟨_, rfl⟩⟩
    refine mem_bind_stop ?_
    simp [stepBaseCmdStore, InterpLang.boundedEval, hb', hσdef, hsym, hσx, throw]
  | some t =>
    obtain ⟨hok1, habs1⟩ := assign_tracks hF hσ hns he hsym hxs hev
    have hw : t.denoteEval M V = some v := (symEval_tracks_ok hF hσ hns he hsym).trans hev
    obtain ⟨o, ho⟩ : ∃ o, o ∈ nameValue x t c st := by
      rcases nameValue_spec x t c st with hn | ⟨_, _, -, -, hn⟩ | ⟨_, -, -, hn⟩ <;>
        exact ⟨_, by rw [hn]; exact List.mem_singleton_self _⟩
    obtain ⟨t', V', hot, hag, hVb, hok, habs, hpc', hdefs', hwf', hle, hpc'', hseg, hty⟩ :=
      nameAssign_tracks (x := x) hok1 (by simp [RStore.update]) hxs hw htypes hV hpc hdefs hwf
        hb o ho
    refine ⟨(.ok ((env.store.update x t).update x t'), o.2), ?_, Or.inl ⟨_, V', rfl, hag, hVb,
      ?_, ?_, hpc', hdefs', hwf', hle, hpc'', hseg, hty⟩⟩
    · refine mem_bind_ok (a := env.store.update x t) (st₁ := st) ?_ ?_
      · have hops : (InterpLang.ops (P := Expression)).isValue M.factory t = true ∧
            (InterpLang.ops (P := Expression)).sameType M.factory u0 t = true := ⟨rfl, rfl⟩
        simp only [stepBaseCmdStore, InterpMeter.evalE_unmetered, hσdef, hσx,
          InterpLang.boundedEval, hb', hsym, hops, Bool.and_self, ↓reduceIte]
        exact List.mem_singleton_self _
      · simp only [detAssigned, IStore.get_update, RStore.update, ↓reduceIte]
        exact mem_bind_ok (a := t') (st₁ := o.2) (by rw [← hot]; exact ho)
          (List.mem_singleton_self _)
    · rw [IStore.get_update, IStore.get_update, hσdef]
      exact hok
    · rw [IStore.get_update, IStore.get_update, hσdef, habs, habs1]

/-- Agreement below a counter gives the same path condition, definitions and definition shapes,
    for a path state below the counter. -/
private theorem path_agree {M : ModeledFactory CoreLParams} {pre : String} {n : Nat}
    {V V' : ValStore CoreLParams} {st : PathState} (hb : PathBelow pre n st)
    (hV : VBelow M pre n V) (h : ∀ y, SymBelow pre n y → V' y = V y)
    (hpc : PCTrue M V st.pc) (hdefs : DefsTrue M V st.defs) (hwf : PathWF V st) :
    PCTrue M V' st.pc ∧ DefsTrue M V' st.defs ∧ PathWF V' st := by
  refine ⟨fun p hp => ?_, fun d hd => ?_, ⟨fun d hd => ?_, fun d hd => ?_, fun p hp => ?_⟩⟩
  · rw [denoteEval_agree_below (hb.pc p hp) h]; exact hpc p hp
  · obtain ⟨w', h1, h2⟩ := hdefs d hd
    exact ⟨w', (denoteEval_agree_below (hb.defs d hd).2 h).trans h1,
      (denoteEval_agree_below (hb.defs d hd).1 h).trans h2⟩
  · obtain ⟨m, y, s, hsym, w', hVy, hsort⟩ := hwf.1 d hd
    exact ⟨m, y, s, hsym, w', (h y (hV y w' hVy).1).trans hVy, hsort⟩
  · exact (hwf.2.1 d hd).agree (hb.defs d hd).2 h
  · exact (hwf.2.2 p hp).agree (hb.pc p hp) h

/-- `var x : ty := *` from an explorer environment whose store is tracked (`StoreOK` at the
    path's counter), where the reference initializes `x` (unbound in the store the environment
    stands for) to a value `v` of type `ty`, from a path state whose path condition and
    definitions hold under `V` and whose data is below its counter: some outcome stops, or binds
    `x` to the fresh symbol in a store tracked under `V` extended there by `v`, standing for the
    reference store with `x` bound to `v`, with the path condition and definitions true; the
    step keeps the path condition, the obligations and the types, and moves the counter on. -/
private theorem initNondet_tracks {c : ExploreCfg} {M : ModeledFactory CoreLParams}
    {V : ValStore CoreLParams} (fuel : Nat) (env : @IEnv Expression (symLang c))
    (x : CoreIdent) (ty : Expression.Ty) (md : MetaData Expression) (st : PathState)
    (v : SemValue)
    (hσ : StoreOK M c.pre st.next V
      (@IStore.get Expression (symLang c) _ (@IEnv.store _ (symLang c) env)))
    (hxs : isSymName c.pre x = false)
    (hnone : absStoreV M V
      (@IStore.get Expression (symLang c) _ (@IEnv.store _ (symLang c) env)) x = none)
    (hvty : HasVal.valueOfTy (P := Expression) M v ty)
    (hV : VBelow M c.pre st.next V) (hpc : PCTrue M V st.pc) (hdefs : DefsTrue M V st.defs)
    (hwf : PathWF V st) (hb : PathBelow c.pre st.next st) :
    ∃ o ∈ stepBase c fuel env (.init x ty .nondet md) c st,
      (∃ s' V', o.1 = .ok s' ∧
        (∀ y, SymBelow c.pre st.next y → V' y = V y) ∧ VBelow M c.pre o.2.next V' ∧
        StoreOK M c.pre o.2.next V' (@IStore.get Expression (symLang c) _ s') ∧
        absStoreV M V' (@IStore.get Expression (symLang c) _ s') = (fun y => if y = x then some v
          else absStoreV M V
            (@IStore.get Expression (symLang c) _ (@IEnv.store _ (symLang c) env)) y) ∧
        PCTrue M V' o.2.pc ∧ DefsTrue M V' o.2.defs ∧ PathWF V' o.2 ∧
        st.next ≤ o.2.next ∧ o.2.pc = st.pc ∧ o.2.segment = st.segment ∧
          o.2.types = st.types) ∨
      ∃ r, o.1 = .stop r := by
  letI := symLang c
  generalize hσdef : env.store.get = σ at hσ hnone
  obtain ⟨hvtc, hmty⟩ := hvty
  have hσx : σ x = none := by
    cases h : σ x with
    | none => rfl
    | some u =>
      obtain ⟨w, hw⟩ := hσ.2.1 x u h
      simp [absStoreV, h, hw] at hnone
  let mty := v.sort.toMonoTy
  have hagree := extendV_agree (V := V) (v := v) (name := x.name) (pre := c.pre)
    (Nat.le_refl st.next)
  obtain ⟨hok, habs⟩ := havoc_tracks (name := x.name) (mty := mty) hσ (Nat.le_refl _) hxs hvtc
    rfl
  obtain ⟨hpc', hdefs', hwf'⟩ := path_agree hb hV hagree hpc hdefs hwf
  refine ⟨(.ok (env.store.update x (mkSym c.pre st.next mty x.name)),
    { st with next := st.next + 1,
              choices := .sym (mkSym c.pre st.next mty x.name) :: st.choices }),
    ?_, Or.inl ⟨_, extendV V (symIdent c.pre st.next x.name) v, rfl, hagree, ?_, ?_, ?_, hpc',
      hdefs', hwf', Nat.le_succ _, rfl, rfl, rfl⟩⟩
  · simp [stepBase, stepBaseCmdStore, hσdef, hσx, InterpEffects.choose, hmty, havocName,
      detAssigned, bind, pure, mty]
  · intro y w' hy
    by_cases hys : y = symIdent c.pre st.next x.name
    · subst hys
      simp only [extendV, ↓reduceIte, Option.some.injEq] at hy
      subst hy
      exact ⟨⟨st.next, Nat.lt_succ_self _, x.name, rfl⟩, hvtc⟩
    · simp only [extendV, hys, ↓reduceIte] at hy
      exact ⟨(hV y w' hy).1.mono (Nat.le_succ _), (hV y w' hy).2⟩
  · rw [IStore.get_update, hσdef]; exact hok
  · rw [IStore.get_update, hσdef, habs]

/-- `havoc x` (`x := *`) from an explorer environment whose store is tracked (`StoreOK` at the
    path's counter), where the reference assigns `x` (bound in the store the environment stands
    for) a value `v` of the type of its old value, from a path state whose path condition and
    definitions hold under `V` and whose data is below its counter: some outcome stops, or binds
    `x` to the fresh symbol in a store tracked under `V` extended there by `v`, standing for the
    reference store with `x` bound to `v`, with the path condition and definitions true; the
    step keeps the path condition, the obligations and the types, and moves the counter on. -/
private theorem setNondet_tracks {c : ExploreCfg} {M : ModeledFactory CoreLParams}
    {V : ValStore CoreLParams} (fuel : Nat) (env : @IEnv Expression (symLang c))
    (x : CoreIdent) (md : MetaData Expression) (st : PathState) (v : SemValue)
    (hσ : StoreOK M c.pre st.next V
      (@IStore.get Expression (symLang c) _ (@IEnv.store _ (symLang c) env)))
    (hfac : @IEnv.factory _ (symLang c) env = M.factory) (hxs : isSymName c.pre x = false)
    (hvty : HasVal.valueOfStoredTy (P := Expression) M
      (absStoreV M V (@IStore.get Expression (symLang c) _ (@IEnv.store _ (symLang c) env))) x v)
    (hV : VBelow M c.pre st.next V) (hpc : PCTrue M V st.pc) (hdefs : DefsTrue M V st.defs)
    (hwf : PathWF V st) (hb : PathBelow c.pre st.next st) :
    ∃ o ∈ stepBase c fuel env (.set x .nondet md) c st,
      (∃ s' V', o.1 = .ok s' ∧
        (∀ y, SymBelow c.pre st.next y → V' y = V y) ∧ VBelow M c.pre o.2.next V' ∧
        StoreOK M c.pre o.2.next V' (@IStore.get Expression (symLang c) _ s') ∧
        absStoreV M V' (@IStore.get Expression (symLang c) _ s') = (fun y => if y = x then some v
          else absStoreV M V
            (@IStore.get Expression (symLang c) _ (@IEnv.store _ (symLang c) env)) y) ∧
        PCTrue M V' o.2.pc ∧ DefsTrue M V' o.2.defs ∧ PathWF V' o.2 ∧
        st.next ≤ o.2.next ∧ o.2.pc = st.pc ∧ o.2.segment = st.segment ∧
          o.2.types = st.types) ∨
      ∃ r, o.1 = .stop r := by
  letI := symLang c
  generalize hσdef : env.store.get = σ at hσ hvty
  have hb' : env.factory = M.factory := hfac
  obtain ⟨prev, ty0, hprev, ⟨-, hpty⟩, ⟨hvtc, hvt⟩⟩ := hvty
  obtain ⟨u, hσx, hu⟩ : ∃ u, σ x = some u ∧ u.denoteEval M V = some prev := by
    cases h : σ x with
    | none => simp [absStoreV, h] at hprev
    | some u => exact ⟨u, rfl, by simpa [absStoreV, h] using hprev⟩
  have hsort : prev.sort.toMonoTy = v.sort.toMonoTy :=
    Option.some.inj (hpty.symm.trans hvt)
  -- The type the explorer reads off the old value is the value's sort.
  obtain ⟨hbel, hden, ⟨hEnvWF, hΓ⟩, hag⟩ := hσ
  have hutyMap : Map.find? hEnvWF.typed.tyMap x = some prev.sort.toMonoTy :=
    hΓ x prev (by simp [mixStore, hxs, absStoreV, hσx, hu])
  have huty : LExpr.HasTypeA [] u prev.sort.toMonoTy := hEnvWF.typed.wt x u _ hσx hutyMap
  cases htc : u.typeCheckWith M.factory [] with
  | none =>
    refine ⟨(.stop .unsupportedNondetSet, st), ?_, Or.inr ⟨_, rfl⟩⟩
    refine mem_bind_stop ?_
    simp [stepBaseCmdStore, hσdef, hσx, InterpLang.typeOf, hb', htc, throw]
  | some τ =>
    have hτ : τ = v.sort.toMonoTy := by
      have h1 : u.typeCheck [] = some τ := by
        unfold LExpr.typeCheckWith at htc
        split at htc <;> simp_all
      exact (HasTypeA_unique (LExpr.typeCheck_to_HasTypeA h1) huty).trans hsort
    subst hτ
    have hagree := extendV_agree (V := V) (v := v) (name := x.name) (pre := c.pre)
      (Nat.le_refl st.next)
    obtain ⟨hok, habs⟩ := havoc_tracks (name := x.name) (mty := v.sort.toMonoTy)
      ⟨hbel, hden, ⟨hEnvWF, hΓ⟩, hag⟩ (Nat.le_refl _) hxs hvtc rfl
    obtain ⟨hpc', hdefs', hwf'⟩ := path_agree hb hV hagree hpc hdefs hwf
    refine ⟨(.ok (env.store.update x (mkSym c.pre st.next v.sort.toMonoTy x.name)),
      { st with next := st.next + 1,
                choices := .sym (mkSym c.pre st.next v.sort.toMonoTy x.name) :: st.choices }),
      ?_, Or.inl ⟨_, extendV V (symIdent c.pre st.next x.name) v, rfl, hagree, ?_, ?_, ?_, hpc',
        hdefs', hwf', Nat.le_succ _, rfl, rfl, rfl⟩⟩
    · have hops : ∀ o' : Expression.Expr,
          (InterpLang.ops (P := Expression)).isValue M.factory o' = true ∧
            (InterpLang.ops (P := Expression)).sameType M.factory u o' = true := fun _ => ⟨rfl, rfl⟩
      simp [stepBase, stepBaseCmdStore, hσdef, hσx, InterpLang.typeOf, hb', htc,
        InterpEffects.choose, LTy.toMonoType?, havocName, detAssigned, bind, pure, hops]
    · intro y w' hy
      by_cases hys : y = symIdent c.pre st.next x.name
      · subst hys
        simp only [extendV, ↓reduceIte, Option.some.injEq] at hy
        subst hy
        exact ⟨⟨st.next, Nat.lt_succ_self _, x.name, rfl⟩, hvtc⟩
      · simp only [extendV, hys, ↓reduceIte] at hy
        exact ⟨(hV y w' hy).1.mono (Nat.le_succ _), (hV y w' hy).2⟩
    · rw [IStore.get_update, hσdef]; exact hok
    · rw [IStore.get_update, hσdef, habs]

/-! ## One base command -/

/-- Each declared type the path records (`PathState.types`) is the sort of the value the semantic
    store `σc` binds the variable to. -/
@[expose] def TypesOK (st : PathState) (σc : SemanticStore Expression) : Prop :=
  ∀ y ty w, st.types[y]? = some ty → σc y = some w → w.sort.toMonoTy = ty

/-- What the explorer needs of a base command's program text, at the semantic store `σc`: an
    `init`'s target is not a symbol, and each expression the command evaluates mentions no symbol
    and is typed and annotated at `σc`'s values (`ExprOK`). -/
@[expose] def CmdOK (pre : String) (M : ModeledFactory CoreLParams)
    (σc : SemanticStore Expression) : Imperative.Cmd Expression → Prop
  | .init x _ (.det e) _ => isSymName pre x = false ∧ exprNoSym pre e = true ∧ ExprOK M σc e
  | .set _ (.det e) _ => exprNoSym pre e = true ∧ ExprOK M σc e
  | .init x _ .nondet _ => isSymName pre x = false
  | .set _ .nondet _ => True
  | .assert _ e _ | .check _ e _ | .assume _ e _ | .cover _ e _ =>
    exprNoSym pre e = true ∧ ExprOK M σc e

/-- Every free-variable occurrence of `e` is annotated, and the model `V` binds its variable to a
    value of `M`'s model of the sort of the annotation. -/
@[expose] def SortedTerm (M : ModeledFactory CoreLParams) (V : ValStore CoreLParams)
    (e : Expression.Expr) : Prop :=
  ∀ x ty, (x, ty) ∈ e.freeVars →
    ∃ s w, ty = some s ∧ V x = some w ∧ w.tc = M.model.tcInterp ∧ w.sort.toMonoTy = s

/-- The model `V` gives the obligation's condition, path condition and definitions values of
    `M`'s model at the sorts they are annotated with (`SortedTerm`). -/
@[expose] def OblSorted (M : ModeledFactory CoreLParams) (V : ValStore CoreLParams) (o : Obl) :
    Prop :=
  SortedTerm M V o.cond ∧ (∀ p ∈ o.pc, SortedTerm M V p.2.1) ∧
    ∀ d ∈ o.defs, SortedTerm M V d.sym ∧ SortedTerm M V d.value

/-- A term `SortedIn` a model whose values are of `M`'s model is `SortedTerm`. -/
private theorem sortedTerm_of {M : ModeledFactory CoreLParams} {V : ValStore CoreLParams}
    {e : Expression.Expr} (hs : SortedIn V e)
    (htc : ∀ x w, V x = some w → w.tc = M.model.tcInterp) :
    SortedTerm M V e := fun x ty hx => by
  obtain ⟨s, w, h1, h2, h3⟩ := hs x ty hx
  exact ⟨s, w, h1, h2, htc x w h2, h3⟩

/-- `SortedTerm` holds under a model that agrees below a counter, for a term below it. -/
private theorem SortedTerm.agree {M : ModeledFactory CoreLParams} {pre : String} {n : Nat}
    {V V' : ValStore CoreLParams} {e : Expression.Expr} (hb : SymsBelow pre n e)
    (h : ∀ y, SymBelow pre n y → V' y = V y) (hs : SortedTerm M V e) : SortedTerm M V' e :=
  fun x ty hx => by
    obtain ⟨s, w, h1, h2, h3, h4⟩ := hs x ty hx
    exact ⟨s, w, h1, (h x (hb (x, ty) hx)).trans h2, h3, h4⟩

/-- A definition's symbol of the shape `DefsWF` gives is `SortedIn` the model. -/
private theorem defsWF_sortedIn {V : ValStore CoreLParams} {defs : List Def} (hwf : DefsWF V defs)
    {d : Def} (hd : d ∈ defs) : SortedIn V d.sym := by
  obtain ⟨m, y, s, hsym, w, hVy, hsort⟩ := hwf d hd
  rw [hsym]
  intro x ty hx
  simp only [LExpr.freeVars, LocShape.toVar?_identifier, Option.toList_some, List.map_cons,
      List.map_nil, LocShape.children_identifier, List.attach_nil, List.flatMap_nil,
      List.append_nil, List.mem_singleton, Prod.mk.injEq] at hx
  obtain ⟨rfl, rfl⟩ := hx
  exact ⟨s, w, rfl, hVy, hsort⟩

/-- The obligation `o` matches the event `ev` under `M` and `V`: an `assert` or `check` (resp.
    `cover`) event under `M`'s factory and an obligation of kind `assert` (resp. `cover`), of the
    event's label and metadata, whose path condition
    and definitions hold under `V`, whose data `V` gives values at their sorts (`OblSorted`), and
    whose condition evaluates under `V` exactly as the event's
    condition evaluates in the event's store. -/
@[expose] def ObMatches (M : ModeledFactory CoreLParams) (V : ValStore CoreLParams) (o : Obl) :
    Event Expression → Prop
  | .assert a => a.factory = M ∧ o.kind = .assert ∧ o.label = a.label ∧ o.md = a.metadata ∧
      PCTrue M V o.pc ∧ DefsTrue M V o.defs ∧ OblSorted M V o ∧
      o.cond.denoteEval M V = Expression.eval a.factory a.store a.expr
  | .check a => a.factory = M ∧ o.kind = .assert ∧ o.label = a.label ∧ o.md = a.metadata ∧
      PCTrue M V o.pc ∧ DefsTrue M V o.defs ∧ OblSorted M V o ∧
      o.cond.denoteEval M V = Expression.eval a.factory a.store a.expr
  | .cover a => a.factory = M ∧ o.kind = .cover ∧ o.label = a.label ∧ o.md = a.metadata ∧
      PCTrue M V o.pc ∧ DefsTrue M V o.defs ∧ OblSorted M V o ∧
      o.cond.denoteEval M V = Expression.eval a.factory a.store a.expr
  | .assume _ => False

/-- The obligations `os` (oldest first) match the events `evs` under `M` and `V`: each `assert`,
    `check` and `cover` event in turn by one obligation (`ObMatches`), and each `assume` event's
    condition evaluates to `true` in its store. -/
@[expose] def EvsMatch (M : ModeledFactory CoreLParams) (V : ValStore CoreLParams) :
    List Obl → Trace Expression → Prop
  | os, .assume a :: evs =>
      Expression.eval a.factory a.store a.expr = some (HasBool.ttVal a.factory) ∧
        EvsMatch M V os evs
  | o :: os, ev :: evs => ObMatches M V o ev ∧ EvsMatch M V os evs
  | [], [] => True
  | _, _ => False

/-- **The facts every continuing outcome of a tracked step meets**, for a step from the path
    state `st` under the model `V` to the path state `st'` under the model `V'`, with new
    obligations `os`, against a reference step with events `evs` to a configuration with store
    `σ'`: `V'` agrees with `V` below `st`'s counter and binds only symbols below `st'`'s counter,
    the path condition and definitions are true under `V'`, the counter does not decrease, the
    recorded types stay and are the sorts of `σ'`'s values, and the obligations `os` are the new
    segment, match `evs` and carry `st`'s definitions. -/
@[expose] def ContTracks (M : ModeledFactory CoreLParams) (pre : String) (st st' : PathState)
    (V V' : ValStore CoreLParams) (os : List Obl) (evs : Trace Expression)
    (σ' : SemanticStore Expression) : Prop :=
  (∀ y, SymBelow pre st.next y → V' y = V y) ∧ VBelow M pre st'.next V' ∧
  PCTrue M V' st'.pc ∧ DefsTrue M V' st'.defs ∧ PathWF V' st' ∧
  st.next ≤ st'.next ∧ st'.types = st.types ∧ TypesOK st' σ' ∧
  st'.segment = os ++ st.segment ∧ EvsMatch M V' os.reverse evs ∧ ∀ ob ∈ os, ob.defs = st.defs

/-- A semantic store with `x` bound to `v` and every other name as in `σ` is the function
    updating `σ` at `x`. -/
private theorem eq_update_of {σ σ' : SemanticStore Expression} {x : CoreIdent} {v : SemValue}
    (h1 : σ' x = some v) (h2 : ∀ y, x ≠ y → σ' y = σ y) :
    σ' = fun y => if y = x then some v else σ y := by
  funext y; by_cases hyx : y = x
  · subst hyx; simp [h1]
  · simp only [hyx, ↓reduceIte]; exact h2 y (Ne.symm hyx)

/-- A name bound in the semantic store a tracked store stands for is not a symbol. -/
private theorem setTarget_noSym {M : ModeledFactory CoreLParams} {pre : String} {n : Nat}
    {V : ValStore CoreLParams} {σ : RStore Expression} {x : CoreIdent} {w : SemValue}
    (hσ : StoreOK M pre n V σ) (h : absStoreV M V σ x = some w) : isSymName pre x = false := by
  cases hx : σ x with
  | none => simp [absStoreV, hx] at h
  | some u => exact (hσ.1 x u hx).1

/-- One reference step of the base command `b` (`EvalCmdE`) from the semantic store an explorer
    environment stands for, with the environment's store tracked (`StoreOK` at the path's
    counter) and `M`'s factory, the command's text as the explorer needs it (`CmdOK`), the path's
    recorded types matching the store's values (`TypesOK`, with an `init`'s declared type
    recorded), and the path condition and definitions true under `V` with the path's data below
    its counter: either the command is an `assume` or an `assert` whose condition is not true,
    or some outcome of the explorer's step stops, or it gives a store tracked under a model `V'`
    that agrees with
    `V` below the counter, standing for the reference's new store, with the path condition and
    definitions true, the types kept, and new obligations `os` that match the step's events. -/
theorem baseCmd_tracks {c : ExploreCfg} {M : ModeledFactory CoreLParams}
    {V : ValStore CoreLParams} (fuel : Nat) (env : @IEnv Expression (symLang c))
    (b : Imperative.Cmd Expression) (st : PathState) {σc' : SemanticStore Expression}
    {evs : Trace Expression} (hF : ExplorerFactoryOK M.factory)
    (hσ : StoreOK M c.pre st.next V
      (@IStore.get Expression (symLang c) _ (@IEnv.store _ (symLang c) env)))
    (hfac : @IEnv.factory _ (symLang c) env = M.factory)
    (hcmd : CmdOK c.pre M
      (absStoreV M V (@IStore.get Expression (symLang c) _ (@IEnv.store _ (symLang c) env))) b)
    (hdecl : ∀ x ty e md, b = .init x ty e md → ∀ mty, ty.toMonoType? = some mty →
      st.types[x]? = some mty)
    (htok : TypesOK st
      (absStoreV M V (@IStore.get Expression (symLang c) _ (@IEnv.store _ (symLang c) env))))
    (hV : VBelow M c.pre st.next V) (hpc : PCTrue M V st.pc) (hdefs : DefsTrue M V st.defs)
    (hwf : PathWF V st) (hb : PathBelow c.pre st.next st)
    (hstep : EvalCmdE (P := Expression) M
      (absStoreV M V (@IStore.get Expression (symLang c) _ (@IEnv.store _ (symLang c) env))) b σc'
      evs) :
    (∃ l e md, (b = .assume l e md ∨ b = .assert l e md) ∧ e.denoteEval M
      (absStoreV M V (@IStore.get Expression (symLang c) _ (@IEnv.store _ (symLang c) env))) ≠
        some (SemValue.ofBool M.model.tcInterp true)) ∨
    ∃ o ∈ stepBase c fuel env b c st,
      (∃ s' V' os, o.1 = .ok s' ∧
        StoreOK M c.pre o.2.next V' (@IStore.get Expression (symLang c) _ s') ∧
        absStoreV M V' (@IStore.get Expression (symLang c) _ s') = σc' ∧
        ContTracks M c.pre st o.2 V V' os evs σc') ∨
      ∃ r, o.1 = .stop r := by
  generalize hσc : absStoreV M V
    (@IStore.get Expression (symLang c) _ (@IEnv.store _ (symLang c) env)) = σc at hcmd htok hstep
  -- The types stay right after binding `x` to a value of its recorded type.
  have htypes_upd : ∀ x v, (∀ ty', st.types[x]? = some ty' → v.sort.toMonoTy = ty') →
      TypesOK st (fun y => if y = x then some v else σc y) := by
    intro x v hx y ty w hy hw
    by_cases hyx : y = x
    · subst hyx; simp only [↓reduceIte, Option.some.injEq] at hw; subst hw; exact hx ty hy
    · simp only [hyx, ↓reduceIte] at hw; exact htok y ty w hy hw
  -- Each case: the explorer's lemma for the command, then the bookkeeping of the conclusion.
  have finish : ∀ {x : CoreIdent} {v : SemValue},
      σc' = (fun y => if y = x then some v else σc y) →
      (∀ ty', st.types[x]? = some ty' → v.sort.toMonoTy = ty') →
      ∀ o ∈ stepBase c fuel env b c st,
      ((∃ s' V', o.1 = .ok s' ∧
        (∀ y, SymBelow c.pre st.next y → V' y = V y) ∧ VBelow M c.pre o.2.next V' ∧
        StoreOK M c.pre o.2.next V' (@IStore.get Expression (symLang c) _ s') ∧
        absStoreV M V' (@IStore.get Expression (symLang c) _ s') =
          (fun y => if y = x then some v else σc y) ∧
        PCTrue M V' o.2.pc ∧ DefsTrue M V' o.2.defs ∧ PathWF V' o.2 ∧
        st.next ≤ o.2.next ∧ o.2.pc = st.pc ∧ o.2.segment = st.segment ∧
          o.2.types = st.types) ∨ ∃ r, o.1 = .stop r) →
      evs = [] →
      ∃ o ∈ stepBase c fuel env b c st,
      (∃ s' V' os, o.1 = .ok s' ∧
        StoreOK M c.pre o.2.next V' (@IStore.get Expression (symLang c) _ s') ∧
        absStoreV M V' (@IStore.get Expression (symLang c) _ s') = σc' ∧
        ContTracks M c.pre st o.2 V V' os evs σc') ∨
      ∃ r, o.1 = .stop r := by
    intro x v hσ' hx o ho h hevs
    subst hσ' hevs
    rcases h with ⟨s', V', hos, hag, hVb, hok, habs, hpc', hdefs', hwf', hle, -, hseg, hty⟩ | h
    · refine ⟨o, ho, Or.inl ⟨s', V', [], hos, hok, habs, hag, hVb, hpc', hdefs', hwf', hle,
        hty, ?_, by simp [hseg], by simp [EvsMatch], by simp⟩⟩
      intro y ty w hy; rw [hty] at hy; exact htypes_upd x v hx y ty w hy
    · exact ⟨o, ho, Or.inr h⟩
  cases b with
  | init x ty e md =>
    cases e with
    | det e =>
      obtain ⟨hxs, hns, he⟩ := hcmd
      obtain ⟨v, hev, h1, h2, h3, hevs, hvty⟩ := EvalCmdE.init_det_inv hstep
      have hx : ∀ ty', st.types[x]? = some ty' → v.sort.toMonoTy = ty' := fun ty' h => by
        rw [hdecl x ty _ md rfl _ hvty.2] at h; exact (Option.some.inj h)
      subst hσc
      obtain ⟨o, ho, h⟩ := initDet_tracks fuel env x ty e md st v hF hσ hfac hxs hns he h1 hev
        hx hV hpc hdefs hwf hb
      exact Or.inr (finish (eq_update_of h2 h3) hx o ho h hevs)
    | nondet =>
      obtain ⟨v, hvty, h1, h2, h3, hevs⟩ := EvalCmdE.init_nondet_inv hstep
      have hx : ∀ ty', st.types[x]? = some ty' → v.sort.toMonoTy = ty' := fun ty' h => by
        rw [hdecl x ty _ md rfl _ hvty.2] at h; exact (Option.some.inj h)
      subst hσc
      obtain ⟨o, ho, h⟩ := initNondet_tracks fuel env x ty md st v hσ hcmd h1 hvty hV hpc
        hdefs hwf hb
      exact Or.inr (finish (eq_update_of h2 h3) hx o ho h hevs)
  | set x e md =>
    cases e with
    | det e =>
      obtain ⟨hns, he⟩ := hcmd
      obtain ⟨v, hev, hvty, h2, h3, hevs⟩ := EvalCmdE.set_det_inv hstep
      obtain ⟨prev, ty0, hprev, ⟨-, hp⟩, ⟨-, hv⟩⟩ := hvty
      have hxs := setTarget_noSym hσ (by rw [hσc]; exact hprev)
      have hx : ∀ ty', st.types[x]? = some ty' → v.sort.toMonoTy = ty' := fun ty' h => by
        rw [← htok x ty' prev h hprev]
        exact Option.some.inj (hv.symm.trans hp)
      subst hσc
      obtain ⟨o, ho, h⟩ := setDet_tracks fuel env x e md st v hF hσ hfac hxs hns he
        (by rw [hprev]; rfl) hev hx hV hpc hdefs hwf hb
      exact Or.inr (finish (eq_update_of h2 h3) hx o ho h hevs)
    | nondet =>
      obtain ⟨v, hvty, h2, h3, hevs⟩ := EvalCmdE.set_nondet_inv hstep
      have hxs := setTarget_noSym hσ (by rw [hσc]; exact hvty.choose_spec.choose_spec.1)
      have hx : ∀ ty', st.types[x]? = some ty' → v.sort.toMonoTy = ty' := fun ty' h => by
        obtain ⟨prev, ty0, hprev, ⟨-, hp⟩, ⟨-, hv⟩⟩ := hvty
        rw [← htok x ty' prev h hprev]
        exact Option.some.inj (hv.symm.trans hp)
      subst hσc
      obtain ⟨o, ho, h⟩ := setNondet_tracks fuel env x md st v hσ hfac hxs hvty hV hpc
        hdefs hwf hb
      exact Or.inr (finish (eq_update_of h2 h3) hx o ho h hevs)
  | assert l e md =>
    obtain ⟨hns, he⟩ := hcmd
    obtain ⟨rfl, rfl⟩ := EvalCmdE.assert_inv hstep
    subst hσc
    by_cases htrue : e.denoteEval M (absStoreV M V
        (@IStore.get Expression (symLang c) _ (@IEnv.store _ (symLang c) env))) =
      some (SemValue.ofBool M.model.tcInterp true)
    · obtain ⟨o, ho, ⟨ob, hos, hst, hk, hl, hm, hop, hod, hcond, hsrt, hpc', hpcs'⟩ | h⟩ :=
        assert_tracks fuel env l e md st hF hσ hfac hns he htrue hpc hb.memo hdefs hwf
      · have e2 : o.2.next = st.next := by rw [hst]
        have e3 : o.2.defs = st.defs := by rw [hst]
        have e4 : o.2.types = st.types := by rw [hst]
        have e5 : o.2.segment = ob :: st.segment := by rw [hst]
        refine Or.inr ⟨o, ho, Or.inl ⟨_, V, [ob], hos, e2 ▸ hσ, rfl, fun _ _ => rfl, e2 ▸ hV,
          hpc', e3 ▸ hdefs, ⟨e3 ▸ hwf.1, e3 ▸ hwf.2.1, hpcs'⟩, e2 ▸ Nat.le_refl _, e4, ?_,
          by simp [e5], ?_, by simp [hod]⟩⟩
        · intro y ty w hy; rw [e4] at hy; exact htok y ty w hy
        · simp only [List.reverse_singleton, EvsMatch, ObMatches, and_true]
          refine ⟨⟨trivial, hk, hl, hm, hop ▸ hpc, hod ▸ hdefs,
            ⟨sortedTerm_of hsrt (fun x w h => (hV x w h).2),
            fun p hp => ?_, fun d hd => ?_⟩, hcond⟩, htrue⟩
          · rw [hop] at hp; exact sortedTerm_of (hwf.2.2 p hp) (fun x w h => (hV x w h).2)
          · rw [hod] at hd
            exact ⟨sortedTerm_of (defsWF_sortedIn hwf.1 hd) (fun x w h => (hV x w h).2),
              sortedTerm_of (hwf.2.1 d hd) (fun x w h => (hV x w h).2)⟩
      · exact Or.inr ⟨o, ho, Or.inr h⟩
    · exact Or.inl ⟨l, e, md, .inr rfl, htrue⟩
  | check l e md =>
    obtain ⟨hns, he⟩ := hcmd
    obtain ⟨rfl, rfl⟩ := EvalCmdE.check_inv hstep
    subst hσc
    obtain ⟨o, ho, ⟨ob, rfl, hk, hl, hm, hop, hod, hcond, hsrt⟩ | h⟩ :=
      check_tracks fuel env .assert l e md st hF hσ hfac hns he _ rfl
    · refine Or.inr ⟨_, ho, Or.inl ⟨_, V, [ob], rfl, hσ, rfl, fun _ _ => rfl, hV, hpc, hdefs,
        hwf, Nat.le_refl _, rfl, htok, rfl, ?_, by simp [hod]⟩⟩
      simp only [List.reverse_singleton, EvsMatch, ObMatches, and_true]
      refine ⟨trivial, hk, hl, hm, hop ▸ hpc, hod ▸ hdefs,
        ⟨sortedTerm_of hsrt (fun x w h => (hV x w h).2),
        fun p hp => ?_, fun d hd => ?_⟩, hcond⟩
      · rw [hop] at hp; exact sortedTerm_of (hwf.2.2 p hp) (fun x w h => (hV x w h).2)
      · rw [hod] at hd
        exact ⟨sortedTerm_of (defsWF_sortedIn hwf.1 hd) (fun x w h => (hV x w h).2),
          sortedTerm_of (hwf.2.1 d hd) (fun x w h => (hV x w h).2)⟩
    · exact Or.inr ⟨o, ho, Or.inr h⟩
  | cover l e md =>
    obtain ⟨hns, he⟩ := hcmd
    obtain ⟨rfl, rfl⟩ := EvalCmdE.cover_inv hstep
    subst hσc
    obtain ⟨o, ho, ⟨ob, rfl, hk, hl, hm, hop, hod, hcond, hsrt⟩ | h⟩ :=
      check_tracks fuel env .cover l e md st hF hσ hfac hns he _ rfl
    · refine Or.inr ⟨_, ho, Or.inl ⟨_, V, [ob], rfl, hσ, rfl, fun _ _ => rfl, hV, hpc, hdefs,
        hwf, Nat.le_refl _, rfl, htok, rfl, ?_, by simp [hod]⟩⟩
      simp only [List.reverse_singleton, EvsMatch, ObMatches, and_true]
      refine ⟨trivial, hk, hl, hm, hop ▸ hpc, hod ▸ hdefs,
        ⟨sortedTerm_of hsrt (fun x w h => (hV x w h).2),
        fun p hp => ?_, fun d hd => ?_⟩, hcond⟩
      · rw [hop] at hp; exact sortedTerm_of (hwf.2.2 p hp) (fun x w h => (hV x w h).2)
      · rw [hod] at hd
        exact ⟨sortedTerm_of (defsWF_sortedIn hwf.1 hd) (fun x w h => (hV x w h).2),
          sortedTerm_of (hwf.2.1 d hd) (fun x w h => (hV x w h).2)⟩
    · exact Or.inr ⟨o, ho, Or.inr h⟩
  | assume l e md =>
    obtain ⟨hns, he⟩ := hcmd
    obtain ⟨rfl, rfl⟩ := EvalCmdE.assume_inv hstep
    subst hσc
    by_cases htrue : e.denoteEval M (absStoreV M V
        (@IStore.get Expression (symLang c) _ (@IEnv.store _ (symLang c) env))) =
      some (SemValue.ofBool M.model.tcInterp true)
    · obtain ⟨o, ho, ⟨hos, hst, hpc', hpcs'⟩ | h⟩ :=
        assume_tracks fuel env l e md st hF hσ hfac hns he htrue hpc hb.memo hdefs hwf
      · have e2 : o.2.next = st.next := by rw [hst]
        have e3 : o.2.defs = st.defs := by rw [hst]
        have e4 : o.2.types = st.types := by rw [hst]
        have e5 : o.2.segment = st.segment := by rw [hst]
        refine Or.inr ⟨o, ho, Or.inl ⟨_, V, [], hos, e2 ▸ hσ, rfl, fun _ _ => rfl, e2 ▸ hV, hpc',
          e3 ▸ hdefs, ⟨e3 ▸ hwf.1, e3 ▸ hwf.2.1, hpcs'⟩, e2 ▸ Nat.le_refl _, e4, ?_, by simp [e5],
          ?_, by simp⟩⟩
        · intro y ty w hy; rw [e4] at hy; exact htok y ty w hy
        · simp only [List.reverse_nil, EvsMatch, and_true]; exact htrue
      · exact Or.inr ⟨o, ho, Or.inr h⟩
    · exact Or.inl ⟨l, e, md, .inl rfl, htrue⟩

/-! ## One command -/

/-- A step of Core's command semantics on a base command is a step of `EvalCmdE`. -/
private theorem evalCommandE_cmd_inv {π : String → Option Procedure}
    {F : Expression.Factory} {σ σ' : SemanticStore Expression} {b : Imperative.Cmd Expression}
    {evs : Trace Expression} (h : EvalCommandE π F σ (.cmd b) σ' evs) :
    EvalCmdE (P := Expression) F σ b σ' evs := by
  have key : ∀ c, EvalCommandE π F σ c σ' evs → ∀ b, c = .cmd b →
      EvalCmdE (P := Expression) F σ b σ' evs := fun c hc =>
    EvalCmdExtE.casesOn' (motive := fun F σ c σ' evs _ => ∀ b, c = .cmd b →
        EvalCmdE (P := Expression) F σ b σ' evs) hc
      (fun hb b' hb' => by cases hb'; exact hb)
      (fun _ _ _ _ _ _ h => by cases h)
      (fun _ _ _ _ _ _ h => by cases h)
  exact key _ h b rfl

/-- What the explorer needs of a command's text: a base command's (`CmdOK`); nothing of a call,
    on which the explorer stops. -/
@[expose] def CommandOK (pre : String) (M : ModeledFactory CoreLParams)
    (σc : SemanticStore Expression) : Command → Prop
  | .cmd b => CmdOK pre M σc b
  | .call .. => True

/-- One reference step of the Core command `cmd` (`EvalCommandE`), under the premises of
    `baseCmd_tracks`: either the command is an `assume` or an `assert` whose condition is not
    true, or some outcome of the explorer's command step stops, or it ends the command with an
    environment of
    the same factory whose store is tracked under a model `V'` that agrees with `V` below the
    counter, standing for the reference's new store, with the path condition and definitions
    true, the types kept, and new obligations `os` that match the step's events. -/
theorem cmd_tracks {c : ExploreCfg} {M : ModeledFactory CoreLParams}
    {V : ValStore CoreLParams} {π : String → Option Procedure} (fuel : Nat)
    (env : @IEnv Expression (symLang c)) (cmd : Command) (st : PathState)
    {σc' : SemanticStore Expression} {evs : Trace Expression} (hF : ExplorerFactoryOK M.factory)
    (hσ : StoreOK M c.pre st.next V
      (@IStore.get Expression (symLang c) _ (@IEnv.store _ (symLang c) env)))
    (hfac : @IEnv.factory _ (symLang c) env = M.factory)
    (hcmd : CommandOK c.pre M
      (absStoreV M V (@IStore.get Expression (symLang c) _ (@IEnv.store _ (symLang c) env))) cmd)
    (hdecl : ∀ x ty e md, cmd = .cmd (.init x ty e md) → ∀ mty, ty.toMonoType? = some mty →
      st.types[x]? = some mty)
    (htok : TypesOK st
      (absStoreV M V (@IStore.get Expression (symLang c) _ (@IEnv.store _ (symLang c) env))))
    (hV : VBelow M c.pre st.next V) (hpc : PCTrue M V st.pc) (hdefs : DefsTrue M V st.defs)
    (hwf : PathWF V st) (hb : PathBelow c.pre st.next st)
    (hstep : EvalCommandE π M
      (absStoreV M V (@IStore.get Expression (symLang c) _ (@IEnv.store _ (symLang c) env))) cmd
      σc' evs) :
    (∃ l e md, (cmd = .cmd (.assume l e md) ∨ cmd = .cmd (.assert l e md)) ∧ e.denoteEval M
      (absStoreV M V (@IStore.get Expression (symLang c) _ (@IEnv.store _ (symLang c) env))) ≠
        some (SemValue.ofBool M.model.tcInterp true)) ∨
    ∃ o ∈ symStepCmd c fuel env cmd c st,
      (∃ env' V' os, o.1 = .ok (@IConfig.terminal Expression (symLang c) Command env') ∧
        @IEnv.factory _ (symLang c) env' = @IEnv.factory _ (symLang c) env ∧
        StoreOK M c.pre o.2.next V'
          (@IStore.get Expression (symLang c) _ (@IEnv.store _ (symLang c) env')) ∧
        absStoreV M V'
          (@IStore.get Expression (symLang c) _ (@IEnv.store _ (symLang c) env')) = σc' ∧
        ContTracks M c.pre st o.2 V V' os evs σc') ∨
      ∃ r, o.1 = .stop r := by
  letI := symLang c
  cases cmd with
  | call n tyArgs args md =>
    refine Or.inr ⟨(.stop (.interrupted "call (eliminate calls first)"), st), ?_, Or.inr ⟨_, rfl⟩⟩
    simp [symStepCmd, throw]
  | cmd b =>
    rcases baseCmd_tracks fuel env b st hF hσ hfac hcmd
        (fun x ty e md h => hdecl x ty e md (h ▸ rfl)) htok hV hpc hdefs hwf hb
        (evalCommandE_cmd_inv hstep) with ⟨l, e, md, hb', h⟩ | ⟨o, ho, h⟩
    · exact Or.inl ⟨l, e, md, hb'.imp (congrArg _) (congrArg _), h⟩
    · rcases h with ⟨s', V', os, hos, rest⟩ | ⟨r, hr⟩
      · refine Or.inr ⟨(.ok (.terminal { env with store := s' }), o.2), ?_,
          Or.inl ⟨{ env with store := s' }, V', os, rfl, rfl, rest⟩⟩
        obtain ⟨o1, o2⟩ := o
        simp only at hos
        subst hos
        exact mem_bind_ok ho (List.mem_singleton_self _)
      · refine Or.inr ⟨(.stop r, o.2), ?_, Or.inr ⟨r, rfl⟩⟩
        obtain ⟨o1, o2⟩ := o
        simp only at hr
        subst hr
        exact mem_bind_stop ho

/-! ## Leaving a block -/

/-- Projecting a store through a parent store each of whose terms has a value under `V`
    (`StoreDenotesV`) commutes with taking the semantic store (`projectStore`). -/
private theorem absStoreV_project {M : ModeledFactory CoreLParams} {V : ValStore CoreLParams}
    {σp : RStore Expression} (σ : RStore Expression) (hp : StoreDenotesV M V σp) :
    absStoreV M V (RStore.project σp σ) = projectStore (absStoreV M V σp) (absStoreV M V σ) := by
  funext x
  unfold absStoreV RStore.project projectStore
  cases hx : σp x with
  | none => simp [hx]
  | some u =>
    obtain ⟨w, hw⟩ := hp x u hx
    simp [hx, hw]

/-- A tracked store stays tracked when projected through any parent store. -/
private theorem storeOK_project {M : ModeledFactory CoreLParams} {pre : String} {n : Nat}
    {V : ValStore CoreLParams} {σ : RStore Expression} (σp : RStore Expression)
    (hσ : StoreOK M pre n V σ) : StoreOK M pre n V (RStore.project σp σ) := by
  obtain ⟨hb, hd, ⟨hEnvWF, hΓ⟩, hag⟩ := hσ
  have hsub : ∀ x u, RStore.project σp σ x = some u → σ x = some u := fun x u h => by
    unfold RStore.project at h
    split at h
    · exact h
    · cases h
  refine ⟨fun x u h => hb x u (hsub x u h), fun x u h => hd x u (hsub x u h),
    ⟨hEnvWF.restrict hsub, fun x w hx => hΓ x w ?_⟩, fun x u h => hag x u (hsub x u h)⟩
  unfold mixStore at hx ⊢
  split
  · simpa [*] using hx
  · rename_i hxs
    simp only [hxs, Bool.false_eq_true, ↓reduceIte] at hx
    cases hu : RStore.project σp σ x with
    | none => simp [absStoreV, hu] at hx
    | some u =>
      simp only [absStoreV, hu, Option.bind_some] at hx
      simp [absStoreV, hsub x u hu, hx]

/-- Matches of obligations with events concatenate. -/
private theorem EvsMatch.append {M : ModeledFactory CoreLParams} {V : ValStore CoreLParams} :
    ∀ {os₁ os₂ : List Obl} {evs₁ evs₂ : Trace Expression}, EvsMatch M V os₁ evs₁ →
      EvsMatch M V os₂ evs₂ → EvsMatch M V (os₁ ++ os₂) (evs₁ ++ evs₂)
  | os₁, os₂, [], evs₂, h₁, h₂ => by
    cases os₁ with
    | nil => simpa using h₂
    | cons _ _ => simp [EvsMatch] at h₁
  | os₁, os₂, .assume a :: evs₁, evs₂, h₁, h₂ => by
    simp only [EvsMatch, List.cons_append] at h₁ ⊢
    exact ⟨h₁.1, EvsMatch.append h₁.2 h₂⟩
  | o :: os₁, os₂, .assert a :: evs₁, evs₂, h₁, h₂ => by
    simp only [EvsMatch, List.cons_append] at h₁ ⊢
    exact ⟨h₁.1, EvsMatch.append h₁.2 h₂⟩
  | o :: os₁, os₂, .check a :: evs₁, evs₂, h₁, h₂ => by
    simp only [EvsMatch, List.cons_append] at h₁ ⊢
    exact ⟨h₁.1, EvsMatch.append h₁.2 h₂⟩
  | o :: os₁, os₂, .cover a :: evs₁, evs₂, h₁, h₂ => by
    simp only [EvsMatch, List.cons_append] at h₁ ⊢
    exact ⟨h₁.1, EvsMatch.append h₁.2 h₂⟩
  | [], _, .assert _ :: _, _, h₁, _ => by simp [EvsMatch] at h₁
  | [], _, .check _ :: _, _, h₁, _ => by simp [EvsMatch] at h₁
  | [], _, .cover _ :: _, _, h₁, _ => by simp [EvsMatch] at h₁

/-- An obligation's data is below the counter `n`: its condition, path condition and definitions
    mention only symbols below `n`. -/
@[expose] def OblDataBelow (pre : String) (n : Nat) (o : Obl) : Prop :=
  SymsBelow pre n o.cond ∧ (∀ p ∈ o.pc, SymsBelow pre n p.2.1) ∧ DefsBelow pre n o.defs

/-- The annotated names the data of the obligation `o` mentions: the free variables of its
    condition, of its path condition's entries, and of its definitions' symbols and values
    (`OblOccurs` plus the definitions' symbols). -/
@[expose] def OblVars (o : Obl) (p : CoreIdent × Option LMonoTy) : Prop :=
  p ∈ o.cond.freeVars ∨ (∃ q ∈ o.pc, p ∈ q.2.1.freeVars) ∨
    ∃ d ∈ o.defs, p ∈ d.sym.freeVars ∨ p ∈ d.value.freeVars

/-- Two models that agree on the names an obligation mentions (`OblVars`) match it with an
    event alike. -/
private theorem ObMatches.congr {M : ModeledFactory CoreLParams} {V V' : ValStore CoreLParams}
    {o : Obl} {ev : Event Expression} (h : ∀ p, OblVars o p → V' p.1 = V p.1)
    (hm : ObMatches M V o ev) : ObMatches M V' o ev := by
  have hden : ∀ e : Expression.Expr, (∀ p ∈ e.freeVars, OblVars o p) →
      e.denoteEval M V' = e.denoteEval M V :=
    fun e he => LExpr.denoteEval_congr e fun x ty hx => h _ (he _ hx)
  have hsort : ∀ e : Expression.Expr, (∀ p ∈ e.freeVars, OblVars o p) →
      SortedTerm M V e → SortedTerm M V' e := fun e he hs x ty hx => by
    obtain ⟨s, w, h1, h2, h3, h4⟩ := hs x ty hx
    exact ⟨s, w, h1, (h _ (he _ hx)).trans h2, h3, h4⟩
  have hc : ∀ p ∈ o.cond.freeVars, OblVars o p := fun _ hp => .inl hp
  have hp : ∀ q ∈ o.pc, ∀ p ∈ q.2.1.freeVars, OblVars o p :=
    fun q hq _ hp => .inr (.inl ⟨q, hq, hp⟩)
  have hds : ∀ d ∈ o.defs, ∀ p ∈ d.sym.freeVars, OblVars o p :=
    fun d hd _ hp => .inr (.inr ⟨d, hd, .inl hp⟩)
  have hdv : ∀ d ∈ o.defs, ∀ p ∈ d.value.freeVars, OblVars o p :=
    fun d hd _ hp => .inr (.inr ⟨d, hd, .inr hp⟩)
  cases ev with
  | assert a | check a | cover a =>
    simp only [ObMatches] at hm ⊢
    obtain ⟨hf, hk, hl, hmd, hpc, hdf, ⟨hsc, hsp, hsd⟩, hcd⟩ := hm
    refine ⟨hf, hk, hl, hmd, fun q hq => (hden _ (hp q hq)).trans (hpc q hq), fun d hd => ?_,
      ⟨hsort _ hc hsc, fun q hq => hsort _ (hp q hq) (hsp q hq),
        fun d hd => ⟨hsort _ (hds d hd) (hsd d hd).1, hsort _ (hdv d hd) (hsd d hd).2⟩⟩,
      (hden _ hc).trans hcd⟩
    obtain ⟨w, h1, h2⟩ := hdf d hd
    exact ⟨w, (hden _ (hdv d hd)).trans h1, (hden _ (hds d hd)).trans h2⟩
  | assume a => exact hm.elim

/-- Two models that agree on the names each obligation of `os` mentions (`OblVars`) match
    `os` with events alike. -/
private theorem EvsMatch.congr {M : ModeledFactory CoreLParams} {V V' : ValStore CoreLParams} :
    ∀ {os : List Obl} {evs : Trace Expression},
      (∀ o ∈ os, ∀ p, OblVars o p → V' p.1 = V p.1) →
      EvsMatch M V os evs → EvsMatch M V' os evs
  | [], [], _, _ => trivial
  | os, .assume a :: evs, h, hm => by
    simp only [EvsMatch] at hm ⊢
    exact ⟨hm.1, EvsMatch.congr h hm.2⟩
  | o :: os, .assert a :: evs, h, hm => by
    simp only [EvsMatch] at hm ⊢
    exact ⟨hm.1.congr (h o List.mem_cons_self),
      EvsMatch.congr (fun o' ho' => h o' (List.mem_cons_of_mem _ ho')) hm.2⟩
  | o :: os, .check a :: evs, h, hm => by
    simp only [EvsMatch] at hm ⊢
    exact ⟨hm.1.congr (h o List.mem_cons_self),
      EvsMatch.congr (fun o' ho' => h o' (List.mem_cons_of_mem _ ho')) hm.2⟩
  | o :: os, .cover a :: evs, h, hm => by
    simp only [EvsMatch] at hm ⊢
    exact ⟨hm.1.congr (h o List.mem_cons_self),
      EvsMatch.congr (fun o' ho' => h o' (List.mem_cons_of_mem _ ho')) hm.2⟩
  | [], .assert _ :: _, _, hm => by simp [EvsMatch] at hm
  | [], .check _ :: _, _, hm => by simp [EvsMatch] at hm
  | [], .cover _ :: _, _, hm => by simp [EvsMatch] at hm
  | _ :: _, [], _, hm => by simp [EvsMatch] at hm

/-- Two models that agree on the symbols below `n` match obligations whose data is below `n`
    (`OblDataBelow`) with events alike. -/
private theorem EvsMatch.agree {M : ModeledFactory CoreLParams} {V V' : ValStore CoreLParams}
    {pre : String} {n : Nat} (h : ∀ x, SymBelow pre n x → V' x = V x) {os : List Obl}
    {evs : Trace Expression} (hb : ∀ o ∈ os, OblDataBelow pre n o)
    (hm : EvsMatch M V os evs) : EvsMatch M V' os evs :=
  EvsMatch.congr (fun o ho p hp => h p.1 (by
    obtain ⟨hc, hpc, hd⟩ := hb o ho
    rcases hp with hp | ⟨q, hq, hp⟩ | ⟨d, hd', hp | hp⟩
    · exact hc p hp
    · exact hpc q hq p hp
    · exact (hd d hd').1 p hp
    · exact (hd d hd').2 p hp)) hm

/-- The model binds only symbols below a larger counter too. -/
private theorem VBelow.mono {M : ModeledFactory CoreLParams} {pre : String} {n m : Nat}
    {V : ValStore CoreLParams} (h : VBelow M pre n V) (hnm : n ≤ m) : VBelow M pre m V :=
  fun x w hx => ⟨(h x w hx).1.mono hnm, (h x w hx).2⟩

/-- `OblDataBelow` holds at every larger counter. -/
private theorem OblDataBelow.mono {pre : String} {n m : Nat} {o : Obl} (h : OblDataBelow pre n o)
    (hnm : n ≤ m) : OblDataBelow pre m o :=
  ⟨h.1.mono hnm, fun p hp => (h.2.1 p hp).mono hnm, h.2.2.mono hnm⟩

/-- Events matched by obligations that end in a check have that check matched by one of the
    obligations. -/
private theorem evsMatch_last {M : ModeledFactory CoreLParams} {V : ValStore CoreLParams}
    {ev : Event Expression} (hev : ∀ a, ev ≠ .assume a) :
    ∀ {os : List Obl} {evs pre : Trace Expression}, EvsMatch M V os evs → evs = pre ++ [ev] →
      ∃ o ∈ os, ObMatches M V o ev
  | _, [], pre, _, h => absurd h.symm (by simp)
  | os, .assume a :: evs, pre, hm, h => by
    simp only [EvsMatch] at hm
    cases pre with
    | nil => exact absurd (List.cons.inj h).1.symm (hev a)
    | cons p pre => exact evsMatch_last hev hm.2 (List.cons.inj h).2
  | [], .assert _ :: _, _, hm, _ => by simp [EvsMatch] at hm
  | [], .check _ :: _, _, hm, _ => by simp [EvsMatch] at hm
  | [], .cover _ :: _, _, hm, _ => by simp [EvsMatch] at hm
  | o :: os, .assert a :: evs, pre, hm, h => by
    simp only [EvsMatch] at hm
    cases pre with
    | nil =>
      obtain ⟨rfl, -⟩ := List.cons.inj h
      exact ⟨o, List.mem_cons_self, hm.1⟩
    | cons p pre =>
      obtain ⟨o', ho', hm'⟩ := evsMatch_last hev hm.2 (List.cons.inj h).2
      exact ⟨o', List.mem_cons_of_mem _ ho', hm'⟩
  | o :: os, .check a :: evs, pre, hm, h => by
    simp only [EvsMatch] at hm
    cases pre with
    | nil =>
      obtain ⟨rfl, -⟩ := List.cons.inj h
      exact ⟨o, List.mem_cons_self, hm.1⟩
    | cons p pre =>
      obtain ⟨o', ho', hm'⟩ := evsMatch_last hev hm.2 (List.cons.inj h).2
      exact ⟨o', List.mem_cons_of_mem _ ho', hm'⟩
  | o :: os, .cover a :: evs, pre, hm, h => by
    simp only [EvsMatch] at hm
    cases pre with
    | nil =>
      obtain ⟨rfl, -⟩ := List.cons.inj h
      exact ⟨o, List.mem_cons_self, hm.1⟩
    | cons p pre =>
      obtain ⟨o', ho', hm'⟩ := evsMatch_last hev hm.2 (List.cons.inj h).2
      exact ⟨o', List.mem_cons_of_mem _ ho', hm'⟩

end -- public section

end Core.SymExec
