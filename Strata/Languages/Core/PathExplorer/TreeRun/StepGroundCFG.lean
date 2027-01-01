/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PathExplorer.TreeRun.StepGround
public import Strata.Languages.Core.PathExplorer.TreeRun.OblKnown
public import Strata.Languages.Core.PathExplorer.TreeRun.CFG
import all Strata.Languages.Core.PathExplorer.TreeRun.StepGround
import all Strata.Languages.Core.PathExplorer.TreeRun.OblKnown
import all Strata.Languages.Core.PathExplorer.TreeRun.MergeNames
import all Strata.Languages.Core.PathExplorer.TreeRun.CFG
import all Strata.Languages.Core.PathExplorer.TreeRun.Names
import all Strata.Languages.Core.PathExplorer.TreeRun.Step
import all Strata.Languages.Core.PathExplorer
import all Strata.Languages.Core.SymExec
import all Strata.DL.Imperative.InterpreterConfig
import all Strata.DL.Imperative.Interpreter
import all Strata.DL.Imperative.InterpreterCFG
import Strata.Languages.Core.PathExplorerProps

/-! # CFG steps keep a path's choices, grounded path condition and known obligations

A step of a CFG body (`cfgShape`) keeps the per-path facts a merge needs beyond `PathIn`, as a
structured step does (`PathExplorer/TreeRun/StepGround`, `PathExplorer/TreeRun/OblKnown`): every
symbol a path drew is of an index from the start's counter on (`ChoicesFrom`), every condition
of its path condition has ground annotations and consistent operators (`PcGround`)
(`cfg_step_choicesFrom_pcGround`), and the obligations it follows are `OblKnown`
(`cfg_step_oblKnown`). A command step is a structured one's; a conditional jump branches on its
condition evaluated on a store `EnvIn`, of a text `transferOKA`; a nondeterministic jump draws a
symbol at the counter, a free variable, and branches on it.
-/

namespace Core.SymExec

open Imperative Lambda

section StepGroundCFG

variable {c : ExploreCfg} {F : Lambda.Factory CoreLParams} {n0 : Nat}

/-- `choose` keeps `GInv` and gives a term with ground annotations and consistent operators. -/
private theorem gk_choose_ground (name : String) (F' : Lambda.Factory CoreLParams)
    (σ : RStore Expression) (ty : Expression.Ty) :
    GroundKeep c F n0 (fun _ => True)
      (@InterpEffects.choose Expression (symLang c) ForkM (forkEffects c name) F' σ ty)
      (fun v _ => v.AnnGround ∧ OpsConsistent F v) :=
  ForkM.Triple.choose _ _ _ _ fun st _ hi mty _ => by
    refine ⟨⟨hi.1, hi.2.1, fun e ch hc hce => ?_, Nat.le_succ_of_le hi.2.2.2.1, hi.2.2.2.2⟩,
      trivial, read_ground ⟨_, _, _, mkSym_eq _ _ _ _⟩⟩
    rcases List.mem_cons.1 hc with rfl | hc
    · cases hce
      exact ⟨st.next, mty, name, rfl, hi.2.2.2.1⟩
    · exact hi.2.2.1 e ch hc hce

/-- One `stepInterpCFG` step from a `BlockCfgIn` configuration keeps `GInv`. -/
private theorem gk_stepInterpCFG {n : NameSet} (fuel : Nat) (k : BlockConfig c)
    (hk : BlockCfgIn c F n k) :
    GroundKeepT c F n0 (@stepInterpCFG Expression String Command ForkM _ _ (symLang c) _
      (forkEffects c) _ _ _
      (@StepCmdM.toStore Expression (symLang c) Command ForkM _ (symStepCmd c)) fuel k) := by
  cases k with
  | atBlock g t ρ =>
    simp only [stepInterpCFG]
    split
    · exact ForkM.Triple.pure _ fun _ _ => trivial
    · exact ForkM.Triple.throw _
  | inBlock g t cs tr ρ =>
    cases cs with
    | cons cmd cs =>
      have ht := hk.2.1
      simp only [List.all_cons, Bool.and_eq_true] at ht
      exact ForkM.Triple.bind (ForkM.Triple.bind (gk_symStepCmd fuel
          (@IEnv.mk _ (symLang c) (@IEnv.store _ (symLang c) ρ) (@IEnv.factory _ (symLang c) ρ))
          cmd ht.1 hk.2.2.2) fun _ =>
          ForkM.Triple.pure (Q := fun _ _ => True) _ fun _ _ => trivial) fun _ =>
        ForkM.Triple.pure _ fun _ _ => trivial
    | nil =>
      cases tr with
      | condGoto p lt lf md =>
        simp only [stepInterpCFG, InterpMeter.evalE_unmetered]
        split
        · rename_i v hv
          split
          · exact ForkM.Triple.pure _ fun _ _ => trivial
          · exact ForkM.Triple.pure _ fun _ _ => trivial
          · exact ForkM.Triple.bind (gk_branch _ _ _ (symEval_ok hk.2.2.2 hk.2.2.1 hv).2)
              fun _ => ForkM.Triple.pure _ fun _ _ => trivial
        · exact ForkM.Triple.throw _
      | finish md => exact ForkM.Triple.pure _ fun _ _ => trivial
      | nondetGoto lt lf md =>
        simp only [stepInterpCFG]
        refine ForkM.Triple.bindV (gk_choose_ground _ _ _ _) fun v hv => ?_
        split
        · exact ForkM.Triple.pure _ fun _ _ => trivial
        · exact ForkM.Triple.pure _ fun _ _ => trivial
        · exact ForkM.Triple.bind (gk_branch _ _ _ hv) fun _ =>
            ForkM.Triple.pure _ fun _ _ => trivial
  | terminal ρ => exact ForkM.Triple.pure _ fun _ _ => trivial

end StepGroundCFG

/-- **A CFG step keeps a path's choice symbols and grounded path condition.** From a `PathIn`
    path state whose drawn symbols are of indices from `n0` on (`ChoicesFrom`) and whose path
    condition is `PcGround`, at a configuration `BlockCfgIn` some names, every outcome of a step
    from the step input at a seed from `n0` on keeps `ChoicesFrom` and `PcGround`. -/
public theorem cfg_step_choicesFrom_pcGround {scfg : ExploreCfg} {F : Lambda.Factory CoreLParams}
    {B n : NameSet} {n0 : Nat} (g : Core.DetCFG) (fuel : Nat) (k : BlockConfig scfg)
    (st : PathState) (seed : Nat) (hs : PathIn scfg.pre B st) (hk : BlockCfgIn scfg F n k)
    (hseed : n0 ≤ seed) (hf : ChoicesFrom scfg.pre n0 st.choices) (hg : PcGround F st.pc) :
    ∀ o ∈ (cfgShape scfg g).step fuel k scfg (stepInput (cfgShape scfg g) k st seed),
      ChoicesFrom scfg.pre n0 o.2.choices ∧ PcGround F o.2.pc := by
  intro o ho
  have h := gk_stepInterpCFG (n0 := n0) fuel k hk (stepInput (cfgShape scfg g) k st seed)
    trivial ⟨hs.memo, hs.defFv, hf, hseed, hg⟩ o ho
  exact ⟨h.1.2.2.1, h.1.2.2.2.2⟩

/-- **A CFG step keeps the followed obligations known.** From a configuration `BlockCfgIn` the
    names a `PathIn` path state knows, at a seed at least its counter, every outcome of the step
    knows the names the obligations followed so far know, and the step's new obligations are
    `OblIn` and know only names the outcome knows. -/
public theorem cfg_step_oblKnown {c : ExploreCfg} {F : Lambda.Factory CoreLParams}
    {B : NameSet} {g : Core.DetCFG} {fuel : Nat} {k : BlockConfig c} {st : PathState}
    {seed : Nat} {os : List Obl} (hseed : st.next ≤ seed) (hk : BlockCfgIn c F (PathKnown B st) k)
    (hs : PathIn c.pre B st) (hos : OblKnown c.pre B st os) :
    ∀ o ∈ (cfgShape c g).step fuel k c (stepInput (cfgShape c g) k st seed),
      OblKnown c.pre B { o.2 with segment := [] } (os ++ o.2.segment.reverse) := by
  intro o ho
  obtain ⟨hP, hsub, -⟩ := fk_stepInterpCFG (B := B) (F := F) fuel k (stepInput _ k st seed) hk
    (hs.stepInput hseed (cfg_stepInput_types (g := g) hk hs.types)) o ho
  intro ob hob
  rcases List.mem_append.1 hob with h | h
  · exact ⟨(hos ob h).1, fun x hx => hsub x ((hos ob h).2 x hx)⟩
  · have h := List.mem_reverse.1 h
    have hch : ob.choices <:+ o.2.choices :=
      ((cfg_step_rel (R := ChSuf) g fuel k _).1 o ho).1 (fun _ h => by cases h) ob h
    obtain ⟨new, h1, h2⟩ := (cfg_step_rel (R := Grows) g fuel k _).1 o ho
    have hnew : o.2.segment = new := by rw [h1]; exact List.append_nil _
    rw [hnew] at h
    have hdf : ob.defs <:+ o.2.defs := (h2.mem_ext ob h).2
    exact ⟨hP.segment ob (hnew ▸ h), kn_suffix hch hdf⟩

end Core.SymExec
