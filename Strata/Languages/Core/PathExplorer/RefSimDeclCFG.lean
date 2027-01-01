/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PathExplorer.RefSimDropCFG
public import Strata.Languages.Core.PathExplorer.TreeRun.Step
public import Strata.Languages.Core.PathExplorerObligations
import all Strata.Languages.Core.PathExplorer.RefSimDropCFG
import all Strata.Languages.Core.PathExplorer.TreeRun.CFG
import all Strata.Languages.Core.PathExplorer.Typing.Core
import all Strata.Languages.Core.PathExplorer.Typing.CFG
import all Strata.Languages.Core.PathExplorer
import all Strata.Languages.Core.PathExplorerProps
import all Strata.DL.Imperative.InterpreterCFG

/-! # Every local a CFG path binds is declared on its way

A merge at block `j` of a CFG body leaves out the locals out of scope at `j` (`cfgOutOfScope`);
`cfg_outOfScope_dead` makes such a local dead from `j` on given a block `d0` that declares it and
reaches `j`. A path of the path explorer (`--vcgen symexec`) supplies that block: every variable
outside the body scopes `ts` that the path's store binds is declared by a block of `R` that reaches
the path's block (`CFGDeclsReach`). `CFGDeclsAt` is this invariant, with the path at a block of `R`,
or inside a block of `R` with the rest of that block's commands left to run. It holds at a start
whose store binds only body variables, and every CFG step keeps it (`cfg_step_declsAt`): a step
enters a block, runs a command of it, which binds only a variable the store binds or one the command
declares, a local of that block, or jumps along an edge of the CFG, which stays in `R` for a graph
the CFG type checker accepts (`CFGWellTypedWith`). A merge of two branches that read one base store
keeps it (`cfg_merge_declsAt`): the merged path continues at the then-branch's block, and its store
binds only variables the then-branch's store binds.
-/

namespace Core.SymExec

open Imperative Lambda TypeSpec

public section

/-- Every variable outside the scopes `ts` that the store `σ` binds is declared by a block of `R`
    that reaches `l` in `g`. -/
@[expose] def CFGDeclsReach (g : Core.DetCFG) (R : String → Prop) (ts : TypeScopes) (l : String)
    (σ : RStore Expression) : Prop :=
  ∀ x v, σ x = some v → ts.find? x = none →
    ∃ d bd, R d ∧ g.blocks.lookup d = some bd ∧ x ∈ WF.blockInitVars bd ∧
      ReflTrans (CFG.Jump g) d l

/-- A CFG path of `g` at a block `l` of `R`, inside block `l` with a suffix of its commands and
    its jump left to run, or finished, whose store is `CFGDeclsReach` at `l`. -/
@[expose] def CFGDeclsAt {c : ExploreCfg} (g : Core.DetCFG) (R : String → Prop) (ts : TypeScopes) :
    BlockConfig c → PathState → Prop
  | @ICFGConfig.atBlock _ _ _ (symLang c) g' l ρ, _ =>
    g' = g ∧ R l ∧
      CFGDeclsReach g R ts l (@IStore.get _ (symLang c) _ (@IEnv.store _ (symLang c) ρ))
  | @ICFGConfig.inBlock _ _ _ (symLang c) g' l cs tr ρ, _ =>
    g' = g ∧ R l ∧ (∃ b, g.blocks.lookup l = some b ∧ cs <:+ b.cmds ∧ tr = b.transfer) ∧
      CFGDeclsReach g R ts l (@IStore.get _ (symLang c) _ (@IEnv.store _ (symLang c) ρ))
  | @ICFGConfig.terminal _ _ _ (symLang c) _, _ => True

end -- public section

section Steps

variable {c : ExploreCfg}

/-- The store `σ'` binds only variables the store `σ` binds and the variables `xs`. -/
private def BindsWithin (σ σ' : RStore Expression) (xs : List CoreIdent) : Prop :=
  ∀ x v, σ' x = some v → (∃ u, σ x = some u) ∨ x ∈ xs

/-- Binding a variable `σ'` binds, or one of `xs`, keeps `BindsWithin`. -/
private theorem BindsWithin.update {σ σ' : RStore Expression} {xs : List CoreIdent}
    (h : BindsWithin σ σ' xs) {y : CoreIdent} (hy : (∃ u, σ y = some u) ∨ y ∈ xs)
    (w : Expression.Expr) : BindsWithin σ (RStore.update σ' y w) xs := by
  intro x v hx
  unfold RStore.update at hx
  split at hx
  · subst x; exact hy
  · exact h x v hx

/-- One base command binds only variables the store binds and the variable it declares. -/
private theorem binds_stepBase (fuel : Nat) (env : @IEnv Expression (symLang c))
    (base : Imperative.Cmd Expression) :
    letI := symLang c
    ForkM.Triple c (fun _ => True) (fun _ _ => True) (fun _ => True) (stepBase c fuel env base)
      (fun σ' _ => BindsWithin env.store.get σ'.get (Command.definedVars (.cmd base))) := by
  letI := symLang c
  have hrefl : BindsWithin env.store.get env.store.get (Command.definedVars (.cmd base)) :=
    fun _ v h => .inl ⟨v, h⟩
  refine stepBase_keeps fuel env base
    (fun σ' => BindsWithin env.store.get σ'.get (Command.definedVars (.cmd base))) hrefl
    (fun _ _ _ _ _ hb => ?_) (fun _ _ _ _ h hv => ?_) <;>
    show BindsWithin _ _ _ <;> rw [IStore.get_update]
  · subst hb
    exact hrefl.update
      (.inr (by simp [Command.definedVars, CmdExt.definedVars, Cmd.definedVars])) _
  · exact h.update (h _ _ hv) _

/-- A command step binds only variables the store binds and the variable the command
    declares. -/
private theorem binds_symStepCmd (fuel : Nat) (env : @IEnv Expression (symLang c))
    (cmd : Command) :
    ForkM.Triple c (fun _ => True) (fun _ _ => True) (fun _ => True) (symStepCmd c fuel env cmd)
      (fun k _ => (letI := symLang c;
        BindsWithin env.store.get k.getEnv.store.get (Command.definedVars cmd))) := by
  letI := symLang c
  cases cmd with
  | call _ _ _ => exact ForkM.Triple.throw _
  | cmd base =>
    show ForkM.Triple c _ _ _ (stepBase c fuel env base >>= fun store => pure _) _
    exact (binds_stepBase fuel env base).bind fun _ => ForkM.Triple.pure _ fun _ h => h

/-- Where one CFG step from `k` can continue: into the block `k` is at, with its environment;
    to the rest of the block `k` is in, with a store that binds only variables `k`'s binds and
    the variable the command run declares; to a target of its jump, with its environment; or to
    the end. -/
private def CFGStepsTo : BlockConfig c → BlockConfig c → Prop
  | @ICFGConfig.atBlock _ _ _ (symLang c) g t ρ, k' => ∃ b, g.blocks.lookup t = some b ∧
    k' = @ICFGConfig.inBlock _ _ _ (symLang c) g t b.cmds b.transfer ρ
  | @ICFGConfig.inBlock _ _ _ (symLang c) g t (cmd :: cs) tr ρ, k' => ∃ ρ',
    k' = @ICFGConfig.inBlock _ _ _ (symLang c) g t cs tr ρ' ∧
    BindsWithin (@IStore.get _ (symLang c) _ (@IEnv.store _ (symLang c) ρ))
      (@IStore.get _ (symLang c) _ (@IEnv.store _ (symLang c) ρ')) (Command.definedVars cmd)
  | @ICFGConfig.inBlock _ _ _ (symLang c) g _ [] tr ρ, k' =>
    (∃ t', t' ∈ tr.targets ∧ k' = @ICFGConfig.atBlock _ _ _ (symLang c) g t' ρ) ∨
      ∃ ρ', k' = @ICFGConfig.terminal _ _ _ (symLang c) ρ'
  | @ICFGConfig.terminal _ _ _ (symLang c) _, k' => ∃ ρ,
    k' = @ICFGConfig.terminal _ _ _ (symLang c) ρ

/-- One `stepInterpCFG` step from `k` continues only where `CFGStepsTo` says. -/
private theorem stepsTo_stepInterpCFG (fuel : Nat) (k : BlockConfig c) :
    ForkM.Triple c (fun _ => True) (fun _ _ => True) (fun _ => True)
      (@stepInterpCFG Expression String Command ForkM _ _ (symLang c) _ (forkEffects c) _ _ _
        (@StepCmdM.toStore Expression (symLang c) Command ForkM _ (symStepCmd c)) fuel k)
      (fun k' _ => CFGStepsTo k k') := by
  letI := symLang c
  cases k with
  | atBlock g t ρ =>
    simp only [stepInterpCFG]
    split
    · next b hb => exact ForkM.Triple.pure _ fun _ _ => ⟨b, hb, rfl⟩
    · exact ForkM.Triple.throw _
  | inBlock g t cs tr ρ =>
    cases cs with
    | cons cmd cs =>
      exact ((binds_symStepCmd fuel _ cmd).bind fun k =>
        ForkM.Triple.pure (Q := fun (σ' : @IStore Expression (symLang c)) _ =>
          BindsWithin ρ.store.get σ'.get (Command.definedVars cmd)) _
          fun _ h => h).bind fun _ => ForkM.Triple.pure _ fun _ h => ⟨_, rfl, h⟩
    | nil =>
      cases tr with
      | condGoto p lt lf md =>
        simp only [stepInterpCFG, InterpMeter.evalE_unmetered]
        split
        · split
          · exact ForkM.Triple.pure _ fun _ _ =>
              .inl ⟨lt, (TransferCmd.mem_targets_condGoto _ _ _ _ _).2 (.inl rfl), rfl⟩
          · exact ForkM.Triple.pure _ fun _ _ =>
              .inl ⟨lf, (TransferCmd.mem_targets_condGoto _ _ _ _ _).2 (.inr rfl), rfl⟩
          · exact (ForkM.Triple.branch _ _ _ (fun _ _ _ _ => trivial) fun _ _ _ _ _ _ _ =>
              ⟨trivial, trivial, trivial⟩).bind fun b => ForkM.Triple.pure _ fun _ _ =>
                .inl ⟨if b then lt else lf,
                  (TransferCmd.mem_targets_condGoto _ _ _ _ _).2 (by cases b <;> simp), rfl⟩
        · exact ForkM.Triple.throw _
      | nondetGoto lt lf md =>
        simp only [stepInterpCFG]
        refine (ForkM.Triple.choose (Q := fun _ _ => True) _ _ _ _ fun _ _ _ _ _ =>
          ⟨trivial, trivial, trivial⟩).bind
          fun _ => ?_
        split
        · exact ForkM.Triple.pure _ fun _ _ =>
              .inl ⟨lt, (TransferCmd.mem_targets_nondetGoto _ _ _ _).2 (.inl rfl), rfl⟩
        · exact ForkM.Triple.pure _ fun _ _ =>
              .inl ⟨lf, (TransferCmd.mem_targets_nondetGoto _ _ _ _).2 (.inr rfl), rfl⟩
        · exact (ForkM.Triple.branch _ _ _ (fun _ _ _ _ => trivial) fun _ _ _ _ _ _ _ =>
            ⟨trivial, trivial, trivial⟩).bind fun b => ForkM.Triple.pure _ fun _ _ =>
              .inl ⟨if b then lt else lf,
                  (TransferCmd.mem_targets_nondetGoto _ _ _ _).2 (by cases b <;> simp), rfl⟩
      | finish md => exact ForkM.Triple.pure _ fun _ _ => .inr ⟨ρ, rfl⟩
  | terminal ρ => exact ForkM.Triple.pure _ fun _ _ => ⟨ρ, rfl⟩

/-- `CFGDeclsReach` holds at every block that the block reaches. -/
private theorem CFGDeclsReach.reach {g : Core.DetCFG} {R : String → Prop} {ts : TypeScopes}
    {l l' : String} {σ : RStore Expression} (h : CFGDeclsReach g R ts l σ)
    (hl : ReflTrans (CFG.Jump g) l l') : CFGDeclsReach g R ts l' σ := by
  intro x v hx hts
  obtain ⟨d, bd, hd, hbd, hxd, hdl⟩ := h x v hx hts
  exact ⟨d, bd, hd, hbd, hxd, ReflTrans_Transitive _ _ _ _ hdl hl⟩

/-- Running a command of the block at `l`, of `R`, with a store that binds only variables the
    store binds and the variable the command declares, keeps `CFGDeclsReach` at `l`. -/
private theorem CFGDeclsReach.declare {g : Core.DetCFG} {R : String → Prop} {ts : TypeScopes}
    {l : String} {σ σ' : RStore Expression} (h : CFGDeclsReach g R ts l σ)
    (hl : R l) {b : Imperative.BasicBlock String Command Expression}
    (hb : g.blocks.lookup l = some b) {cmd : Command} (hc : cmd ∈ b.cmds)
    (hσ : BindsWithin σ σ' (Command.definedVars cmd)) : CFGDeclsReach g R ts l σ' := by
  intro x v hx hts
  rcases hσ x v hx with ⟨u, hu⟩ | hxc
  · exact h x u hu hts
  · exact ⟨l, b, hl, hb, List.mem_flatMap.2 ⟨_, hc, hxc⟩, .refl _⟩

end Steps

/-- **A CFG step keeps `CFGDeclsAt`.** For a graph `g` the CFG type checker accepts
    (`CFGWellTypedWith`, with reachable blocks `R`), every step of the CFG body `g`
    (`cfgShape`), from the step input of a path that is `CFGDeclsAt`, gives outcomes that are. -/
public theorem cfg_step_declsAt {c : ExploreCfg} {P : Program} {C : LContext CoreLParams}
    {ts : TypeScopes} {g : Core.DetCFG} {R : String → Prop} {Γ : String → TypeScopes}
    (hwt : CFGWellTypedWith P C ts g R Γ) :
    StepKeeps (cfgShape c g) (fun k st => CFGDeclsAt g R ts k st) := by
  letI := symLang c
  intro k st hk fuel seed _ o ho k' hk'
  have hto := (stepsTo_stepInterpCFG fuel k _ trivial trivial o ho).2.2 k' hk'
  show CFGDeclsAt g R ts k' { o.2 with segment := [] }
  cases k with
  | atBlock g' t ρ =>
    obtain ⟨rfl, hR, hD⟩ := hk
    obtain ⟨b, hb, rfl⟩ := hto
    exact ⟨rfl, hR, ⟨b, hb, List.suffix_refl _, rfl⟩, hD⟩
  | inBlock g' t cs tr ρ =>
    obtain ⟨rfl, hR, ⟨b, hb, hcs, htr⟩, hD⟩ := hk
    cases cs with
    | cons cmd cs =>
      obtain ⟨ρ', rfl, hσ⟩ := hto
      exact ⟨rfl, hR, ⟨b, hb, (List.suffix_cons _ _).trans hcs, htr⟩,
        hD.declare hR hb (hcs.subset List.mem_cons_self) hσ⟩
    | nil =>
      rcases hto with ⟨t', ht', rfl⟩ | ⟨ρ', rfl⟩
      · have hj : CFG.Jump g' t t' := ⟨b, hb, htr ▸ ht'⟩
        exact ⟨rfl, cfgWellTyped_jump_R hwt hR hj, hD.reach (.step _ _ _ hj (.refl _))⟩
      · trivial
  | terminal ρ =>
    obtain ⟨ρ', rfl⟩ := hto
    trivial

/-- Putting at the join of a configuration waiting there an environment whose store binds only
    variables the configuration's binds keeps `CFGDeclsAt`. -/
private theorem declsAt_setJoinEnv {c : ExploreCfg} {ts : TypeScopes} {g : Core.DetCFG}
    {R : String → Prop} {k : BlockConfig c} {st st' : PathState}
    {e0 e : @IEnv Expression (symLang c)} (h : CFGDeclsAt g R ts k st)
    (h0 : (cfgShape c g).merging.joinEnv k = some e0)
    (he : letI := symLang c; ∀ x v, e.store.get x = some v → ∃ u, e0.store.get x = some u) :
    CFGDeclsAt g R ts ((cfgShape c g).merging.setJoinEnv k e) st' := by
  cases k with
  | atBlock =>
    cases h0
    refine ⟨h.1, h.2.1, fun x v hx hts => ?_⟩
    obtain ⟨u, hu⟩ := he x v hx
    exact h.2.2 x u hu hts
  | inBlock => cases h0
  | terminal => trivial

/-- **A CFG merge keeps `CFGDeclsAt`.** The merge of two branches of a fork of the CFG body `g`
    that read one base store, whose then-branch is `CFGDeclsAt`, is. -/
public theorem cfg_merge_declsAt {c : ExploreCfg} {σ : Type} {ts : TypeScopes}
    {g : Core.DetCFG} {R : String → Prop} {j : Join} {n : Nat} {a b m : Entry (BlockConfig c) σ}
    {d u n' : Nat} (h : mergeBranches (cfgShape c g) j n a b = some (m, d, u, n'))
    (hbase : (letI := symLang c;
      ((cfgShape c g).env a.cfg).store.base = ((cfgShape c g).env b.cfg).store.base))
    (ha : CFGDeclsAt g R ts a.cfg a.st) : CFGDeclsAt g R ts m.cfg m.st := by
  letI := symLang c
  obtain ⟨ea, eb, em, st, ds, hea, heb, hm, -, hcfg, -⟩ := mergeBranches_eq h
  have henva : (cfgShape c g).env a.cfg = ea := cfgShape_env_joinEnv g hea
  have henvb : (cfgShape c g).env b.cfg = eb := cfgShape_env_joinEnv g heb
  obtain ⟨hda, hsa⟩ := cfgShape_dropAtJoin_sub g j.site ea
  obtain ⟨hdb, -⟩ := cfgShape_dropAtJoin_sub g j.site eb
  have hb' : ((cfgShape c g).merging.dropAtJoin j.site ea).store.base =
      ((cfgShape c g).merging.dropAtJoin j.site eb).store.base := by
    rw [hda, hdb, ← henva, ← henvb]; exact hbase
  -- The merged store binds only variables the then-branch's store binds.
  have hem : ∀ x v, em.store.get x = some v → ∃ u, ea.store.get x = some u := by
    intro x v hx
    obtain ⟨va, -, hva, -, -⟩ := mergeEnvs_get hm hb' hx
    exact ⟨va, hsa x va hva⟩
  obtain ⟨-, -, -, -, -, hget⟩ := nameJoinValues_spec n a.st.types b.st.types ds em st
  rw [hcfg]
  refine declsAt_setJoinEnv ha hea fun x v hx => ?_
  rcases hget x with he | ⟨-, w, -, -, -, hds, -⟩
  · rw [he] at hx; exact hem x v hx
  · obtain ⟨va, -, hva, -, -⟩ := mergeEnvs_diffs hm (x, w) hds
    exact ⟨va, hsa x va hva⟩

end Core.SymExec
