/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PathExplorer.TreeRun.Scope
public import Strata.Languages.Core.PathExplorerFresh
import all Strata.Languages.Core.PathExplorer.TreeRun.Step
import all Strata.Languages.Core.PathExplorer.TreeRun.Names
import all Strata.Languages.Core.PathExplorer.TreeRun.Tree
import all Strata.Languages.Core.PathExplorer.TreeRun.Scope
import all Strata.DL.Imperative.InterpreterConfig
import all Strata.DL.Imperative.Interpreter
import all Strata.DL.Imperative.InterpreterCFG
import all Strata.Languages.Core.SymExec
import all Strata.Languages.Core.PathExplorer
import all Strata.Languages.Core.PathExplorerComplete
import all Strata.Languages.Core.PathExplorerFresh
import Strata.Languages.Core.PathExplorerProps
import Strata.Languages.Core.SymExecProps

/-! # CFG bodies: tree shape, scoping and text

The steps of a CFG body (`cfgShape`) meet `StepGrows`, `StepRels` and `StepKnown` for
`BlockCfgIn`, and skip no check (all private), so the tree of a CFG procedure's run is shaped
(`exploreProcWith_cfg_treeShaped`), scoped and typed (`exploreProcWith_cfg_typed`,
`exploreProcWith_cfg_scoped`), and starts at the empty point (`exploreProcWith_cfg_rootEmpty`).
A nondeterministic jump draws a symbol and then branches on it: its outcomes record the same
new choice, so they still agree on their choices and definitions. The text the scoping needs of
the CFG is that its commands are `cmdOKA` and its conditional jumps `exprOKA`
(`CfgTextOKA`).
-/

namespace Core.SymExec

open Imperative Lambda

/-! ## One step -/

section Logic

variable {c : ExploreCfg} {R : PathState → PathState → Prop} [StepRel c R]

/-- Every outcome of `x` keeps the counter, the obligations, the choices and the definitions of
    one path state whose obligations are the start's. -/
private def Agrees {α : Type} (c : ExploreCfg) (x : ForkM α) : Prop :=
  ∀ st, ∃ st0 : PathState, st0.segment = st.segment ∧ ∀ o ∈ x c st, Keeps st0 o.2

/-- A computation that records nothing `Agrees`. -/
private theorem NoRec.agrees {α : Type} {x : ForkM α} (h : NoRec c x) : Agrees c x :=
  fun st => ⟨st, rfl, fun o ho => (h st trivial trivial o ho).2.1⟩

/-- A computation with at most one outcome, which keeps the obligations, followed by
    computations that record nothing, `Agrees`. -/
private theorem agrees_bind {α β : Type} {x : ForkM α} {f : α → ForkM β} (hx : Det c x)
    (hs : ∀ st, ∀ o ∈ x c st, o.2.segment = st.segment) (hf : ∀ a, NoRec c (f a)) :
    Agrees c (x >>= f) := by
  intro st
  show ∃ st0 : PathState, st0.segment = st.segment ∧ ∀ o ∈ ((x c st).flatMap fun (o, st') =>
      match o with
      | .ok a => f a c st'
      | .stop r => [(.stop r, st')]), Keeps st0 o.2
  have h := hx st
  have hm := hs st
  generalize x c st = l at h hm
  match l, h, hm with
  | [], _, _ => exact ⟨st, rfl, fun o ho => by simp at ho⟩
  | [(o, st')], _, hm =>
    refine ⟨st', hm _ List.mem_cons_self, fun o' ho' => ?_⟩
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at ho'
    cases o with
    | ok a => exact (hf a st' trivial trivial o' ho').2.1
    | stop r =>
      rw [List.mem_singleton] at ho'
      subst ho'
      exact ⟨rfl, rfl, rfl, rfl⟩

/-- `choose` keeps the obligations. -/
private theorem choose_segment (name : String) (F : Lambda.Factory CoreLParams)
    (σ : RStore Expression) (ty : Expression.Ty) :
    ∀ st, ∀ o ∈ (@InterpEffects.choose Expression (symLang c) ForkM (forkEffects c name) F σ ty)
      c st, o.2.segment = st.segment := by
  intro st o ho
  rw [choose_eq] at ho
  split at ho <;> (rw [List.mem_singleton] at ho; subst ho; rfl)

/-- One `stepInterpCFG` step is `Gr`, and either has at most one outcome or `Agrees`. -/
private theorem stepInterpCFG_ok (fuel : Nat) (k : BlockConfig c) :
    Gr R c (@stepInterpCFG Expression String Command ForkM _ _ (symLang c) _ (forkEffects c) _ _
        _ (@StepCmdM.toStore Expression (symLang c) Command ForkM _ (symStepCmd c)) fuel k) ∧
      (Det c (@stepInterpCFG Expression String Command ForkM _ _ (symLang c) _ (forkEffects c) _
          _ _ (@StepCmdM.toStore Expression (symLang c) Command ForkM _ (symStepCmd c)) fuel k) ∨
        Agrees c (@stepInterpCFG Expression String Command ForkM _ _ (symLang c) _
          (forkEffects c) _ _ _ (@StepCmdM.toStore Expression (symLang c) Command ForkM _
            (symStepCmd c)) fuel k)) := by
  have ofSh : ∀ {α : Type} {y : ForkM α}, Sh R c y → Gr R c y ∧ (Det c y ∨ Agrees c y) :=
    fun h => ⟨h.1, h.2.imp id NoRec.agrees⟩
  cases k with
  | atBlock g t ρ =>
    apply ofSh
    simp only [stepInterpCFG]
    split
    · exact (inert_pure _).sh
    · exact (inert_throw _).sh
  | inBlock g t cs tr ρ =>
    cases cs with
    | cons cmd cs =>
      exact ofSh (sh_bind_inert (sh_bind_inert (symStepCmd_ok fuel _ cmd) fun _ => inert_pure _)
        fun _ => inert_pure _)
    | nil =>
      cases tr with
      | condGoto p lt lf md =>
        apply ofSh
        simp only [stepInterpCFG, InterpMeter.evalE_unmetered]
        split
        · split
          · exact (inert_pure _).sh
          · exact (inert_pure _).sh
          · exact sh_bind_inert ⟨(branch_ok (R := R) _ _ _).1, Or.inr (branch_ok (R := R) _ _ _).2⟩
              fun _ => inert_pure _
        · exact (inert_throw _).sh
      | finish md => exact ofSh (inert_pure _).sh
      | nondetGoto lt lf md =>
        simp only [stepInterpCFG]
        have hch := choose_ok (c := c) (R := R) "" (@IEnv.factory _ (symLang c) ρ)
          (@IStore.get _ (symLang c) _ (@IEnv.store _ (symLang c) ρ))
          (HasBool.boolTy (P := Expression))
        have hk : ∀ v : Expression.Expr,
            Gr R c (match InterpLang.boolLit? (P := Expression) v with
              | some true => pure (@ICFGConfig.atBlock _ _ _ (symLang c) g lt ρ)
              | some false => pure (@ICFGConfig.atBlock _ _ _ (symLang c) g lf ρ)
              | none => do
                let b ← @InterpEffects.branch Expression (symLang c) ForkM (forkEffects c) _
                  (@IEnv.factory _ (symLang c) ρ)
                  (@IStore.get _ (symLang c) _ (@IEnv.store _ (symLang c) ρ)) v
                pure (@ICFGConfig.atBlock _ _ _ (symLang c) g (if b then lt else lf) ρ) :
              ForkM (BlockConfig c)) ∧
            NoRec c (match InterpLang.boolLit? (P := Expression) v with
              | some true => pure (@ICFGConfig.atBlock _ _ _ (symLang c) g lt ρ)
              | some false => pure (@ICFGConfig.atBlock _ _ _ (symLang c) g lf ρ)
              | none => do
                let b ← @InterpEffects.branch Expression (symLang c) ForkM (forkEffects c) _
                  (@IEnv.factory _ (symLang c) ρ)
                  (@IStore.get _ (symLang c) _ (@IEnv.store _ (symLang c) ρ)) v
                pure (@ICFGConfig.atBlock _ _ _ (symLang c) g (if b then lt else lf) ρ) :
              ForkM (BlockConfig c)) := fun v => by
          split
          · exact ⟨(inert_pure _).gr, (inert_pure _).noRec⟩
          · exact ⟨(inert_pure _).gr, (inert_pure _).noRec⟩
          · exact ⟨(branch_ok (R := R) _ _ _).1.bind fun _ => (inert_pure _).gr,
              (branch_ok (R := R) _ _ _).2.bind fun _ => (inert_pure _).noRec⟩
        exact ⟨hch.1.bind fun v => (hk v).1,
          Or.inr (agrees_bind hch.2 (choose_segment _ _ _ _) fun v => (hk v).2)⟩
  | terminal ρ => exact ofSh (inert_pure _).sh

end Logic

/-- **A CFG step, for every `StepRel`:** every outcome is related by `R` to the step's start,
    and a step with several outcomes gives them the counter, the obligations, the choices and
    the definitions of one path state whose obligations are the start's. -/
private theorem cfg_step_rel {scfg : ExploreCfg} {R : PathState → PathState → Prop}
    [StepRel scfg R] (g : Core.DetCFG) (fuel : Nat) (k : BlockConfig scfg) (st : PathState) :
    (∀ o ∈ (cfgShape scfg g).step fuel k scfg st, R st o.2) ∧
    (((cfgShape scfg g).step fuel k scfg st).length ≤ 1 ∨
      ∃ st0 : PathState, st0.segment = st.segment ∧
        ∀ o ∈ (cfgShape scfg g).step fuel k scfg st, o.2.next = st0.next ∧
          o.2.segment = st0.segment ∧ o.2.choices = st0.choices ∧ o.2.defs = st0.defs) := by
  obtain ⟨h1, h2⟩ := stepInterpCFG_ok (c := scfg) (R := R) fuel k
  exact ⟨fun o ho => (h1 st trivial trivial o ho).2.1, h2.imp (fun h => h st) fun h => h st⟩

/-- **A CFG body's steps grow the path** (`StepGrows`). -/
private theorem cfg_stepGrows {scfg : ExploreCfg} (g : Core.DetCFG) :
    StepGrows (cfgShape scfg g) := by
  intro fuel k st seed
  obtain ⟨h1, h2⟩ := cfg_step_rel (R := Grows) g fuel k (stepInput _ k st seed)
  exact ⟨h1, h2.imp_right fun ⟨_, hs, h⟩ o ho => (h o ho).2.1.trans hs⟩

/-- **A CFG body's steps meet `StepRels`**: every outcome of a step is related to the step's
    start by every `StepRel`, and the outcomes of one step agree on their choices and
    definitions. -/
private theorem cfg_stepRels {scfg : ExploreCfg} (g : Core.DetCFG) :
    StepRels (cfgShape scfg g) := by
  intro fuel k st
  refine ⟨fun R _ => (cfg_step_rel (R := R) g fuel k st).1, fun o ho o' ho' => ?_⟩
  rcases (cfg_step_rel (R := Grows) g fuel k st).2 with h | ⟨_, -, h⟩
  · rw [List.eq_of_length_le_one h ho ho']
    exact ⟨rfl, rfl⟩
  · exact ⟨(h o ho).2.2.1.trans (h o' ho').2.2.1.symm,
      (h o ho).2.2.2.trans (h o' ho').2.2.2.symm⟩

/-! ## CFG configurations -/

/-- A block's transfer is `exprOKA` at a conditional jump. -/
@[expose] public def transferOKA (pre : String) (F : Lambda.Factory CoreLParams) :
    TransferCmd String Expression → Bool
  | .condGoto p _ _ _ => exprOKA pre F p
  | .finish _ | .nondetGoto .. => true

/-- Every command of every block of `g` is `cmdOKA`, and every transfer `transferOKA`. -/
@[expose] public def CfgTextOKA (pre : String) (F : Lambda.Factory CoreLParams)
    (g : Core.DetCFG) : Prop :=
  ∀ lb ∈ g.blocks, lb.2.cmds.all (cmdOKA pre F) = true ∧ transferOKA pre F lb.2.transfer = true

section Known

variable {c : ExploreCfg} {F : Lambda.Factory CoreLParams} {B : NameSet}

/-- The CFG of a CFG configuration is `CfgTextOKA`, the commands and transfer it has still to
    run are `cmdOKA` and `transferOKA`, and its environment is `EnvIn c F n`. -/
@[expose] public def BlockCfgIn (c : ExploreCfg) (F : Lambda.Factory CoreLParams) (n : NameSet) :
    BlockConfig c → Prop
  | @ICFGConfig.atBlock _ _ _ (symLang c) g _ ρ => CfgTextOKA c.pre F g ∧ EnvIn c F n ρ
  | @ICFGConfig.inBlock _ _ _ (symLang c) g _ cs tr ρ =>
    CfgTextOKA c.pre F g ∧ cs.all (cmdOKA c.pre F) = true ∧ transferOKA c.pre F tr = true ∧
      EnvIn c F n ρ
  | @ICFGConfig.terminal _ _ _ (symLang c) ρ => EnvIn c F n ρ

/-- `BlockCfgIn` holds at every larger set of names. -/
public theorem BlockCfgIn.mono {n m : NameSet} (hnm : NameSubset n m) (hm : KnownFunctional m)
    {k : BlockConfig c} (h : BlockCfgIn c F n k) : BlockCfgIn c F m k := by
  cases k with
  | atBlock => exact ⟨h.1, h.2.mono hnm hm⟩
  | inBlock => exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.mono hnm hm⟩
  | terminal => exact EnvIn.mono h hnm hm

/-- One `stepInterpCFG` step from a configuration `BlockCfgIn` its counter gives configurations
    `BlockCfgIn` theirs. -/
private theorem fk_stepInterpCFG (fuel : Nat) (k : BlockConfig c) :
    Fk c B (fun n => BlockCfgIn c F n k)
      (@stepInterpCFG Expression String Command ForkM _ _ (symLang c) _ (forkEffects c) _ _ _
        (@StepCmdM.toStore Expression (symLang c) Command ForkM _ (symStepCmd c)) fuel k)
      (fun k' n => BlockCfgIn c F n k') := by
  cases k with
  | atBlock g t ρ =>
    simp only [stepInterpCFG]
    split
    · rename_i b hb
      refine ForkM.Triple.pure _ fun _ h => ?_
      have hb' := h.1 _ (List.mem_of_lookup_eq_some hb)
      exact ⟨h.1, hb'.1, hb'.2, h.2⟩
    · exact ForkM.Triple.throw _
  | inBlock g t cs tr ρ =>
    cases cs with
    | cons cmd cs =>
      refine ForkM.Triple.of_pre (fun _ h => (h : BlockCfgIn c F _ _).2.1) fun ht => ?_
      simp only [List.all_cons, Bool.and_eq_true] at ht
      let R : NameSet → Prop := fun _ => CfgTextOKA c.pre F g ∧ transferOKA c.pre F tr = true
      refine ForkM.Triple.bind (ForkM.Triple.bind (ForkM.Triple.conseq (fk_frame (B := B)
          (fk_symStepCmd fuel (@IEnv.mk _ (symLang c) (@IEnv.store _ (symLang c) ρ)
            (@IEnv.factory _ (symLang c) ρ)) cmd ht.1) (R := R) fun _ _ _ _ h => h)
          (fun _ h => ⟨h.2.2.2, h.1, h.2.2.1⟩) fun _ _ h => h) fun r =>
          ForkM.Triple.pure (Q := fun σ' st => EnvIn c F (PathKnown B st)
            (@IEnv.mk _ (symLang c) σ' (@IEnv.factory _ (symLang c) ρ)) ∧ R (PathKnown B st)) _
          fun _ h => ?_) fun σ' => ForkM.Triple.pure _ fun _ h => ⟨h.2.1, ht.2, h.2.2, h.1⟩
      obtain ⟨⟨σ'', rfl, h2⟩, h3⟩ := h
      exact ⟨h2, h3⟩
    | nil =>
      cases tr with
      | condGoto p lt lf md =>
        simp only [stepInterpCFG, InterpMeter.evalE_unmetered]
        split
        · rename_i v hv
          split
          · exact ForkM.Triple.pure _ fun _ h => ⟨h.1, h.2.2.2⟩
          · exact ForkM.Triple.pure _ fun _ h => ⟨h.1, h.2.2.2⟩
          · refine ForkM.Triple.bind (fk_branch (Pre := fun n => BlockCfgIn c F n
                (@ICFGConfig.inBlock _ _ _ (symLang c) g t [] (.condGoto p lt lf md) ρ)) _ _ _ ?_)
              fun _ => ForkM.Triple.pure _ fun _ h => ⟨h.1, h.2.2.2⟩
            exact fun _ h => (symEval_ok h.2.2.2 h.2.2.1 hv).1
        · exact ForkM.Triple.throw _
      | finish md => exact ForkM.Triple.pure _ fun _ h => h.2.2.2
      | nondetGoto lt lf md =>
        simp only [stepInterpCFG]
        refine ForkM.Triple.bind (fk_choose (fun _ _ h hk hn => BlockCfgIn.mono h hk hn) _ _ _ _
          fun _ _ mty h => by cases h; decide) fun v => ?_
        split
        · exact ForkM.Triple.pure _ fun _ h => ⟨h.2.1, h.2.2.2.2⟩
        · exact ForkM.Triple.pure _ fun _ h => ⟨h.2.1, h.2.2.2.2⟩
        · refine ForkM.Triple.bind (fk_branch (Pre := fun n =>
              (VarsIn c.pre n v ∧ ∃ k ty' nm, v = mkSym c.pre k ty' nm) ∧ BlockCfgIn c F n
                (@ICFGConfig.inBlock _ _ _ (symLang c) g t [] (.nondetGoto lt lf md) ρ)) _ _ _ ?_)
            fun _ => ForkM.Triple.pure _ fun _ h => ⟨h.2.1, h.2.2.2.2⟩
          exact fun _ h => h.1.1
  | terminal ρ => exact ForkM.Triple.pure _ fun _ h => h

/-- What a CFG configuration declares next: the head command of a block in progress, an `init`
    at a monotype. -/
private theorem cfg_declares_spec {g : Core.DetCFG} {k : BlockConfig c} {x : CoreIdent}
    {mty : LMonoTy} (h : (cfgShape c g).declares k = some (x, mty)) :
    ∃ g' l ty e md cs tr ρ,
      k = @ICFGConfig.inBlock _ _ _ (symLang c) g' l (.cmd (.init x ty e md) :: cs) tr ρ ∧
        ty.toMonoType? = some mty := by
  cases k with
  | inBlock g' l cs tr ρ =>
    cases cs with
    | cons cmd cs =>
      change initDecl? cmd = some (x, mty) at h
      cases cmd with
      | cmd base =>
        cases base with
        | init x' ty e md =>
          simp only [initDecl?, Option.map_eq_some_iff, Prod.mk.injEq] at h
          obtain ⟨τ, hτ, rfl, rfl⟩ := h
          exact ⟨_, _, _, _, _, _, _, _, rfl, hτ⟩
        | _ => cases h
      | call => cases h
    | nil => cases h
  | _ => cases h

/-- The step input of a `BlockCfgIn` configuration records only ground types when the path
    does. -/
private theorem cfg_stepInput_types {g : Core.DetCFG} {n : NameSet} {k : BlockConfig c}
    {st : PathState} {seed : Nat} (h : BlockCfgIn c F n k)
    (ht : ∀ (y : CoreIdent) (τ : LMonoTy), st.types[y]? = some τ → τ.IsGround) :
    ∀ (y : CoreIdent) (τ : LMonoTy), (stepInput (cfgShape c g) k st seed).types[y]? = some τ →
      τ.IsGround := by
  intro y τ hy
  simp only [stepInput] at hy
  split at hy
  · rename_i x mty hdec
    by_cases hyx : x = y
    · subst hyx
      rw [Std.TreeMap.getElem?_insert_self] at hy
      cases hy
      obtain ⟨g', l, ty, e, md, cs, tr, ρ, rfl, hm⟩ := cfg_declares_spec hdec
      have h1 := h.2.1
      simp only [List.all_cons, cmdOKA, Bool.and_eq_true] at h1
      exact tyG_ground h1.1.2 _ hm
    · rw [Std.TreeMap.getElem?_insert, ite_eq_right (mt Std.LawfulEqCmp.eq_of_compare hyx)] at hy
      exact ht y τ hy
  · exact ht y τ hy

end Known

/-- **A CFG body's steps meet `StepKnown`** for `BlockCfgIn`: from a configuration whose CFG and
    remaining commands and transfer pass the explorer's text checks and whose environment is in
    the names the path knows (`BlockCfgIn`), every outcome of a step knows the names of its path
    (`PathIn`), and a continuing outcome's configuration is `BlockCfgIn` those names. -/
private theorem cfg_stepKnown {c : ExploreCfg} (g : Core.DetCFG) :
    StepKnown (cfgShape c g) (BlockCfgIn c) := by
  intro F B fuel k st seed hseed hk hs o ho
  have h := fk_stepInterpCFG (B := B) (F := F) fuel k (stepInput _ k st seed) hk
    (hs.stepInput hseed (cfg_stepInput_types (g := g) hk hs.types)) o ho
  exact ⟨h.1, h.2.2⟩

/-! ## The checks no path reached -/

/-- The obligations for the checks of a CFG no path reached are closed. -/
private theorem blockCheckObls_closed (g : Core.DetCFG) : ∀ o ∈ blockCheckObls g, ClosedObl o := by
  have hc : ∀ (k : OblKind) (pcl l : String) (md : MetaData Expression),
      ClosedObl (unreachedObl k pcl l md) := by
    intro k pcl l md
    refine ⟨fun q hq => ?_, ?_, rfl⟩
    · simp only [unreachedObl, List.mem_singleton] at hq
      subst hq; exact freeVars_core_false
    · simp only [unreachedObl]
      split <;> first | exact freeVars_core_false | exact freeVars_core_true
  intro o ho
  simp only [blockCheckObls, List.mem_flatMap, List.mem_filterMap] at ho
  obtain ⟨_, -, c, -, hcm⟩ := ho
  split at hcm
  · cases hcm; exact hc _ _ _ _
  · cases hcm; exact hc _ _ _ _
  · cases hcm

/-! ## Procedures -/

/-- **The tree of a CFG procedure's run is shaped**: under the policy that never merges,
    `exploreProcWith` on a CFG body gives a `TreeShaped` tree with no merged continuations. -/
public theorem exploreProcWith_cfg_treeShaped {σ : Type} (cfg : ExploreCfg)
    (maxSteps runFuel : Nat) (F : Lambda.Factory CoreLParams) (p : Procedure)
    (cl : ExplorerClient σ) (start? : Option σ) (extraNames : List String) (tag : String)
    (free : Bool) {g : Core.DetCFG} {opq : Bool} (hb : p.body = .cfg g opq) :
    TreeShaped (exploreProcWith cfg maxSteps runFuel F p cl start? extraNames tag
        (pol := .never) (procNamesFree := free)).result.nodes ∧
      NoCont (exploreProcWith cfg maxSteps runFuel F p cl start? extraNames tag
        (pol := .never) (procNamesFree := free)).result.nodes := by
  unfold exploreProcWith
  simp only [hb]
  rw [addUnreached_nodes]
  exact exploreWith_treeShaped (cfg_stepGrows _) rfl

/-- **The run of a CFG procedure is typed** (`RunTyped`, for the run's symbol prefix): under the
    policy that never merges, for a factory meeting the conditions of evaluator soundness, a
    procedure none of whose names the run's symbols could take (`ProcNamesFree`), with formals
    of ground types, and a wrapped CFG (`wrapCFG`) that is `CfgTextOKA` for the run's prefix. -/
public theorem exploreProcWith_cfg_typed {σ : Type} (cfg : ExploreCfg)
    (maxSteps runFuel : Nat) (F : Lambda.Factory CoreLParams) (p : Procedure)
    (cl : ExplorerClient σ) (start? : Option σ) (extraNames : List String) (tag : String)
    (free : Bool) {g : Core.DetCFG} {opq : Bool} (hb : p.body = .cfg g opq)
    (hF : ExplorerFactoryOK F) (hfree : ProcNamesFree free p)
    (hsig : ∀ xt ∈ procFormals p, xt.2.IsGround)
    (htext : CfgTextOKA (procCfg cfg p extraNames tag free).pre F
      (wrapCFG g ((procPres p).map CmdExt.cmd) ((procPosts p).map CmdExt.cmd))) :
    RunTyped (procCfg cfg p extraNames tag free).pre
      (exploreProcWith cfg maxSteps runFuel F p cl start? extraNames tag
        (pol := .never) (procNamesFree := free)).result.nodes
      (exploreProcWith cfg maxSteps runFuel F p cl start? extraNames tag
        (pol := .never) (procNamesFree := free)).result.unreached := by
  obtain ⟨B, hB, hBb, hE⟩ := procStart_known cfg p extraNames tag hfree hsig hF
  unfold exploreProcWith
  simp only [hb]
  refine addUnreached_typed ?_ (blockCheckObls_closed _)
  exact exploreWith_scoped (cfg_stepRels _) (cfg_stepKnown _) (fun _ _ _ h => absurd h
    List.not_mem_nil) (B := B) rfl rfl rfl rfl rfl (MemoSound.empty _) hB hBb ⟨htext, hE⟩
    (procTypes_ground p hsig)

/-- **The tree of a CFG procedure's run is scoped** (`TreeScoped`, for the run's symbol prefix),
    under the conditions of `exploreProcWith_cfg_typed`. -/
public theorem exploreProcWith_cfg_scoped {σ : Type} (cfg : ExploreCfg)
    (maxSteps runFuel : Nat) (F : Lambda.Factory CoreLParams) (p : Procedure)
    (cl : ExplorerClient σ) (start? : Option σ) (extraNames : List String) (tag : String)
    (free : Bool) {g : Core.DetCFG} {opq : Bool} (hb : p.body = .cfg g opq)
    (hF : ExplorerFactoryOK F) (hfree : ProcNamesFree free p)
    (hsig : ∀ xt ∈ procFormals p, xt.2.IsGround)
    (htext : CfgTextOKA (procCfg cfg p extraNames tag free).pre F
      (wrapCFG g ((procPres p).map CmdExt.cmd) ((procPosts p).map CmdExt.cmd))) :
    TreeScoped (procCfg cfg p extraNames tag free).pre
      (exploreProcWith cfg maxSteps runFuel F p cl start? extraNames tag
        (pol := .never) (procNamesFree := free)).result.nodes :=
  (exploreProcWith_cfg_typed cfg maxSteps runFuel F p cl start? extraNames tag free hb hF hfree
    hsig htext).treeScoped

/-- **The root of a CFG procedure's run starts at the empty point**, under the policy that never
    merges. -/
public theorem exploreProcWith_cfg_rootEmpty {σ : Type} (cfg : ExploreCfg)
    (maxSteps runFuel : Nat) (F : Lambda.Factory CoreLParams) (p : Procedure)
    (cl : ExplorerClient σ) (start? : Option σ) (extraNames : List String) (tag : String)
    (free : Bool) {g : Core.DetCFG} {opq : Bool} (hb : p.body = .cfg g opq) :
    ∀ n, (exploreProcWith cfg maxSteps runFuel F p cl start? extraNames tag
        (pol := .never) (procNamesFree := free)).result.nodes[0]? = some n →
      n.startSnap = ([], []) := by
  unfold exploreProcWith
  simp only [hb]
  rw [addUnreached_nodes]
  exact exploreWith_rootEmpty rfl

end Core.SymExec
