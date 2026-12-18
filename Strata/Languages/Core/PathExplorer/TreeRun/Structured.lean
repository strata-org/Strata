/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PathExplorer.TreeRun.Scope
public import Strata.Languages.Core.PathExplorerFresh
public import Strata.Languages.Core.SymExecTreeProps
public import Strata.Languages.Core.PathExplorer.OblRun
public import Strata.Languages.Core.PathExplorer.Triple
public import Strata.Languages.Core.Interpreter
public import Strata.Transform.DefInlineRewriteCorrect
import all Strata.Languages.Core.PathExplorer.TreeRun.Step
import all Strata.Languages.Core.PathExplorer.TreeRun.Names
import all Strata.Languages.Core.PathExplorer.TreeRun.Tree
import all Strata.Languages.Core.PathExplorer.TreeRun.Scope
import all Strata.DL.Imperative.InterpreterConfig
import all Strata.DL.Imperative.Interpreter
import all Strata.Languages.Core.SymExec
import all Strata.Languages.Core.PathExplorer
import all Strata.Languages.Core.PathExplorerCoverage
import all Strata.Languages.Core.PathExplorerComplete
import all Strata.Languages.Core.PathExplorerObligations
import all Strata.Languages.Core.PathExplorerFresh
import all Strata.Languages.Core.SymExecProps
import all Strata.Languages.Core.PathExplorer.RefSimCmd
import all Strata.Languages.Core.PathExplorer.RefSimStructured
import all Strata.DL.Imperative.Stmt
import all Strata.Languages.Core.InterpreterEvalSound
import Strata.Languages.Core.PathExplorerProps
import Strata.DL.Imperative.StmtProps
import Strata.Util.StateMProps
import Strata.DL.Lambda.LExprWFProps
import Strata.Util.ListUtilsProps

/-! # Structured bodies: tree shape, scoping and text

The steps of a structured body (`structuredShape`) meet `StepGrows`, `StepRels` and `StepKnown`
for `CfgIn`, and skip only closed checks (all private), so the tree of a structured procedure's
run is shaped (`exploreProcWith_structured_treeShaped`), scoped and typed
(`exploreWith_structured_scoped`, `exploreProcWith_structured_typed`,
`exploreProcWith_structured_scoped`), and starts at the empty point
(`exploreProcWith_structured_rootEmpty`). The conditions on the statements these results take,
that every free variable is annotated (`stmtAnn`) and that annotations are ground and operators
are at instances of the factory's functions (`stmtGT`), give `BlockOKA` (`blockOKA_of`).
-/

namespace Core.SymExec

open Imperative Lambda

/-! ## One step -/

section Logic

variable {c : ExploreCfg} {R : PathState → PathState → Prop} [StepRel c R]

/-- One `stepInterp` step is `Gr`, and either has at most one outcome or records nothing. -/
private theorem stepInterp_ok (fuel : Nat) (k : StmtConfig c) :
    Sh R c (@stepInterp Expression Command ForkM _ _ _ (symLang c) _ _ (forkEffects c) _ _
        (symStepCmd c) fuel k) := by
  induction k with
  | stmt stmt env =>
    cases stmt with
    | cmd cmd => exact symStepCmd_ok fuel env cmd
    | block l body md => exact (inert_pure _).sh
    | ite g t e md => exact sh_bind_inert (resolveGuard_ok fuel env g) fun _ => inert_pure _
    | loop g m i body md => exact sh_bind_inert (resolveGuard_ok fuel env g) fun _ => inert_pure _
    | exit l md => exact (inert_pure _).sh
  | stmts ss env =>
    match ss with
    | [] => exact (inert_pure _).sh
    | [s] => exact (inert_pure _).sh
    | s :: s' :: rest => exact (inert_pure _).sh
  | terminal => exact (inert_pure _).sh
  | exiting => exact (inert_pure _).sh
  | seq inner rest ih =>
    cases inner with
    | terminal env => exact (inert_pure _).sh
    | exiting l env => exact (inert_pure _).sh
    | _ => exact sh_bind_inert ih fun _ => inert_pure _
  | seqs inner k ih =>
    cases inner with
    | terminal env => cases k <;> exact (inert_pure _).sh
    | exiting l env => cases k <;> exact (inert_pure _).sh
    | _ => exact sh_bind_inert ih fun i => by cases i <;> exact inert_pure _
  | block label frame inner ih =>
    cases inner with
    | terminal env => exact (inert_pure _).sh
    | exiting l env =>
      show Sh R c (if label = some l then pure _ else pure _)
      split
      · exact (inert_pure _).sh
      · exact (inert_pure _).sh
    | _ => exact sh_bind_inert ih fun _ => inert_pure _

end Logic

/-- **A structured step, for every `StepRel`:** every outcome is related by `R` to the step's
    start, and a step with several outcomes keeps the counter, the obligations, the choices and
    the definitions. -/
private theorem structured_step_rel {scfg : ExploreCfg} {R : PathState → PathState → Prop}
    [StepRel scfg R] (fuel : Nat) (k : StmtConfig scfg) (st : PathState) :
    (∀ o ∈ (structuredShape scfg).step fuel k scfg st, R st o.2) ∧
    (((structuredShape scfg).step fuel k scfg st).length ≤ 1 ∨
      ∀ o ∈ (structuredShape scfg).step fuel k scfg st, o.2.next = st.next ∧
        o.2.segment = st.segment ∧ o.2.choices = st.choices ∧ o.2.defs = st.defs) := by
  obtain ⟨h1, h2⟩ := stepInterp_ok (c := scfg) (R := R) fuel k
  exact ⟨fun o ho => (h1 st trivial trivial o ho).2.1,
    h2.imp (fun h => h _) fun h o ho => (h st trivial trivial o ho).2.1⟩

/-- **A structured body's steps grow the path** (`StepGrows`). -/
private theorem structured_stepGrows {scfg : ExploreCfg} : StepGrows (structuredShape scfg) := by
  intro fuel k st seed
  obtain ⟨h1, h2⟩ := structured_step_rel (R := Grows) fuel k (stepInput _ k st seed)
  exact ⟨h1, h2.imp_right fun h o ho => (h o ho).2.1⟩

/-- **A structured body's steps meet `StepRels`.** -/
private theorem structured_stepRels {scfg : ExploreCfg} : StepRels (structuredShape scfg) := by
  intro fuel k st
  refine ⟨fun R _ => (structured_step_rel (R := R) fuel k st).1, fun o ho o' ho' => ?_⟩
  rcases (structured_step_rel (R := Grows) fuel k st).2 with h | h
  · rw [List.eq_of_length_le_one h ho ho']
    exact ⟨rfl, rfl⟩
  · exact ⟨(h o ho).2.2.1.trans (h o' ho').2.2.1.symm, (h o ho).2.2.2.trans (h o' ho').2.2.2.symm⟩

/-! ## Structured configurations -/

section Known

variable {c : ExploreCfg} {B : NameSet}

/-- The statements a structured configuration has still to run mention no name with the symbol
    prefix, and every store it holds (each environment's and each block's parent store) is
    `StoreIn pre n` under a well-formed factory. -/
@[expose] public def CfgIn (c : ExploreCfg) (F : Lambda.Factory CoreLParams) (n : NameSet) :
    StmtConfig c → Prop
  | @IConfig.stmt _ (symLang c) _ s ρ => Stmt.allSubstmts (stmtOKA c.pre F) s = true ∧
      EnvIn c F n ρ
  | @IConfig.stmts _ (symLang c) _ ss ρ => BlockOKA c.pre F ss ∧ EnvIn c F n ρ
  | @IConfig.terminal _ (symLang c) _ ρ => EnvIn c F n ρ
  | @IConfig.exiting _ (symLang c) _ _ ρ => EnvIn c F n ρ
  | @IConfig.block _ (symLang c) _ _ fr inner =>
    StoreIn c.pre n (@IStore.get _ (symLang c) _ (@ScopeFrame.parent _ (symLang c) fr)) ∧
      CfgIn c F n inner
  | @IConfig.seq _ (symLang c) _ inner rest => CfgIn c F n inner ∧ BlockOKA c.pre F rest
  | @IConfig.seqs _ (symLang c) _ inner _ => CfgIn c F n inner

/-- `CfgIn` holds at every larger counter. -/
theorem CfgIn.mono {n m : NameSet} (hnm : NameSubset n m) (hm : KnownFunctional m) :
    ∀ {k : StmtConfig c}, CfgIn c F n k → CfgIn c F m k := by
  intro k
  induction k with
  | stmt => exact fun h => ⟨h.1, h.2.mono hnm hm⟩
  | stmts => exact fun h => ⟨h.1, h.2.mono hnm hm⟩
  | terminal => exact fun h => EnvIn.mono h hnm hm
  | exiting => exact fun h => EnvIn.mono h hnm hm
  | block _ _ _ ih => exact fun h => ⟨h.1.mono hnm, ih h.2⟩
  | seq _ _ ih => exact fun h => ⟨ih h.1, h.2⟩
  | seqs _ _ ih => exact fun h => ih h

/-- The statement a `CfgIn` configuration runs next is `stmtOKA` throughout. -/
private theorem cfgIn_deepest {n : NameSet} :
    ∀ {k : StmtConfig c} {s : Statement} {env : @IEnv Expression (symLang c)}, CfgIn c F n k →
      deepest k = (letI := symLang c; .stmt s env) →
        Stmt.allSubstmts (stmtOKA c.pre F) s = true := by
  letI := symLang c
  intro k
  induction k with
  | stmt s' e =>
    intro s env h hd
    simp only [deepest, IConfig.stmt.injEq] at hd
    obtain ⟨rfl, -⟩ := hd
    exact h.1
  | block _ _ _ ih => exact fun h hd => ih h.2 (by simpa only [deepest] using hd)
  | seq _ _ ih => exact fun h hd => ih h.1 (by simpa only [deepest] using hd)
  | seqs _ _ ih => exact fun h hd => ih h (by simpa only [deepest] using hd)
  | _ => intro s env _ hd; simp [deepest] at hd

/-- The step input of a `CfgIn` configuration records only ground types when the path does. -/
private theorem stepInput_types {n : NameSet} {k : StmtConfig c} {st : PathState} {seed : Nat}
    (h : CfgIn c F n k) (ht : ∀ (y : CoreIdent) (τ : LMonoTy), st.types[y]? = some τ → τ.IsGround) :
    ∀ (y : CoreIdent) (τ : LMonoTy), (stepInput (structuredShape c) k st seed).types[y]? = some τ →
      τ.IsGround := by
  intro y τ hy
  simp only [stepInput] at hy
  split at hy
  · rename_i x mty hdec
    by_cases hyx : x = y
    · subst hyx
      rw [Std.TreeMap.getElem?_insert_self] at hy
      cases hy
      obtain ⟨ty0, e, md, env, hd, hm⟩ := declares_spec hdec
      have h1 := cfgIn_deepest h hd
      rw [Stmt.allSubstmts_cmd] at h1
      simp only [stmtOKA, cmdOKA, Bool.and_eq_true] at h1
      exact tyG_ground h1.2 _ hm
    · rw [Std.TreeMap.getElem?_insert, ite_eq_right (mt Std.LawfulEqCmp.eq_of_compare hyx)] at hy
      exact ht y τ hy
  · exact ht y τ hy

/-- Dropping names keeps `StoreIn`. -/
private theorem storeIn_dropVars {pre : String} {n : NameSet} {σ : RStore Expression}
    (D : List CoreIdent) (h : StoreIn pre n σ) : StoreIn pre n (RStore.dropVars D σ) := by
  intro x v hv
  unfold RStore.dropVars at hv
  split at hv
  · cases hv
  · exact h x v hv

/-- Projecting onto the names of a parent store keeps `StoreIn`. -/
private theorem storeIn_project {pre : String} {n : NameSet} {σ : RStore Expression}
    (σp : RStore Expression) (h : StoreIn pre n σ) :
    StoreIn pre n (RStore.project σp σ) := by
  intro x v hv
  unfold RStore.project at hv
  split at hv
  · exact h x v hv
  · cases hv

/-- The store after leaving a block is `StoreValsGround` when the inner store is. -/
private theorem valsG_exit {F : Lambda.Factory CoreLParams}
    (fr : @ScopeFrame Expression (symLang c))
    (σ : @IStore Expression (symLang c)) (h : StoreValsGround F (@IStore.get _ (symLang c) _ σ)) :
    StoreValsGround F (@IStore.get _ (symLang c) _ (@ScopeFrame.exit _ (symLang c) _ fr σ)) := by
  letI := symLang c
  unfold ScopeFrame.exit
  split
  · rw [IStore.get_drop]
    intro x v hv
    unfold RStore.dropVars at hv
    split at hv
    · cases hv
    · exact h x v hv
  · rw [IStore.get_ofStore]
    intro x v hv
    unfold RStore.project at hv
    split at hv
    · exact h x v hv
    · cases hv

/-- The store after leaving a block is `StoreIn` when the inner store is. -/
private theorem storeIn_exit {n : NameSet} (fr : @ScopeFrame Expression (symLang c))
    (σ : @IStore Expression (symLang c))
    (h : StoreIn c.pre n (@IStore.get _ (symLang c) _ σ)) :
    StoreIn c.pre n (@IStore.get _ (symLang c) _ (@ScopeFrame.exit _ (symLang c) _ fr σ)) := by
  letI := symLang c
  unfold ScopeFrame.exit
  split
  · rw [IStore.get_drop]; exact storeIn_dropVars _ h
  · rw [IStore.get_ofStore]; exact storeIn_project _ h

/-- One `stepInterp` step from a configuration `CfgIn` its counter gives configurations
    `CfgIn` theirs. -/
private theorem fk_stepInterp (fuel : Nat) (k : StmtConfig c) :
    Fk c B (fun n => CfgIn c F n k)
      (@stepInterp Expression Command ForkM _ _ _ (symLang c) _ _ (forkEffects c) _ _
        (symStepCmd c) fuel k)
      (fun k' n => CfgIn c F n k') := by
  induction k with
  | stmt stmt env =>
    cases stmt with
    | cmd cmd =>
      refine ForkM.Triple.of_pre (fun n h => h.1) fun ht => ?_
      rw [Stmt.allSubstmts_cmd] at ht
      exact ForkM.Triple.conseq (fk_symStepCmd fuel env cmd ht) (fun _ h => h.2)
        fun _ _ ⟨_, h1, h2⟩ => h1 ▸ h2
    | block l body md =>
      refine ForkM.Triple.pure _ fun n h => ?_
      obtain ⟨h1, h2⟩ := h
      rw [Stmt.allSubstmts_block, Bool.and_eq_true] at h1
      exact ⟨h2.1, h1.2, h2⟩
    | ite g t e md =>
      refine ForkM.Triple.of_pre (fun n h => h.1) fun ht => ?_
      rw [Stmt.allSubstmts_ite, Bool.and_eq_true, Bool.and_eq_true] at ht
      refine ForkM.Triple.bind (fk_resolveGuard
          (fun _ _ h hk hn => CfgIn.mono h hk hn) fuel env g ht.1
        fun _ h => h.2) fun b => ForkM.Triple.pure _ fun n h => ?_
      refine ⟨h.2.1, ?_, h.2⟩
      split
      · exact ht.2.1
      · exact ht.2.2
    | loop g m i body md =>
      refine ForkM.Triple.of_pre (fun n h => h.1)
        fun ht => ?_
      have ht' := ht
      rw [Stmt.allSubstmts_loop, Bool.and_eq_true] at ht'
      refine ForkM.Triple.bind (fk_resolveGuard
          (fun _ _ h hk hn => CfgIn.mono h hk hn) fuel env g ht'.1
        fun _ h => h.2) fun b => ForkM.Triple.pure _ fun n h => ?_
      split
      · exact ⟨⟨h.2.1, ht'.2, h.2⟩, by simp [BlockOKA, Block.allSubstmts_cons, ht,
          Block.allSubstmts_nil]⟩
      · exact h.2
    | exit l md => exact ForkM.Triple.pure _ fun _ h => h.2
  | stmts ss env =>
    match ss with
    | [] => exact ForkM.Triple.pure _ fun _ h => h.2
    | [s] =>
      refine ForkM.Triple.pure _ fun n h => ?_
      have h1 := h.1
      simp only [BlockOKA, Block.allSubstmts_cons, Bool.and_eq_true] at h1
      exact ⟨h1.1, h.2⟩
    | s :: s' :: rest =>
      refine ForkM.Triple.pure _ fun n h => ?_
      have h1 := h.1
      simp only [BlockOKA, Block.allSubstmts_cons, Bool.and_eq_true] at h1
      exact ⟨⟨h1.1, h.2⟩, by simp [BlockOKA, Block.allSubstmts_cons, h1.2]⟩
  | terminal => exact ForkM.Triple.pure _ fun _ h => h
  | exiting => exact ForkM.Triple.pure _ fun _ h => h
  | seq inner rest ih =>
    cases inner with
    | terminal env => exact ForkM.Triple.pure _ fun _ h => ⟨h.2, h.1⟩
    | exiting l env => exact ForkM.Triple.pure _ fun _ h => h.1
    | _ =>
      exact ForkM.Triple.bind (fk_frame ih (R := fun _ => BlockOKA c.pre F rest) fun _ _ _ _ h => h)
        fun _ => ForkM.Triple.pure _ fun _ h => h
  | seqs inner k ih =>
    cases inner with
    | terminal env => cases k <;> exact ForkM.Triple.pure _ fun _ h => ⟨Block.allSubstmts_nil _, h⟩
    | exiting l env => cases k <;> exact ForkM.Triple.pure _ fun _ h => h
    | _ =>
      refine ForkM.Triple.bind ih fun i => ?_
      cases i <;> exact ForkM.Triple.pure _ fun _ h => h
  | block label frame inner ih =>
    cases inner with
    | terminal env =>
      exact ForkM.Triple.pure _ fun _ h => ⟨storeIn_exit frame _ h.2.1, h.2.2.1, h.2.2.2.1,
          h.2.2.2.2.1,
        valsG_exit frame _ h.2.2.2.2.2⟩
    | exiting l env =>
      show Fk c B _ (if label = some l then pure _ else pure _) _
      split
      · exact ForkM.Triple.pure _ fun _ h => ⟨storeIn_exit frame _ h.2.1, h.2.2.1, h.2.2.2.1,
          h.2.2.2.2.1,
        valsG_exit frame _ h.2.2.2.2.2⟩
      · exact ForkM.Triple.pure _ fun _ h => ⟨storeIn_exit frame _ h.2.1, h.2.2.1, h.2.2.2.1,
          h.2.2.2.2.1,
        valsG_exit frame _ h.2.2.2.2.2⟩
    | _ =>
      refine ForkM.Triple.bind (ForkM.Triple.conseq (fk_frame ih (R := fun n => StoreIn c.pre n
          (@IStore.get _ (symLang c) _ (@ScopeFrame.parent _ (symLang c) frame)))
          fun _ _ h _ hn => hn.mono h) (fun _ h => ⟨h.2, h.1⟩) fun _ _ h => h)
        fun _ => ForkM.Triple.pure _ fun _ h => ⟨?_, h.1⟩
      rw [record_parent]; exact h.2

end Known

/-- **A structured step keeps what a path knows** (`PathIn`, `CfgIn`): every outcome is
    `PathIn`, a continuing outcome's configuration is `CfgIn` the names the outcome knows, and
    the outcome knows every name the start knows. -/
private theorem structured_step_known {c : ExploreCfg} {B : NameSet} (fuel : Nat) (k : StmtConfig c)
    (st : PathState) (hk : CfgIn c F (PathKnown B st) k) (hs : PathIn c.pre B st) :
    ∀ o ∈ (structuredShape c).step fuel k c st,
      PathIn c.pre B o.2 ∧ (∀ k', o.1 = .ok k' → CfgIn c F (PathKnown B o.2) k') ∧
        NameSubset (PathKnown B st) (PathKnown B o.2) :=
  fun o ho =>
    have ⟨h1, h2, h3⟩ := fk_stepInterp fuel k st hk hs o ho
    ⟨h1, h3, h2⟩

/-- **A structured body's steps meet `StepKnown`** for `CfgIn`. -/
private theorem structured_stepKnown {c : ExploreCfg} :
    StepKnown (structuredShape c) (CfgIn c) := by
  intro F B fuel k st seed hseed hk hs o ho
  have h := structured_step_known (B := B) fuel k (stepInput _ k st seed) hk
    (hs.stepInput hseed (stepInput_types hk hs.types)) o ho
  exact ⟨h.1, h.2.1⟩

/-! ## Scoping -/

/-- A dead-branch obligation of an `if` step is closed: its path condition is the one literal
    entry naming the dead branch, its condition is literal, and it has no definitions. -/
private theorem deadBranchObls_form {scfg : ExploreCfg} (c : StmtConfig scfg)
    (outs : Outcomes (StmtConfig scfg)) :
    ∀ o ∈ deadBranchObls c outs, ClosedObl o := by
  intro o ho
  unfold deadBranchObls at ho
  split at ho
  · dsimp only at ho
    split at ho
    · cases ho
    · simp only [List.mem_flatMap, List.mem_append, List.mem_map] at ho
      obtain ⟨_, -, ho⟩ := ho
      rcases ho with ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩ <;>
        refine ⟨fun q hq => ?_, by simp [Core.false, Core.true, LExpr.boolConst], rfl⟩ <;>
        rcases List.mem_singleton.1 hq with rfl <;> exact freeVars_core_false
  · cases ho

/-- **The explorer's tree over a structured body is scoped** (`TreeScoped`): under the policy
    that never merges, from a start with no open joins, no choices, definitions,
    path condition or obligations, an empty memo, and a configuration `CfgIn` a set `B` of
    annotated names that gives each name one annotation, below the start's counter. -/
public theorem exploreWith_structured_scoped {scfg : ExploreCfg} {σ : Type} {maxSteps : Nat}
    {start : Entry (StmtConfig scfg) σ} {cl : ExplorerClient σ} {proc : String} {B : NameSet}
    (hj : start.joins = []) (hpc : start.st.pc = [])
    (hch : start.st.choices = []) (hdefs : start.st.defs = []) (hseg : start.st.segment = [])
    (hmemo : MemoSound start.st.memo start.st.defs) (hB : KnownFunctional B)
    (hBb : ∀ p, B p → ∃ k < start.st.next, ∃ nm, p.1 = symIdent scfg.pre k nm)
    {F : Lambda.Factory CoreLParams} (hk : CfgIn scfg F (PathKnown B start.st) start.cfg)
    (htypes : ∀ (y : CoreIdent) (τ : LMonoTy), start.st.types[y]? = some τ → τ.IsGround) :
    RunTyped scfg.pre
      (exploreWith (structuredShape scfg) maxSteps start cl .never proc).result.nodes
      (exploreWith (structuredShape scfg) maxSteps start cl .never proc).result.unreached :=
  exploreWith_scoped structured_stepRels structured_stepKnown deadBranchObls_form hj hpc hch hdefs
    hseg hmemo hB hBb hk htypes

/-! ### The checks no path reached -/

section MapInv

variable {σ : Type} (I : σ → Prop) (mc : Command → StateM σ Command)

mutual
/-- Mapping a statement with `pure` on expressions and a command step that keeps `I` keeps
    `I`. -/
private theorem stmt_mapExprM_inv (hm : ∀ c s, I s → I ((mc c) s).2) (s : Statement) (st : σ)
    (hs : I st) :
    I ((Stmt.mapExprM (pure : Expression.Expr → StateM σ Expression.Expr) mc s) st).2 := by
  match s with
  | .cmd c =>
    simp only [Stmt.mapExprM, bind, pure, stateT_bind_apply, stateT_pure_apply]
    exact hm c st hs
  | .block l ss md =>
    simp only [Stmt.mapExprM, bind, pure, stateT_bind_apply, stateT_pure_apply]
    exact block_mapExprM_inv hm ss st hs
  | .ite (.det c) tss ess md =>
    simp only [Stmt.mapExprM, bind, pure, stateT_bind_apply, stateT_pure_apply]
    exact block_mapExprM_inv hm ess _ (block_mapExprM_inv hm tss st hs)
  | .ite .nondet tss ess md =>
    simp only [Stmt.mapExprM, bind, pure, stateT_bind_apply, stateT_pure_apply]
    exact block_mapExprM_inv hm ess _ (block_mapExprM_inv hm tss st hs)
  | .loop (.det gd) m inv body md =>
    simp only [Stmt.mapExprM, bind, pure, stateT_bind_apply, stateT_pure_apply]
    refine block_mapExprM_inv hm body _ ?_
    rw [mapM_run_snd _ (fun _ _ => rfl), optionMapM_run_snd _ (fun _ _ => rfl)]
    exact hs
  | .loop .nondet m inv body md =>
    simp only [Stmt.mapExprM, bind, pure, stateT_bind_apply, stateT_pure_apply]
    refine block_mapExprM_inv hm body _ ?_
    rw [mapM_run_snd _ (fun _ _ => rfl), optionMapM_run_snd _ (fun _ _ => rfl)]
    exact hs
  | .exit l md => simp only [Stmt.mapExprM, pure, stateT_pure_apply]; exact hs
  termination_by sizeOf s
/-- Mapping a block with `pure` on expressions and a command step that keeps `I` keeps `I`. -/
private theorem block_mapExprM_inv (hm : ∀ c s, I s → I ((mc c) s).2) (ss : List Statement)
    (st : σ) (hs : I st) :
    I ((Block.mapExprM (pure : Expression.Expr → StateM σ Expression.Expr) mc ss) st).2 := by
  match ss with
  | [] => simp only [Block.mapExprM, pure, stateT_pure_apply]; exact hs
  | s :: rest =>
    simp only [Block.mapExprM, bind, pure, stateT_bind_apply, stateT_pure_apply]
    exact block_mapExprM_inv hm rest _ (stmt_mapExprM_inv hm s st hs)
  termination_by sizeOf ss
end

end MapInv

/-- The obligations for the checks of a structured body no path reached are closed. -/
private theorem stmtCheckObls_closed (ss : List Statement) :
    ∀ o ∈ stmtCheckObls ss, ClosedObl o := by
  let collect (c : Command) : StateM (Array Obl) Command := do
    match c with
    | .cmd (.assert label _ md) | .cmd (.check label _ md) =>
      modify (·.push (unreachedObl .assert s!"<unreachable_check: {label}>" label md))
    | .cmd (.cover label _ md) =>
      modify (·.push (unreachedObl .cover s!"<unreachable_check: {label}>" label md))
    | .cmd (.assume ..) | .cmd (.init ..) | .cmd (.set ..) | .call .. => pure ()
    pure c
  have hc : ∀ (k : OblKind) (l : String) (md : MetaData Expression),
      ClosedObl (unreachedObl k s!"<unreachable_check: {l}>" l md) := by
    intro k l md
    refine ⟨fun q hq => ?_, ?_, rfl⟩
    · simp only [unreachedObl, List.mem_singleton] at hq
      subst hq; exact freeVars_core_false
    · simp only [unreachedObl]
      split <;> first | exact freeVars_core_false | exact freeVars_core_true
  have h := block_mapExprM_inv (fun (arr : Array Obl) => ∀ o ∈ arr, ClosedObl o) collect
    (fun c arr harr => by
      cases c with
      | cmd c =>
        cases c with
        | assert l e md =>
          intro o ho
          have : (collect (.cmd (.assert l e md)) arr).2 =
              arr.push (unreachedObl .assert s!"<unreachable_check: {l}>" l md) := rfl
          rw [this, Array.mem_push] at ho
          rcases ho with ho | rfl
          · exact harr o ho
          · exact hc _ _ _
        | check l e md =>
          intro o ho
          have : (collect (.cmd (.check l e md)) arr).2 =
              arr.push (unreachedObl .assert s!"<unreachable_check: {l}>" l md) := rfl
          rw [this, Array.mem_push] at ho
          rcases ho with ho | rfl
          · exact harr o ho
          · exact hc _ _ _
        | cover l e md =>
          intro o ho
          have : (collect (.cmd (.cover l e md)) arr).2 =
              arr.push (unreachedObl .cover s!"<unreachable_check: {l}>" l md) := rfl
          rw [this, Array.mem_push] at ho
          rcases ho with ho | rfl
          · exact harr o ho
          · exact hc _ _ _
        | init => exact harr
        | set => exact harr
        | assume => exact harr
      | call => exact harr) ss #[] (fun _ h => by simp at h)
  intro o ho
  exact h o (Array.mem_toList_iff.1 ho)

/-! ### The text of a procedure -/

/-- A statement's own expressions annotate every free variable. -/
@[expose] public def stmtAnn : Statement → Bool
  | .cmd cmd => cmdAnn cmd
  | .ite (.det g) _ _ _ | .loop (.det g) _ _ _ _ => exprAnn g
  | _ => true

/-- A statement's own expressions and declared types are `exprGT` and ground. -/
@[expose] public def stmtGT (F : Lambda.Factory CoreLParams) : Statement → Bool
  | .cmd cmd => cmdGT F cmd
  | .ite (.det g) _ _ _ | .loop (.det g) _ _ _ _ => exprGT F g
  | _ => true

/-- A statement without symbol names whose expressions annotate every free variable, with
    ground annotations and declared types and operators at instances of `F`, is `stmtOKA`. -/
private theorem stmtOKA_of (pre : String) (F : Lambda.Factory CoreLParams) (s : Statement)
    (h1 : stmtNoSym pre s = true) (h2 : stmtAnn s = true) (h3 : stmtGT F s = true) :
    stmtOKA pre F s = true := by
  match s with
  | .cmd (.cmd (.init x ty (.det e) md)) =>
    simp only [stmtNoSym, cmdNoSym, guardNoSym, stmtAnn, cmdAnn, stmtGT, cmdGT, exprGT, stmtOKA,
      cmdOKA, guardOKA, exprOKA, Bool.and_eq_true] at h1 h2 h3 ⊢
    exact ⟨⟨h1.1, ⟨⟨h1.2, h2⟩, h3.1.1⟩, h3.1.2⟩, h3.2⟩
  | .cmd (.cmd (.init x ty .nondet md)) =>
    simp only [stmtNoSym, cmdNoSym, guardNoSym, stmtGT, cmdGT, stmtOKA, cmdOKA, guardOKA,
      Bool.and_true, Bool.and_eq_true] at h1 h3 ⊢
    exact ⟨h1, h3⟩
  | .cmd (.cmd (.set x (.det e) md)) =>
    simp only [stmtNoSym, cmdNoSym, guardNoSym, stmtAnn, cmdAnn, stmtGT, cmdGT, exprGT, stmtOKA,
      cmdOKA, guardOKA, exprOKA, Bool.and_eq_true] at h1 h2 h3 ⊢
    exact ⟨⟨⟨h1, h2⟩, h3.1⟩, h3.2⟩
  | .cmd (.cmd (.set x .nondet md)) => rfl
  | .cmd (.cmd (.assert l e md)) | .cmd (.cmd (.check l e md)) | .cmd (.cmd (.assume l e md))
  | .cmd (.cmd (.cover l e md)) =>
    simp only [stmtNoSym, cmdNoSym, stmtAnn, cmdAnn, stmtGT, cmdGT, exprGT, stmtOKA, cmdOKA,
      exprOKA, Bool.and_eq_true] at h1 h2 h3 ⊢
    exact ⟨⟨⟨h1, h2⟩, h3.1⟩, h3.2⟩
  | .cmd (.call _ _ _ _) => rfl
  | .ite (.det g) _ _ _ =>
    simp only [stmtNoSym, guardNoSym, stmtAnn, stmtGT, exprGT, stmtOKA, guardOKA, exprOKA,
      Bool.and_eq_true] at h1 h2 h3 ⊢
    exact ⟨⟨⟨h1, h2⟩, h3.1⟩, h3.2⟩
  | .ite .nondet _ _ _ => rfl
  | .loop (.det g) _ _ _ _ =>
    simp only [stmtNoSym, guardNoSym, stmtAnn, stmtGT, exprGT, stmtOKA, guardOKA, exprOKA,
      Bool.and_eq_true] at h1 h2 h3 ⊢
    exact ⟨⟨⟨h1, h2⟩, h3.1⟩, h3.2⟩
  | .loop .nondet _ _ _ _ => rfl
  | .block _ _ _ => rfl
  | .exit _ _ => rfl

/-- Statements without symbol names whose expressions annotate every free variable, with ground
    annotations and declared types and operators at instances of `F`, are `BlockOKA`. -/
public theorem blockOKA_of {pre : String} {F : Lambda.Factory CoreLParams} {ss : List Statement}
    (h1 : BlockNoSym pre ss) (h2 : Block.allSubstmts stmtAnn ss = true)
    (h3 : Block.allSubstmts (stmtGT F) ss = true) : BlockOKA pre F ss :=
  Block.allSubstmts_of2 (g := fun s => stmtAnn s && stmtGT F s)
    (fun s ha hb => by
      simp only [Bool.and_eq_true] at hb
      exact stmtOKA_of pre F s ha hb.1 hb.2) ss h1
    (Block.allSubstmts_of2 (fun s ha hb => by simp only [ha, hb, Bool.and_self]) ss h2 h3)

/-! ## Procedures -/

/-- **The tree of a structured procedure's run is shaped**: under the policy that never merges,
    `exploreProcWith` on a structured body gives a `TreeShaped` tree with no merged
    continuations. -/
public theorem exploreProcWith_structured_treeShaped {σ : Type} (cfg : ExploreCfg)
    (maxSteps runFuel : Nat) (F : Lambda.Factory CoreLParams) (p : Procedure)
    (cl : ExplorerClient σ) (start? : Option σ) (extraNames : List String) (tag : String)
    (free : Bool) {body : List Statement} {opq : Bool} (hb : p.body = .structured body opq) :
    TreeShaped (exploreProcWith cfg maxSteps runFuel F p cl start? extraNames tag
        (pol := .never) (procNamesFree := free)).result.nodes ∧
      NoCont (exploreProcWith cfg maxSteps runFuel F p cl start? extraNames tag
        (pol := .never) (procNamesFree := free)).result.nodes := by
  unfold exploreProcWith
  simp only [hb]
  rw [addUnreached_nodes]
  exact exploreWith_treeShaped structured_stepGrows rfl

/-- **The run of a structured procedure is typed** (`RunTyped`, for the run's symbol prefix):
    under the policy that never merges, for a factory meeting the conditions of evaluator
    soundness, a procedure none of whose names the run's symbols could take (`ProcNamesFree`),
    and statements that are `BlockOKA` for the run's prefix. -/
public theorem exploreProcWith_structured_typed {σ : Type} (cfg : ExploreCfg)
    (maxSteps runFuel : Nat) (F : Lambda.Factory CoreLParams) (p : Procedure)
    (cl : ExplorerClient σ) (start? : Option σ) (extraNames : List String) (tag : String)
    (free : Bool) {body : List Statement} {opq : Bool} (hb : p.body = .structured body opq)
    (hF : ExplorerFactoryOK F) (hfree : ProcNamesFree free p)
    (hsig : ∀ xt ∈ procFormals p, xt.2.IsGround)
    (htext : BlockOKA (procCfg cfg p extraNames tag free).pre F (p.contractWrapped body)) :
    RunTyped (procCfg cfg p extraNames tag free).pre
      (exploreProcWith cfg maxSteps runFuel F p cl start? extraNames tag
        (pol := .never) (procNamesFree := free)).result.nodes
      (exploreProcWith cfg maxSteps runFuel F p cl start? extraNames tag
        (pol := .never) (procNamesFree := free)).result.unreached := by
  rw [contractWrapped_eq] at htext
  obtain ⟨B, hB, hBb, hE⟩ := procStart_known cfg p extraNames tag hfree hsig hF
  unfold exploreProcWith
  simp only [hb]
  refine addUnreached_typed ?_ (stmtCheckObls_closed _)
  exact exploreWith_structured_scoped (B := B) rfl rfl rfl rfl rfl (MemoSound.empty _) hB hBb
    ⟨htext, hE⟩ (procTypes_ground p hsig)

/-- **The tree of a structured procedure's run is scoped** (`TreeScoped`, for the run's symbol
    prefix), under the conditions of `exploreProcWith_structured_typed`. -/
public theorem exploreProcWith_structured_scoped {σ : Type} (cfg : ExploreCfg)
    (maxSteps runFuel : Nat) (F : Lambda.Factory CoreLParams) (p : Procedure)
    (cl : ExplorerClient σ) (start? : Option σ) (extraNames : List String) (tag : String)
    (free : Bool) {body : List Statement} {opq : Bool} (hb : p.body = .structured body opq)
    (hF : ExplorerFactoryOK F) (hfree : ProcNamesFree free p)
    (hsig : ∀ xt ∈ procFormals p, xt.2.IsGround)
    (htext : BlockOKA (procCfg cfg p extraNames tag free).pre F (p.contractWrapped body)) :
    TreeScoped (procCfg cfg p extraNames tag free).pre
      (exploreProcWith cfg maxSteps runFuel F p cl start? extraNames tag
        (pol := .never) (procNamesFree := free)).result.nodes :=
  (exploreProcWith_structured_typed cfg maxSteps runFuel F p cl start? extraNames tag free hb hF
    hfree hsig htext).treeScoped

/-- **The root of a structured procedure's run starts at the empty point**, under the policy
    that never merges. -/
public theorem exploreProcWith_structured_rootEmpty {σ : Type} (cfg : ExploreCfg)
    (maxSteps runFuel : Nat) (F : Lambda.Factory CoreLParams) (p : Procedure)
    (cl : ExplorerClient σ) (start? : Option σ) (extraNames : List String) (tag : String)
    (free : Bool) {body : List Statement} {opq : Bool} (hb : p.body = .structured body opq) :
    ∀ n, (exploreProcWith cfg maxSteps runFuel F p cl start? extraNames tag
        (pol := .never) (procNamesFree := free)).result.nodes[0]? = some n →
      n.startSnap = ([], []) := by
  unfold exploreProcWith
  simp only [hb]
  rw [addUnreached_nodes]
  exact exploreWith_rootEmpty rfl

end Core.SymExec
