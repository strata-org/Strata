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
public import Strata.Languages.Core.PathExplorer.RefSimCmd
import all Strata.Languages.Core.PathExplorer.RefSimCmd
public import Strata.Languages.Core.PathExplorer.RefSimStart
import all Strata.Languages.Core.PathExplorer.RefSimStart
public import Strata.Languages.Core.PathExplorer.RefSim

/-! # The path explorer's step simulation for structured bodies

The generic theorem (`RefSim.failure_matched`, `PathExplorer/RefSim`): for any body shape, any
reference semantics and any client, a sound step simulation (`RefSim.Sound`) makes every failing
check of a tracked reference run match an obligation of a complete run of the path explorer
(`--vcgen symexec`) that never merges.

This file gives its instance for structured bodies: `structuredRefSim` simulates Core's
reference semantics for structured statements (`StepStmtE` with `EvalCommandE`) by the
explorer's structured steps (`structuredShape`), and `structuredRefSim_sound` proves it sound
under a factory meeting `ExplorerFactoryOK`. A call stops the explorer's path, so a complete
run reaches none. Public: the instance and its soundness, with the definitions they mention
(`structuredRefSim`, `structuredRefSim_sound`, `IConfig.absV`, `CfgOK`, `NextOK`,
`AssumeFails`) and `structuredEntryConfig`; the other lemmas are private (`import all` reaches
them). `PathExplorer/RefSemWellTyped` states the link publicly for the merge policy `never`
(`structured_proc_failure_matched`), and `PathExplorer/RefSimMergeCover` under any merge policy
(`structured_proc_failure_matched_anyPolicy`).

* `IConfig.absV`: the configuration of the reference semantics an explorer configuration stands
  for under a model `V` of the symbols: each environment under `IEnv.absV`, each frame's parent
  store under `absStoreV`, and each sequence tower expanded, as `IConfig.abs` does.
* `CfgOK`, `NextOK`, `AssumeFails`, `DeclOK`, `StmtStepConcl`, `structured_step_tracks`: one
  reference step of a structured body is matched by an outcome of the explorer's step (via
  `out_tracks`, `seq_lift`, `seqs_lift`, `block_lift`), or the path stops, or the next
  statement is an `assume` or an `assert` whose condition is not true.
* `cfgOK_mono`, `structured_step_tracks_input`: the same from the explorer's step input, at any
  seed at least the path's counter.
* `assumeFails_step`: a reference step at `AssumeFails` ends with an assumption, which fails.
* `structuredRefSim`, `structuredRefSim_sound`: the instance and its soundness.
* `structuredEntryConfig`, `structured_start_tracks`: the reference configuration a run of a
  structured procedure starts from, and the tracking property (`RefSim.Tracks`) of the
  explorer's start against runs from it.
* `structured_proc_linkW`: a failing check of a reference run from a structured procedure's
  entry configuration has a matching obligation, by `RefSim.failure_matched`.

The instance for CFG bodies is `cfgRefSim` (`PathExplorer/RefSimCFG`).
-/

namespace Core.SymExec

open Imperative Lambda

public section

/-- The configuration of the reference semantics an explorer configuration stands for under `M`
    and `V`: each environment under `IEnv.absV`, each frame's parent store under `absStoreV`, and
    each sequence tower expanded, as `IConfig.abs` does. -/
@[expose] def IConfig.absV {c : ExploreCfg} (M : ModeledFactory CoreLParams)
    (V : ValStore CoreLParams) :
    @IConfig Expression (symLang c) Command → Config Expression Command :=
  letI := symLang c
  fun
  | .stmt s e => .stmt s (IEnv.absV M V e)
  | .stmts ss e => .stmts ss (IEnv.absV M V e)
  | .terminal e => .terminal (IEnv.absV M V e)
  | .exiting l e => .exiting l (IEnv.absV M V e)
  | .block l fr inner =>
    .block l (absStoreV M V fr.parent.get) (IConfig.absV M V inner)
  | .seq inner ss => .seq (IConfig.absV M V inner) ss
  | .seqs inner k => (IConfig.absV M V inner).wrapSeqs (k + 1)
/-! ## One step of a structured body -/

/-- What the model `V` keeps along a structured configuration, at the counter `n`: each
    environment's store is tracked (`StoreOK`) with `M`'s factory, and each frame's parent store
    has values under `V`, each `SortedIn` it. -/
@[expose] def CfgOK {c : ExploreCfg} (M : ModeledFactory CoreLParams) (V : ValStore CoreLParams)
    (n : Nat) : StmtConfig c → Prop :=
  letI := symLang c
  fun
  | .stmt _ e | .stmts _ e | .terminal e | .exiting _ e =>
    StoreOK M c.pre n V e.store.get ∧ e.factory = M.factory
  | .block _ fr inner => StoreDenotesV M V fr.parent.get ∧
    (∀ x u, fr.parent.get x = some u → SortedIn V u) ∧ CfgOK M V n inner
  | .seq inner _ | .seqs inner _ => CfgOK M V n inner

/-- What the explorer needs of the next statement a reference configuration runs: a command's
    text (`CommandOK`), or a deterministic guard without symbols, typed and annotated at the
    store's values (`ExprOK`). -/
@[expose] def NextOK (pre : String) (M : ModeledFactory CoreLParams) :
    Config Expression Command → Prop
  | .stmt (.cmd cmd) ρ => CommandOK pre M ρ.store cmd
  | .stmt (.ite (.det g) _ _ _) ρ | .stmt (.loop (.det g) _ _ _ _) ρ =>
    exprNoSym pre g = true ∧ ExprOK M ρ.store g
  | .seq inner _ | .block _ _ inner => NextOK pre M inner
  | _ => True

/-- The next statement a reference configuration runs is an `assume` or an `assert` whose
    condition does not evaluate to `true` under `M` in its store: the escape case of the
    simulation. -/
@[expose] def AssumeFails (M : ModeledFactory CoreLParams) : Config Expression Command → Prop
  | .stmt (.cmd (.cmd (.assume _ e _))) ρ | .stmt (.cmd (.cmd (.assert _ e _))) ρ =>
    e.denoteEval M ρ.store ≠ some (SemValue.ofBool M.model.tcInterp true)
  | .seq inner _ | .block _ _ inner => AssumeFails M inner
  | _ => False

/-- The path records the declared type of the variable an `init` that a reference configuration
    runs next declares, when that type is a monotype. -/
private def DeclOK (st : PathState) : Config Expression Command → Prop
  | .stmt (.cmd (.cmd (.init x ty _ _))) _ =>
    ∀ mty, ty.toMonoType? = some mty → st.types[x]? = some mty
  | .seq inner _ | .block _ _ inner => DeclOK st inner
  | _ => True

/-- The conclusion of `structured_step_tracks` for the explorer configuration `ic`, path state
    `st` and model `V`, against a reference step with events `evs` to `c'`: some outcome of the
    explorer's step stops, or continues at a configuration tracked under a model `V'` that agrees
    with `V` below the counter and stands for `c'`, with the path condition and definitions true,
    the types kept, and new obligations that match `evs`. -/
private def StmtStepConcl (c : ExploreCfg) (M : ModeledFactory CoreLParams) (fuel : Nat)
    (ic : StmtConfig c) (st : PathState) (V : ValStore CoreLParams) (evs : Trace Expression)
    (c' : Config Expression Command) : Prop :=
  ∃ o ∈ (structuredShape c).step fuel ic c st,
      (∃ ic' V' os, o.1 = .ok ic' ∧
        CfgOK M V' o.2.next ic' ∧ @IConfig.Tracked Expression Command (symLang c) _ ic' ∧
        IConfig.absV M V' ic' = c' ∧ ContTracks M c.pre st o.2 V V' os evs c'.getEnv.store) ∨
      ∃ r, o.1 = .stop r

/-- The step simulation of Core's reference semantics for structured statements (`StepStmtE`
    with `EvalCommandE π`) by the path explorer on structured bodies (`structuredShape`). -/
@[expose] def structuredRefSim (c : ExploreCfg) (M : ModeledFactory CoreLParams)
    (π : String → Option Procedure) :
    RefSim c (structuredShape c) M (Config Expression Command)
      (StepStmtE Expression (EvalCommandE π)) where
  absV := IConfig.absV M
  refStore r := r.getEnv.store
  Inv V n ic := CfgOK M V n ic ∧ @IConfig.Tracked Expression Command (symLang c) _ ic
  Below := CfgBelow c
  NextOK := NextOK c.pre M
  AssumeFails := AssumeFails M

/-- An outcome of a structured step that continues at `ic'` with the model unchanged, records no
    obligation and changes at most the path condition, which stays true, meets the conclusion of
    `structured_step_tracks`. -/
private theorem out_tracks {c : ExploreCfg} {M : ModeledFactory CoreLParams}
    {V : ValStore CoreLParams} {fuel : Nat} {ic ic' : StmtConfig c} {st st' : PathState}
    {evs : Trace Expression} {c' : Config Expression Command}
    (hmem : (.ok ic', st') ∈ (structuredShape c).step fuel ic c st)
    (hshape : st' = { st with pc := st'.pc }) (hpc' : PCTrue M V st'.pc)
    (hok : CfgOK M V st.next ic') (htr : @IConfig.Tracked Expression Command (symLang c) _ ic')
    (habs : IConfig.absV M V ic' = c') (hevs : evs = []) (htok : TypesOK st c'.getEnv.store)
    (hV : VBelow M c.pre st.next V) (hdefs : DefsTrue M V st.defs) (hwf : PathWF V st)
    (hpcs' : ∀ p ∈ st'.pc, SortedIn V p.2.1) :
    StmtStepConcl c M fuel ic st V evs c' := by
  obtain ⟨o, ho, ⟨ic'', V', os, hos, ⟨hok', htr'⟩, rest⟩ | hs⟩ :=
    (structuredRefSim c M (fun _ => none)).out_tracks hmem hshape hpc' ⟨hok, htr⟩ habs hevs htok
      hV hdefs hwf hpcs'
  · exact ⟨o, ho, .inl ⟨ic'', V', os, hos, hok', htr', rest⟩⟩
  · exact ⟨o, ho, .inr hs⟩

/-- A nondeterministic guard stops the explorer's path: the symbol it draws is no Boolean
    literal. -/
private theorem resolveGuard_nondet_stops {c : ExploreCfg} (fuel : Nat)
    (env : @IEnv Expression (symLang c)) (st : PathState) :
    ∃ o ∈ @resolveGuard Expression ForkM _ _ (symLang c) _ (forkEffects c) _ _ fuel env .nondet c st,
      ∃ r, o.1 = .stop r := by
  letI := symLang c
  letI := forkEffects c
  refine ⟨(.stop .expectedBooleanChoice,
    { st with next := st.next + 1, choices := .sym (mkSym c.pre st.next .bool "") :: st.choices }),
    List.mem_flatMap.2 ⟨(.ok (mkSym c.pre st.next .bool ""),
    { st with next := st.next + 1, choices := .sym (mkSym c.pre st.next .bool "") :: st.choices }),
    ?_, ?_⟩, ⟨.expectedBooleanChoice, rfl⟩⟩
  · simp [InterpEffects.choose, HasBool.boolTy, LTy.toMonoType?, LMonoTy.bool]
  · show _ ∈ ((match InterpLang.boolLit? (P := Expression) (mkSym c.pre st.next .bool "") with
      | some true => pure true | some false => pure false
      | none => throw StopReason.expectedBooleanChoice : ForkM Bool)) c _
    rw [boolLit_mkSym]
    exact List.mem_singleton_self _

/-- A step inside a sequence context: if the step of `.seq inner rest` runs `inner`'s step and
    wraps it, the conclusion for `inner` against a step to `c''` gives the conclusion for the
    sequence against the step to `.seq c'' rest`. -/
private theorem seq_lift {c : ExploreCfg} {M : ModeledFactory CoreLParams} {fuel : Nat}
    {inner : StmtConfig c} {rest : List Statement} {st : PathState} {V : ValStore CoreLParams}
    {evs : Trace Expression} {c'' : Config Expression Command}
    (hstep : (structuredShape c).step fuel
        (@IConfig.seq Expression (symLang c) Command inner rest) =
      ((structuredShape c).step fuel inner >>= fun i =>
        pure (@IConfig.seq Expression (symLang c) Command i rest)))
    (h : StmtStepConcl c M fuel inner st V evs c'') :
    StmtStepConcl c M fuel (@IConfig.seq Expression (symLang c) Command inner rest) st V evs
      (.seq c'' rest) := by
  letI := symLang c
  obtain ⟨⟨o1, o2⟩, ho, ⟨ic', V', os, hos, hok, htr, habs, hag, hVb, rest'⟩ | ⟨r, hr⟩⟩ := h
  · simp only at hos
    subst hos
    refine ⟨(.ok (.seq ic' rest), o2),
      (by rw [hstep]; exact mem_bind_ok ho (List.mem_singleton_self _)),
      Or.inl ⟨.seq ic' rest, V', os, rfl, hok, htr, ?_, hag, hVb, rest'⟩⟩
    simp only [IConfig.absV, habs]
  · simp only at hr
    subst hr
    exact ⟨_, (by rw [hstep]; exact mem_bind_stop ho), Or.inr ⟨r, rfl⟩⟩

/-- The level store of the configuration an explorer configuration stands for is the level
    store's semantic store. -/
private theorem lvl_absV {c : ExploreCfg} {M : ModeledFactory CoreLParams}
    {V : ValStore CoreLParams} :
    ∀ i : StmtConfig c, (IConfig.absV M V i).lvl = absStoreV M V
      (@IConfig.lvl Expression Command (symLang c) _ i) := by
  letI := symLang c
  intro i
  induction i with
  | seq _ _ ih => exact ih
  | seqs _ k ih => simp only [IConfig.absV, Config.lvl_wrapSeqs]; exact ih
  | _ => rfl

/-- The level command of the configuration an explorer configuration stands for is the
    explorer configuration's. -/
private theorem levelCmd_absV {c : ExploreCfg} {M : ModeledFactory CoreLParams}
    {V : ValStore CoreLParams} :
    ∀ i : StmtConfig c, (IConfig.absV M V i).levelCmd? =
      @IConfig.levelCmd? Expression Command (symLang c) i := by
  letI := symLang c
  intro i
  induction i with
  | stmt s e => cases s <;> rfl
  | seq _ _ ih => exact ih
  | seqs _ k ih => simp only [IConfig.absV, Config.levelCmd?_wrapSeqs]; exact ih
  | _ => rfl

/-- Every term of the level store of a configuration tracked under `V` has a value under `V`. -/
private theorem lvl_denotes {c : ExploreCfg} {M : ModeledFactory CoreLParams}
    {V : ValStore CoreLParams} {n : Nat} :
    ∀ i : StmtConfig c, CfgOK M V n i →
      StoreDenotesV M V (@IConfig.lvl Expression Command (symLang c) _ i) := by
  letI := symLang c
  intro i
  induction i with
  | stmt | stmts | terminal | exiting => exact fun h => h.1.2.1
  | block _ _ _ _ => exact fun h => h.1
  | seq _ _ ih => exact ih
  | seqs _ _ ih => exact ih

/-- On a store each of whose terms has a value under `V`, a name is bound in the semantic store
    exactly when it is bound in the store. -/
private theorem absStoreV_isSome {M : ModeledFactory CoreLParams} {V : ValStore CoreLParams}
    {σ : RStore Expression} (h : StoreDenotesV M V σ) (x : CoreIdent) :
    (absStoreV M V σ x).isSome = (σ x).isSome := by
  cases hx : σ x with
  | none => simp [absStoreV, hx]
  | some u => obtain ⟨w, hw⟩ := h x u hx; simp [absStoreV, hx, hw]

/-- A step inside a block context: if the step of the block runs `inner`'s step and wraps it with
    the frame recorded for `inner`'s level command, then, for an exact frame whose parent store is
    below the counter and has values under `V`, each `SortedIn` it, an `inner` tracked under `V`
    (`CfgOK`) and a reference step of the configuration `inner` stands for, the conclusion for
    `inner` against that step to `c''` gives the conclusion for the block against the block's
    step. -/
private theorem block_lift {c : ExploreCfg} {M : ModeledFactory CoreLParams} {fuel : Nat}
    {π : String → Option Procedure} {l : Option String}
    {fr : @ScopeFrame Expression (symLang c)} {inner : StmtConfig c} {st : PathState}
    {V : ValStore CoreLParams} {evs : Trace Expression} {c'' : Config Expression Command}
    (hstep : letI := symLang c
      (structuredShape c).step fuel (.block l fr inner) =
        ((structuredShape c).step fuel inner >>= fun i =>
          pure (.block l (fr.record inner.levelCmd?) i)))
    (hex : letI := symLang c; fr.Exact inner.lvl)
    (hpb : letI := symLang c; StoreBelow c.pre st.next fr.parent.get)
    (hpd : letI := symLang c; StoreDenotesV M V fr.parent.get)
    (hps : letI := symLang c; ∀ x u, fr.parent.get x = some u → SortedIn V u)
    (hcfgi : CfgOK M V st.next inner)
    (hi : StepStmtE Expression (EvalCommandE π) (IConfig.absV M V inner) evs c'')
    (h : StmtStepConcl c M fuel inner st V evs c'') :
    StmtStepConcl c M fuel (letI := symLang c; .block l fr inner) st V evs
      (.block l (letI := symLang c; absStoreV M V fr.parent.get) c'') := by
  letI := symLang c
  obtain ⟨⟨o1, o2⟩, ho, ⟨ic', V', os, hos, hok, htr, habs, hag, hVb, hrest⟩ | ⟨r, hr⟩⟩ := h
  · simp only at hos
    subst hos
    have hgrow : ∀ x, (ic'.lvl x).isSome →
        (inner.lvl x).isSome ∨ ∃ cmd, inner.levelCmd? = some cmd ∧
          x ∈ CmdDefs.defs (P := Expression) cmd := by
      intro x hx
      have := StepStmtE.lvl_defines (Calls.evalCmdExtE_cmdDefsSound π) hi x (by
        rw [← habs, lvl_absV, absStoreV_isSome (lvl_denotes ic' hok)]; exact hx)
      rwa [lvl_absV, absStoreV_isSome (lvl_denotes inner hcfgi), levelCmd_absV] at this
    refine ⟨(.ok (.block l (fr.record inner.levelCmd?) ic'), o2),
      (by rw [hstep]; exact mem_bind_ok ho (List.mem_singleton_self _)),
      Or.inl ⟨.block l (fr.record inner.levelCmd?) ic', V', os, rfl,
        ⟨by rw [ScopeFrame.record_parent, storeDenotesV_agree hpb hag]; exact hpd,
          fun x u hx => by
            rw [ScopeFrame.record_parent] at hx
            exact (hps x u hx).agree (hpb x u hx).2 hag, hok⟩,
        ⟨ScopeFrame.record_exact hex hgrow, htr⟩, ?_, hag, hVb, hrest⟩⟩
    simp only [IConfig.absV, ScopeFrame.record_parent, absStoreV_agree hpb hag, habs]
  · simp only at hr
    subst hr
    exact ⟨_, (by rw [hstep]; exact mem_bind_stop ho), Or.inr ⟨r, rfl⟩⟩

/-- A step inside a sequence tower: if the step of `.seqs inner k` runs `inner`'s step and
    re-flattens it, the conclusion for `inner` against a step to `c''` gives the conclusion for
    the tower against the step to `c''` under `k + 1` sequence contexts. -/
private theorem seqs_lift {c : ExploreCfg} {M : ModeledFactory CoreLParams} {fuel : Nat}
    {inner : StmtConfig c} {k : Nat} {st : PathState} {V : ValStore CoreLParams}
    {evs : Trace Expression} {c'' : Config Expression Command}
    (hstep : letI := symLang c
      (structuredShape c).step fuel (.seqs inner k) =
        ((structuredShape c).step fuel inner >>= fun i =>
          match i with
          | .seqs c j => pure (.seqs c (j + k + 1))
          | _ => pure (.seqs i k)))
    (h : StmtStepConcl c M fuel inner st V evs c'') :
    StmtStepConcl c M fuel (letI := symLang c; .seqs inner k) st V evs (c''.wrapSeqs (k + 1)) := by
  letI := symLang c
  obtain ⟨⟨o1, o2⟩, ho, ⟨ic', V', os, hos, hok, htr, habs, hag, hVb, hrest⟩ | ⟨r, hr⟩⟩ := h
  · simp only at hos
    subst hos
    obtain ⟨hpc', hdefs', hwf', hle, hty, htok', hseg, hm⟩ := hrest
    have htok'' : TypesOK o2 (c''.wrapSeqs (k + 1)).getEnv.store := by
      rw [Config.getEnv_wrapSeqs]; exact htok'
    cases ic' with
    | seqs i j =>
      refine ⟨(.ok (.seqs i (j + k + 1)), o2), ?_, Or.inl ⟨.seqs i (j + k + 1), V', os, rfl,
        hok, htr, ?_, hag, hVb, hpc', hdefs', hwf', hle, hty, htok'', hseg, hm⟩⟩
      · rw [hstep]; exact mem_bind_ok ho (List.mem_singleton_self _)
      rw [← habs]
      simp only [IConfig.absV, Config.wrapSeqs_add]
      congr 1; omega
    | stmt s e =>
      refine ⟨(.ok (.seqs (.stmt s e) k), o2), ?_, Or.inl ⟨_, V', os, rfl, hok, htr,
        by rw [← habs]; rfl, hag, hVb, hpc', hdefs', hwf', hle, hty, htok'', hseg, hm⟩⟩
      rw [hstep]; exact mem_bind_ok ho (List.mem_singleton_self _)
    | stmts ss e =>
      refine ⟨(.ok (.seqs (.stmts ss e) k), o2), ?_, Or.inl ⟨_, V', os, rfl, hok, htr,
        by rw [← habs]; rfl, hag, hVb, hpc', hdefs', hwf', hle, hty, htok'', hseg, hm⟩⟩
      rw [hstep]; exact mem_bind_ok ho (List.mem_singleton_self _)
    | terminal e =>
      refine ⟨(.ok (.seqs (.terminal e) k), o2), ?_, Or.inl ⟨_, V', os, rfl, hok, htr,
        by rw [← habs]; rfl, hag, hVb, hpc', hdefs', hwf', hle, hty, htok'', hseg, hm⟩⟩
      rw [hstep]; exact mem_bind_ok ho (List.mem_singleton_self _)
    | exiting l e =>
      refine ⟨(.ok (.seqs (.exiting l e) k), o2), ?_, Or.inl ⟨_, V', os, rfl, hok, htr,
        by rw [← habs]; rfl, hag, hVb, hpc', hdefs', hwf', hle, hty, htok'', hseg, hm⟩⟩
      rw [hstep]; exact mem_bind_ok ho (List.mem_singleton_self _)
    | block l fr i =>
      refine ⟨(.ok (.seqs (.block l fr i) k), o2), ?_, Or.inl ⟨_, V', os, rfl, hok, htr,
        by rw [← habs]; rfl, hag, hVb, hpc', hdefs', hwf', hle, hty, htok'', hseg, hm⟩⟩
      rw [hstep]; exact mem_bind_ok ho (List.mem_singleton_self _)
    | seq i r =>
      refine ⟨(.ok (.seqs (.seq i r) k), o2), ?_, Or.inl ⟨_, V', os, rfl, hok, htr,
        by rw [← habs]; rfl, hag, hVb, hpc', hdefs', hwf', hle, hty, htok'', hseg, hm⟩⟩
      rw [hstep]; exact mem_bind_ok ho (List.mem_singleton_self _)
  · simp only at hr
    subst hr
    exact ⟨_, (by rw [hstep]; exact mem_bind_stop ho), Or.inr ⟨r, rfl⟩⟩

/-- `NextOK`, `DeclOK` and `AssumeFails` see through sequence contexts with no remaining
    statements. -/
private theorem wrapSeqs_next {pre : String} {M : ModeledFactory CoreLParams} {st : PathState}
    (x : Config Expression Command) : ∀ k,
    (NextOK pre M (x.wrapSeqs k) ↔ NextOK pre M x) ∧ (DeclOK st (x.wrapSeqs k) ↔ DeclOK st x) ∧
      (AssumeFails M (x.wrapSeqs k) ↔ AssumeFails M x)
  | 0 => ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩
  | k + 1 => wrapSeqs_next x k

/-- **One step of a structured body.** Let an explorer configuration be tracked under the model
    `V` at the path's counter (`CfgOK`, exact frames, data below the counter), with the path
    condition, definitions and recorded types true under `V`, and the next statement as the
    explorer needs it. Then for each reference step from the configuration it stands for, either
    the next statement is an `assume` or an `assert` whose condition is not true, or some
    outcome of the explorer's step stops, or it continues at a configuration tracked under a
    model `V'` that agrees with `V` below the counter and stands for the reference's next
    configuration, with the path condition and definitions true, the types kept, and new
    obligations that match the step's events. -/
private theorem structured_step_tracks {c : ExploreCfg} {M : ModeledFactory CoreLParams}
    {π : String → Option Procedure} (fuel : Nat) (hF : ExplorerFactoryOK M.factory) :
    ∀ (ic : StmtConfig c) (st : PathState) (V : ValStore CoreLParams) (evs : Trace Expression)
      (c' : Config Expression Command),
    CfgOK M V st.next ic → @IConfig.Tracked Expression Command (symLang c) _ ic →
    CfgBelow c st.next ic →
    VBelow M c.pre st.next V → PCTrue M V st.pc → DefsTrue M V st.defs → PathWF V st →
    PathBelow c.pre st.next st →
    TypesOK st (IConfig.absV M V ic).getEnv.store → DeclOK st (IConfig.absV M V ic) →
    NextOK c.pre M (IConfig.absV M V ic) →
    StepStmtE Expression (EvalCommandE π) (IConfig.absV M V ic) evs c' →
    AssumeFails M (IConfig.absV M V ic) ∨ StmtStepConcl c M fuel ic st V evs c' := by
  letI := symLang c
  intro ic
  induction ic with
  | stmt s e =>
    intro st V evs c' hcfg htr hbel hV hpc hdefs hwf hb htok hdecl hnext h
    cases s with
    | cmd cmd =>
      cases h with
      | step_cmd hc =>
        rcases cmd_tracks fuel e cmd st hF hcfg.1 hcfg.2 hnext
            (fun x ty ex md hx mty hm => by subst hx; exact hdecl mty hm) htok hV hpc hdefs hwf
            hb hc with ⟨l, ex, md, rfl | rfl, hne⟩ | ⟨o, ho, h⟩
        · exact Or.inl hne
        · exact Or.inl hne
        · refine Or.inr ⟨o, ho, ?_⟩
          rcases h with ⟨env', V', os, hos, hfe, hok, habs, hag, hVb, hpc', hdefs', hwf', hle,
            hty, htok', hseg, hm⟩ | hs
          · refine Or.inl ⟨.terminal env', V', os, hos, ⟨hok, hfe.trans hcfg.2⟩, trivial, ?_,
              hag, hVb, hpc', hdefs', hwf', hle, hty, htok', hseg, hm⟩
            simp only [IConfig.absV, IEnv.absV, habs]
          · exact Or.inr hs
    | block l ss md =>
      cases h with
      | step_block =>
        refine Or.inr (out_tracks (ic' := .block (some l) (.opened e.store) (.stmts ss e))
          (st' := st) (List.mem_singleton_self _) rfl hpc
          ⟨hcfg.1.2.1, fun _ _ hx => storeOK_sortedIn hcfg.1 hx, hcfg⟩
          ⟨ScopeFrame.opened_exact _, trivial⟩ rfl rfl htok hV hdefs hwf hwf.2.2)
    | exit l md =>
      cases h with
      | step_exit =>
        exact Or.inr (out_tracks (ic' := .exiting l e) (st' := st) (List.mem_singleton_self _)
          rfl hpc hcfg trivial rfl rfl htok hV hdefs hwf hwf.2.2)
    | ite g t f md =>
      -- The guard resolves as the reference's, and the branch is a fresh block.
      cases g with
      | det g =>
        obtain ⟨hns, he⟩ := hnext
        have go : ∀ b : Bool, g.denoteEval M (absStoreV M V
              (@IStore.get Expression (symLang c) _ (@IEnv.store _ (symLang c) e))) =
              some (SemValue.ofBool M.model.tcInterp b) →
            c' = .block none (absStoreV M V
              (@IStore.get Expression (symLang c) _ (@IEnv.store _ (symLang c) e)))
              (.stmts (if b then t else f) (IEnv.absV M V e)) → evs = [] →
            AssumeFails M (IConfig.absV M V (.stmt (.ite (.det g) t f md) e)) ∨
            StmtStepConcl c M fuel (.stmt (.ite (.det g) t f md) e) st V evs c' := by
          intro b hev hc' hevs
          obtain ⟨o, ho, ⟨hob, hpco, hsh, hpcs⟩ | ⟨r, hr⟩⟩ :=
            resolveGuard_tracks fuel e g c st b hF hcfg.1 hcfg.2 hns he hev hpc hb.memo hdefs hwf
          · obtain ⟨o1, o2⟩ := o
            simp only at hob hpco hsh hpcs
            subst hob
            exact Or.inr (out_tracks (ic' := .block none (.opened e.store)
              (.stmts (if b then t else f) e)) (st' := o2)
              (mem_bind_ok ho (List.mem_singleton_self _)) hsh hpco
              ⟨hcfg.1.2.1, fun _ _ hx => storeOK_sortedIn hcfg.1 hx, hcfg⟩
              ⟨ScopeFrame.opened_exact _, trivial⟩ hc'.symm hevs (by rw [hc']; exact htok) hV
              hdefs hwf hpcs)
          · obtain ⟨o1, o2⟩ := o
            simp only at hr
            subst hr
            exact Or.inr ⟨_, mem_bind_stop ho, Or.inr ⟨r, rfl⟩⟩
        cases h with
        | step_ite_true hg => exact go true hg rfl rfl
        | step_ite_false hg => exact go false hg rfl rfl
      | nondet =>
        obtain ⟨o, ho, r, hr⟩ := resolveGuard_nondet_stops fuel e st
        obtain ⟨o1, o2⟩ := o
        simp only at hr
        subst hr
        exact Or.inr ⟨_, mem_bind_stop ho, Or.inr ⟨r, rfl⟩⟩
    | loop g m inv body md =>
      cases g with
      | det g =>
        obtain ⟨hns, he⟩ := hnext
        have go : ∀ b : Bool, g.denoteEval M (absStoreV M V
              (@IStore.get Expression (symLang c) _ (@IEnv.store _ (symLang c) e))) =
              some (SemValue.ofBool M.model.tcInterp b) →
            c' = (if b then .seq (.block none (absStoreV M V
              (@IStore.get Expression (symLang c) _ (@IEnv.store _ (symLang c) e)))
              (.stmts body (IEnv.absV M V e))) [.loop (.det g) m inv body md]
              else .terminal (IEnv.absV M V e)) → evs = [] →
            AssumeFails M (IConfig.absV M V (.stmt (.loop (.det g) m inv body md) e)) ∨
            StmtStepConcl c M fuel (.stmt (.loop (.det g) m inv body md) e) st V evs c' := by
          intro b hev hc' hevs
          obtain ⟨o, ho, ⟨hob, hpco, hsh, hpcs⟩ | ⟨r, hr⟩⟩ :=
            resolveGuard_tracks fuel e g c st b hF hcfg.1 hcfg.2 hns he hev hpc hb.memo hdefs hwf
          · obtain ⟨o1, o2⟩ := o
            simp only at hob hpco hsh hpcs
            subst hob
            have htok' : TypesOK st c'.getEnv.store := by
              rw [hc']; cases b <;> exact htok
            cases b with
            | true =>
              exact Or.inr (out_tracks (ic' := .seq (.block none (.opened e.store)
                (.stmts body e)) [.loop (.det g) m inv body md]) (st' := o2)
                (mem_bind_ok ho (List.mem_singleton_self _)) hsh hpco
                ⟨hcfg.1.2.1, fun _ _ hx => storeOK_sortedIn hcfg.1 hx, hcfg⟩
                ⟨ScopeFrame.opened_exact _, trivial⟩ hc'.symm hevs htok' hV hdefs hwf hpcs)
            | false =>
              exact Or.inr (out_tracks (ic' := .terminal e) (st' := o2)
                (mem_bind_ok ho (List.mem_singleton_self _)) hsh hpco hcfg trivial hc'.symm hevs
                htok' hV hdefs hwf hpcs)
          · obtain ⟨o1, o2⟩ := o
            simp only at hr
            subst hr
            exact Or.inr ⟨_, mem_bind_stop ho, Or.inr ⟨r, rfl⟩⟩
        cases h with
        | step_loop_enter hg => exact go true hg rfl rfl
        | step_loop_exit hg => exact go false hg rfl rfl
      | nondet =>
        obtain ⟨o, ho, r, hr⟩ := resolveGuard_nondet_stops fuel e st
        obtain ⟨o1, o2⟩ := o
        simp only at hr
        subst hr
        exact Or.inr ⟨_, mem_bind_stop ho, Or.inr ⟨r, rfl⟩⟩
  | stmts ss e =>
    intro st V evs c' hcfg _ _ hV hpc hdefs hwf _ htok _ _ h
    have base : ∀ ic' : StmtConfig c,
        (structuredShape c).step fuel (.stmts ss e) c st = [(.ok ic', st)] →
        CfgOK M V st.next ic' → @IConfig.Tracked Expression Command (symLang c) _ ic' →
        IConfig.absV M V ic' = c' → evs = [] → c'.getEnv = IEnv.absV M V e →
        StmtStepConcl c M fuel (.stmts ss e) st V evs c' := by
      intro ic' hst hok htr' habs hevs henv
      subst hevs
      refine ⟨_, by rw [hst]; exact List.mem_singleton_self _, Or.inl ⟨ic', V, [], rfl,
        hok, htr', habs, fun _ _ => rfl, hV, hpc, hdefs, hwf, Nat.le_refl _, rfl, ?_, rfl,
        by simp [EvsMatch]⟩⟩
      rw [henv]; exact htok
    match ss, h, base with
    | [], .step_stmts_nil, base =>
      exact Or.inr (base (.terminal e) rfl hcfg trivial rfl rfl rfl)
    | [s], .step_stmts_cons, base =>
      exact Or.inr (base (.seqs (.stmt s e) 0) rfl hcfg trivial rfl rfl rfl)
    | s :: t :: rest, .step_stmts_cons, base =>
      exact Or.inr (base (.seq (.stmt s e) (t :: rest)) rfl hcfg trivial rfl rfl rfl)
  | terminal e => intro st V evs c' _ _ _ _ _ _ _ _ _ _ _ h; cases h
  | exiting l e => intro st V evs c' _ _ _ _ _ _ _ _ _ _ _ h; cases h
  | seq inner rest ih =>
    intro st V evs c' hcfg htr hbel hV hpc hdefs hwf hb htok hdecl hnext h
    cases inner with
    | terminal env =>
      cases h with
      | step_seq_done =>
        exact Or.inr (out_tracks (ic' := .stmts rest env) (st' := st) (List.mem_singleton_self _)
          rfl hpc hcfg trivial rfl rfl htok hV hdefs hwf hwf.2.2)
      | step_seq_inner hi => cases hi
    | exiting l env =>
      cases h with
      | step_seq_exit =>
        exact Or.inr (out_tracks (ic' := .exiting l env) (st' := st) (List.mem_singleton_self _)
          rfl hpc hcfg trivial rfl rfl htok hV hdefs hwf hwf.2.2)
      | step_seq_inner hi => cases hi
    | stmt s e =>
      cases h with
      | step_seq_inner hi =>
        exact (ih st V _ _ hcfg htr hbel.1 hV hpc hdefs hwf hb htok hdecl hnext hi).imp id
          (seq_lift rfl)
    | stmts ss e =>
      cases h with
      | step_seq_inner hi =>
        exact (ih st V _ _ hcfg htr hbel.1 hV hpc hdefs hwf hb htok hdecl hnext hi).imp id
          (seq_lift rfl)
    | block l fr i =>
      cases h with
      | step_seq_inner hi =>
        exact (ih st V _ _ hcfg htr hbel.1 hV hpc hdefs hwf hb htok hdecl hnext hi).imp id
          (seq_lift rfl)
    | seq i r =>
      cases h with
      | step_seq_inner hi =>
        exact (ih st V _ _ hcfg htr hbel.1 hV hpc hdefs hwf hb htok hdecl hnext hi).imp id
          (seq_lift rfl)
    | seqs i k =>
      cases h with
      | step_seq_inner hi =>
        exact (ih st V _ _ hcfg htr hbel.1 hV hpc hdefs hwf hb htok hdecl hnext hi).imp id
          (seq_lift rfl)
  | seqs inner k ih =>
    intro st V evs c' hcfg htr hbel hV hpc hdefs hwf hb htok hdecl hnext h
    have hw := wrapSeqs_next (pre := c.pre) (M := M) (st := st) (IConfig.absV M V inner) (k + 1)
    have htoki : TypesOK st (IConfig.absV M V inner).getEnv.store := by
      have := htok; simp only [IConfig.absV, Config.getEnv_wrapSeqs] at this; exact this
    rcases StepStmtE.wrapSeqs_inv h with ⟨c'', hi, rfl⟩ | ⟨ρ, hρ, rfl, rfl⟩ | ⟨l, ρ, hρ, rfl, rfl⟩
    · have step_ih := ih st V _ _ hcfg htr hbel hV hpc hdefs hwf hb htoki (hw.2.1.mp hdecl)
        (hw.1.mp hnext) hi
      rcases step_ih with hf | hc
      · exact Or.inl (hw.2.2.mpr hf)
      · cases inner with
        | terminal => cases hi
        | exiting => cases hi
        | _ =>
          refine Or.inr (seqs_lift ?_ hc)
          simp only [structuredShape, stepInterp]
          congr 1; funext i; cases i <;> rfl
    · cases inner with
      | terminal env =>
        cases hρ
        cases k with
        | zero =>
          exact Or.inr (out_tracks (ic' := .stmts [] env) (st' := st) (List.mem_singleton_self _)
            rfl hpc hcfg trivial rfl rfl htoki hV hdefs hwf hwf.2.2)
        | succ k =>
          exact Or.inr (out_tracks (ic' := .seqs (.stmts [] env) k) (st' := st)
            (List.mem_singleton_self _) rfl hpc hcfg trivial rfl rfl
            (by simp only [Config.getEnv_wrapSeqs]; exact htoki) hV hdefs hwf hwf.2.2)
      | stmt | stmts | exiting | block | seq => cases hρ
      | seqs i j => simp [IConfig.absV, Config.wrapSeqs] at hρ
    · cases inner with
      | exiting l' env =>
        cases hρ
        cases k with
        | zero =>
          exact Or.inr (out_tracks (ic' := .exiting l env) (st' := st)
            (List.mem_singleton_self _) rfl hpc hcfg trivial rfl rfl htoki hV hdefs hwf hwf.2.2)
        | succ k =>
          exact Or.inr (out_tracks (ic' := .seqs (.exiting l env) k) (st' := st)
            (List.mem_singleton_self _) rfl hpc hcfg trivial rfl rfl
            (by simp only [Config.getEnv_wrapSeqs]; exact htoki) hV hdefs hwf hwf.2.2)
      | stmt | stmts | terminal | block | seq => cases hρ
      | seqs i j => simp [IConfig.absV, Config.wrapSeqs] at hρ
  | block l fr inner ih =>
    intro st V evs c' hcfg htr hbel hV hpc hdefs hwf hb htok hdecl hnext h
    obtain ⟨hpd, hps, hcfgi⟩ := hcfg
    obtain ⟨hex, htri⟩ := htr
    obtain ⟨hpb, hbeli⟩ := hbel
    -- Leaving the block: the exit store stands for the reference's projection, and is tracked.
    have hleave : ∀ env : @IEnv Expression (symLang c), inner = .terminal env ∨
        (∃ l', inner = .exiting l' env) →
        CfgOK M V st.next (.terminal { env with store := fr.exit env.store }) ∧
        IEnv.absV M V { env with store := fr.exit env.store } =
          { IEnv.absV M V env with
            store := (projectStore (absStoreV M V fr.parent.get) (IEnv.absV M V env).store) } ∧
        TypesOK st (projectStore (absStoreV M V fr.parent.get) (IEnv.absV M V env).store) := by
      intro env henv
      have hexit : (fr.exit env.store).get = RStore.project fr.parent.get env.store.get := by
        apply ScopeFrame.exit_eq
        rcases henv with rfl | ⟨l', rfl⟩ <;> exact hex
      have hcfge : StoreOK M c.pre st.next V env.store.get ∧ env.factory = M.factory := by
        rcases henv with rfl | ⟨l', rfl⟩ <;> exact hcfgi
      refine ⟨⟨by rw [hexit]; exact storeOK_project _ hcfge.1, hcfge.2⟩, ?_, ?_⟩
      · simp only [IEnv.absV, hexit, absStoreV_project _ hpd]
      · intro y ty w hy hw
        have htok' : TypesOK st (IEnv.absV M V env).store := by
          rcases henv with rfl | ⟨l', rfl⟩ <;> exact htok
        simp only [projectStore] at hw
        split at hw
        · exact htok' y ty w hy hw
        · cases hw
    cases inner with
    | terminal env =>
      cases h with
      | step_block_done =>
        obtain ⟨hok, habs, hty⟩ := hleave env (.inl rfl)
        exact Or.inr (out_tracks (ic' := .terminal { env with store := fr.exit env.store })
          (st' := st) (List.mem_singleton_self _) rfl hpc hok trivial
          (by simp only [IConfig.absV, habs]) rfl hty hV hdefs hwf hwf.2.2)
      | step_block_body hi => cases hi
    | exiting l' env =>
      obtain ⟨hok, habs, hty⟩ := hleave env (.inr ⟨l', rfl⟩)
      cases h with
      | step_block_exit_match hl =>
        refine Or.inr (out_tracks (ic' := .terminal { env with store := fr.exit env.store })
          (st' := st) ?_ rfl hpc hok trivial (by simp only [IConfig.absV, habs]) rfl hty hV hdefs
          hwf hwf.2.2)
        show _ ∈ (if l = some l' then _ else _ : ForkM _) c st
        simp only [hl, ↓reduceIte]
        exact List.mem_singleton_self _
      | step_block_exit_mismatch hl =>
        refine Or.inr (out_tracks (ic' := .exiting l' { env with store := fr.exit env.store })
          (st' := st) ?_ rfl hpc ⟨hok.1, hok.2⟩ trivial (by simp only [IConfig.absV, habs]) rfl hty
          hV hdefs hwf hwf.2.2)
        show _ ∈ (if l = some l' then _ else _ : ForkM _) c st
        simp only [hl, ↓reduceIte]
        exact List.mem_singleton_self _
      | step_block_body hi => cases hi
    | stmt s e =>
      cases h with
      | step_block_body hi =>
        exact (ih st V _ _ hcfgi htri hbeli hV hpc hdefs hwf hb htok hdecl hnext hi).imp id
          (block_lift rfl hex hpb hpd hps hcfgi hi)
    | stmts ss e =>
      cases h with
      | step_block_body hi =>
        exact (ih st V _ _ hcfgi htri hbeli hV hpc hdefs hwf hb htok hdecl hnext hi).imp id
          (block_lift rfl hex hpb hpd hps hcfgi hi)
    | block l2 fr2 i =>
      cases h with
      | step_block_body hi =>
        exact (ih st V _ _ hcfgi htri hbeli hV hpc hdefs hwf hb htok hdecl hnext hi).imp id
          (block_lift rfl hex hpb hpd hps hcfgi hi)
    | seq i r =>
      cases h with
      | step_block_body hi =>
        exact (ih st V _ _ hcfgi htri hbeli hV hpc hdefs hwf hb htok hdecl hnext hi).imp id
          (block_lift rfl hex hpb hpd hps hcfgi hi)
    | seqs i k =>
      cases h with
      | step_block_body hi =>
        exact (ih st V _ _ hcfgi htri hbeli hV hpc hdefs hwf hb htok hdecl hnext hi).imp id
          (block_lift rfl hex hpb hpd hps hcfgi hi)

/-! ## Monotonicity in the counter -/

/-- `CfgOK` holds at every larger counter. -/
private theorem cfgOK_mono {c : ExploreCfg} {M : ModeledFactory CoreLParams}
    {V : ValStore CoreLParams} {n m : Nat} (hnm : n ≤ m) :
    ∀ {i : StmtConfig c}, CfgOK M V n i → CfgOK M V m i := by
  letI := symLang c
  intro i
  induction i with
  | stmt | stmts | terminal | exiting =>
    exact fun h => ⟨⟨h.1.1.mono hnm, h.1.2.1, h.1.2.2⟩, h.2⟩
  | block _ _ _ ih => exact fun h => ⟨h.1, h.2.1, ih h.2.2⟩
  | seq _ _ ih => exact ih
  | seqs _ _ ih => exact ih

/-! ## The step from the explorer's step input -/

/-- The path records, for the `init` the explorer configuration runs next, its declared type
    (when a monotype), if it does for the configuration's deepest statement. -/
private theorem declOK_of_deepest {c : ExploreCfg} {M : ModeledFactory CoreLParams}
    {V : ValStore CoreLParams} {st : PathState} :
    ∀ ic : StmtConfig c,
      (∀ x ty e md env,
        deepest ic = (letI := symLang c; .stmt (.cmd (.cmd (.init x ty e md))) env) →
        ∀ mty, ty.toMonoType? = some mty → st.types[x]? = some mty) →
      DeclOK st (IConfig.absV M V ic) := by
  letI := symLang c
  intro ic
  induction ic with
  | stmt s e =>
    intro h
    cases s with
    | cmd cmd =>
      cases cmd with
      | cmd b =>
        cases b with
        | init x ty ex md => exact h x ty ex md e rfl
        | _ => trivial
      | call => trivial
    | _ => trivial
  | seq _ _ ih => exact fun h => ih h
  | block _ _ _ ih => exact fun h => ih h
  | seqs inner k ih =>
    intro h
    exact (wrapSeqs_next (pre := c.pre) (M := M) (st := st) _ (k + 1)).2.1.mpr (ih h)
  | _ => intro _; trivial

/-- A reference step from the configuration an explorer configuration stands for, whose deepest
    statement is `init x`, needs `x` unbound in the store that statement runs in. -/
private theorem init_unbound {c : ExploreCfg} {M : ModeledFactory CoreLParams}
    {V : ValStore CoreLParams} {π : String → Option Procedure} {x : CoreIdent}
    {ty : Expression.Ty} {e : ExprOrNondet Expression} {md : MetaData Expression}
    {env : @IEnv Expression (symLang c)} :
    ∀ (ic : StmtConfig c) {evs : Trace Expression} {c' : Config Expression Command},
      deepest ic = (letI := symLang c; .stmt (.cmd (.cmd (.init x ty e md))) env) →
      StepStmtE Expression (EvalCommandE π) (IConfig.absV M V ic) evs c' →
      (IEnv.absV M V env).store x = none := by
  letI := symLang c
  intro ic
  induction ic with
  | stmt s e' =>
    intro evs c' hd h
    simp only [deepest] at hd
    cases hd
    cases h with
    | step_cmd hc =>
      have hb := evalCommandE_cmd_inv hc
      cases e with
      | det e => exact (EvalCmdE.init_det_inv hb).choose_spec.2.1
      | nondet => exact (EvalCmdE.init_nondet_inv hb).choose_spec.2.1
  | seq inner rest ih =>
    intro evs c' hd h
    simp only [deepest] at hd
    cases inner with
    | terminal => simp [deepest] at hd
    | exiting => simp [deepest] at hd
    | _ => cases h with | step_seq_inner hi => exact ih hd hi
  | block l fr inner ih =>
    intro evs c' hd h
    simp only [deepest] at hd
    cases inner with
    | terminal => simp [deepest] at hd
    | exiting => simp [deepest] at hd
    | _ => cases h with | step_block_body hi => exact ih hd hi
  | seqs inner k ih =>
    intro evs c' hd h
    simp only [deepest] at hd
    rcases StepStmtE.wrapSeqs_inv h with ⟨c'', hi, -⟩ | ⟨ρ, hρ, -, -⟩ | ⟨l, ρ, hρ, -, -⟩
    · exact ih hd hi
    · cases inner <;> simp_all [deepest, IConfig.absV, Config.wrapSeqs]
    · cases inner <;> simp_all [deepest, IConfig.absV, Config.wrapSeqs]
  | stmts => intro _ _ hd; simp [deepest] at hd
  | terminal => intro _ _ hd; simp [deepest] at hd
  | exiting => intro _ _ hd; simp [deepest] at hd

/-- The configuration an explorer configuration stands for has the environment its leaf stands
    for. -/
private theorem getEnv_absV {c : ExploreCfg} {M : ModeledFactory CoreLParams}
    {V : ValStore CoreLParams} :
    ∀ i : StmtConfig c, (IConfig.absV M V i).getEnv =
      IEnv.absV M V (@IConfig.getEnv Expression Command (symLang c) (deepest i)) := by
  letI := symLang c
  intro i
  induction i with
  | seq _ _ ih => exact ih
  | block _ _ _ ih => exact ih
  | seqs _ _ ih => simp only [IConfig.absV, Config.getEnv_wrapSeqs, deepest]; exact ih
  | _ => rfl

/-- What the explorer declares at a configuration is an `init` the deepest statement runs, at its
    declared monotype. -/
private theorem declares_spec {c : ExploreCfg} {ic : StmtConfig c} {x : CoreIdent}
    {mty : LMonoTy} (h : (structuredShape c).declares ic = some (x, mty)) :
    ∃ ty e md env, deepest ic = (letI := symLang c; .stmt (.cmd (.cmd (.init x ty e md))) env) ∧
      ty.toMonoType? = some mty := by
  letI := symLang c
  simp only [structuredShape] at h
  split at h
  · rename_i cmd env hd
    cases cmd with
    | cmd b =>
      cases b with
      | init x' ty e md =>
        simp only [initDecl?, Option.map_eq_some_iff, Prod.mk.injEq] at h
        obtain ⟨m, hm, rfl, rfl⟩ := h
        exact ⟨ty, e, md, env, hd, hm⟩
      | _ => simp [initDecl?] at h
    | call => simp [initDecl?] at h
  · cases h

/-- **One step of a structured body, from the explorer's step input.** `structured_step_tracks`
    for the step the explorer takes: from `stepInput` at a seed at least the path's counter, with
    the path's recorded types before the step input records the declared type of the `init` the
    configuration runs next. -/
private theorem structured_step_tracks_input {c : ExploreCfg} {M : ModeledFactory CoreLParams}
    {π : String → Option Procedure} (fuel : Nat) (hF : ExplorerFactoryOK M.factory)
    (ic : StmtConfig c) (st : PathState) (V : ValStore CoreLParams) (evs : Trace Expression)
    (c' : Config Expression Command) (seed : Nat) (hseed : st.next ≤ seed)
    (hcfg : CfgOK M V st.next ic) (htr : @IConfig.Tracked Expression Command (symLang c) _ ic)
    (hbel : CfgBelow c st.next ic) (hV : VBelow M c.pre st.next V) (hpc : PCTrue M V st.pc)
    (hdefs : DefsTrue M V st.defs) (hwf : PathWF V st) (hb : PathBelow c.pre st.next st)
    (htok : TypesOK st (IConfig.absV M V ic).getEnv.store)
    (hnext : NextOK c.pre M (IConfig.absV M V ic))
    (hstep : StepStmtE Expression (EvalCommandE π) (IConfig.absV M V ic) evs c') :
    AssumeFails M (IConfig.absV M V ic) ∨
      StmtStepConcl c M fuel ic (stepInput (structuredShape c) ic st seed) V evs c' := by
  letI := symLang c
  have hb' : PathBelow c.pre (stepInput (structuredShape c) ic st seed).next
      (stepInput (structuredShape c) ic st seed) :=
    ⟨fun p hp => (hb.pc p hp).mono hseed, fun o ho => by simp [stepInput] at ho,
      hb.defs.mono hseed, hb.memo⟩
  have htypes : ∀ y ty, (stepInput (structuredShape c) ic st seed).types[y]? = some ty →
      st.types[y]? = some ty ∨ ∃ ty0 e md env, deepest ic = .stmt (.cmd (.cmd
        (.init y ty0 e md))) env ∧ ty0.toMonoType? = some ty := by
    intro y ty hy
    simp only [stepInput] at hy
    split at hy
    · rename_i x mty hdec
      by_cases hyx : x = y
      · subst hyx
        rw [Std.TreeMap.getElem?_insert_self] at hy
        obtain ⟨ty0, e, md, env, hd, hm⟩ := declares_spec hdec
        exact .inr ⟨ty0, e, md, env, hd, by rw [hm, hy]⟩
      · rw [Std.TreeMap.getElem?_insert, ite_eq_right (mt Std.LawfulEqCmp.eq_of_compare hyx)] at hy
        exact .inl hy
    · exact .inl hy
  have htok' : TypesOK (stepInput (structuredShape c) ic st seed)
      (IConfig.absV M V ic).getEnv.store := by
    intro y ty w hy hw
    rcases htypes y ty hy with h | ⟨ty0, e, md, env, hd, _⟩
    · exact htok y ty w h hw
    · have hunb := init_unbound ic hd hstep
      rw [getEnv_absV, hd] at hw
      simp only [IConfig.getEnv] at hw
      rw [hunb] at hw; cases hw
  have hdecl : DeclOK (stepInput (structuredShape c) ic st seed) (IConfig.absV M V ic) :=
    declOK_of_deepest ic fun x ty e md env hd mty hm => by
      have hdec : (structuredShape c).declares ic = some (x, mty) := by
        simp only [structuredShape, hd, initDecl?, hm, Option.map_some]
      simp only [stepInput, hdec, Std.TreeMap.getElem?_insert_self]
  exact structured_step_tracks fuel hF ic _ V evs c' (cfgOK_mono hseed hcfg) htr
    (CfgBelow.mono hseed hbel) (hV.mono hseed) hpc hdefs hwf hb' htok' hdecl hnext hstep

/-! ## Valid obligations, no failing assertion -/

/-- A reference step from the configuration an explorer configuration stands for, whose next
    statement is an `assume` or an `assert` whose condition is not true, emits events ending with
    the assumption of that condition, which does not hold under `evalInterp`. -/
private theorem assumeFails_step {c : ExploreCfg} {M : ModeledFactory CoreLParams}
    {V : ValStore CoreLParams} {π : String → Option Procedure} :
    ∀ (ic : StmtConfig c) {evs : Trace Expression} {c' : Config Expression Command},
      AssumeFails M (IConfig.absV M V ic) →
      StepStmtE Expression (EvalCommandE π) (IConfig.absV M V ic) evs c' →
      ∃ pre a, evs = pre ++ [.assume a] ∧
        ¬ (BigStep.evalInterp (P := Expression)).holds () a := by
  letI := symLang c
  intro ic
  induction ic with
  | stmt s e =>
    intro evs c' hf h
    cases s with
    | cmd cmd =>
      cases cmd with
      | cmd b =>
        cases b with
        | assume l ex md =>
          cases h with
          | step_cmd hc =>
            obtain ⟨-, rfl⟩ := EvalCmdE.assume_inv (evalCommandE_cmd_inv hc)
            exact ⟨[], _, rfl, hf⟩
        | assert l ex md =>
          cases h with
          | step_cmd hc =>
            obtain ⟨-, rfl⟩ := EvalCmdE.assert_inv (evalCommandE_cmd_inv hc)
            exact ⟨[_], _, rfl, hf⟩
        | _ => exact hf.elim
      | call => exact hf.elim
    | _ => exact hf.elim
  | seq inner rest ih =>
    intro evs c' hf h
    cases inner with
    | terminal => exact hf.elim
    | exiting => exact hf.elim
    | _ => cases h with | step_seq_inner hi => exact ih hf hi
  | block l fr inner ih =>
    intro evs c' hf h
    cases inner with
    | terminal => exact hf.elim
    | exiting => exact hf.elim
    | _ => cases h with | step_block_body hi => exact ih hf hi
  | seqs inner k ih =>
    intro evs c' hf h
    have hf' : AssumeFails M (IConfig.absV M V inner) :=
      (wrapSeqs_next (pre := c.pre) (M := M) (st := {}) _ (k + 1)).2.2.mp hf
    rcases StepStmtE.wrapSeqs_inv h with ⟨c'', hi, -⟩ | ⟨ρ, hρ, -, -⟩ | ⟨l, ρ, hρ, -, -⟩
    · exact ih hf' hi
    · rw [hρ] at hf'; exact hf'.elim
    · rw [hρ] at hf'; exact hf'.elim
  | _ => intro _ _ hf; exact hf.elim

/-! ## The structured instance of the step simulation -/

/-- The structured instance's reference configuration is `IConfig.absV`. -/
private theorem structuredRefSim_absV (c : ExploreCfg) (M : ModeledFactory CoreLParams)
    (π : String → Option Procedure) : (structuredRefSim c M π).absV = IConfig.absV M := rfl

/-- `StmtStepConcl` is the step simulation's conclusion for the structured instance. -/
private theorem StmtStepConcl.refSim {c : ExploreCfg} {M : ModeledFactory CoreLParams}
    {π : String → Option Procedure} {fuel : Nat} {ic : StmtConfig c} {st : PathState}
    {V : ValStore CoreLParams} {evs : Trace Expression} {c' : Config Expression Command}
    (h : StmtStepConcl c M fuel ic st V evs c') :
    (structuredRefSim c M π).StepConcl fuel ic st V evs c' := by
  obtain ⟨o, ho, ⟨ic', V', os, hos, hok, htr, habs, hag, hVb, rest⟩ | hs⟩ := h
  · exact ⟨o, ho, Or.inl ⟨ic', V', os, hos, ⟨hok, htr⟩, habs, hag, hVb, rest⟩⟩
  · exact ⟨o, ho, Or.inr hs⟩

/-- **The structured instance is sound**, under a factory meeting `ExplorerFactoryOK`. -/
theorem structuredRefSim_sound {c : ExploreCfg} {M : ModeledFactory CoreLParams}
    {π : String → Option Procedure} (hF : ExplorerFactoryOK M.factory) :
    (structuredRefSim c M π).Sound where
  endsAllowed := structuredShape_endsAllowed c
  keepsBelow := structured_stepKeeps_below
  below_mono := fun hnm h => CfgBelow.mono hnm h
  seedFresh := fun fuel seed ic st hk hpc hdefs hmemo o ho =>
    (structured_step_seed_fresh fuel seed ic st hk hpc hdefs hmemo o ho).2.1
  finished_final := fun V ic hf evs r h => by
    cases ic with
    | terminal e => cases h
    | _ => simp [structuredShape] at hf
  assumeFails_step := fun _ ic _ _ hf h => assumeFails_step ic hf h
  step := fun fuel ic st V evs r' seed hseed _ hinv hbel hV hpc hdefs hwf hb htok hnext hs =>
    (structured_step_tracks_input fuel hF ic st V evs r' seed hseed hinv.1 hinv.2 hbel hV hpc
      hdefs hwf hb htok hnext hs).imp_right StmtStepConcl.refSim

/-! ## The start of a structured procedure -/

/-- The start of a run of a structured procedure is tracked: for a procedure `p` with a
    structured body `body` and entry values `ent` of `M` of the formals' types: the explorer's
    start (`structuredProcStart` with `M`'s factory, `procStartState`) has the tracking property
    of the structured instance (`RefSim.Tracks`, with no obligations) against any reference run
    of the start's statements from the entry store (`procEntryStore`), under the start model
    (`procStartV`), for formals meeting `ProcFormalsOK`. -/
private theorem structured_start_tracks {cfg : ExploreCfg} {M : ModeledFactory CoreLParams}
    {π : String → Option Procedure} {p : Procedure} {extraNames : List String} {tag : String}
    {free : Bool} (hfree : ProcNamesFree free p) {body : List Statement}
    {ent : CoreIdent → SemValue} {evsT : Trace Expression}
    {cEnd : Config Expression Command}
    (hwf : ProcFormalsOK p) (hent : EntryValuesOK M p ent)
    (hrun : StepStmtStarE Expression (EvalCommandE π)
      (.stmts ((procPres p).map (fun c => Stmt.cmd (CmdExt.cmd c)) ++ body ++
          (procPosts p).map (fun c => Stmt.cmd (CmdExt.cmd c)))
        { store := procEntryStore p ent, factory := M }) evsT cEnd) :
    (structuredRefSim (procCfg cfg p extraNames tag free) M π).Tracks
      (.stmts ((procPres p).map (fun c => Stmt.cmd (CmdExt.cmd c)) ++ body ++
          (procPosts p).map (fun c => Stmt.cmd (CmdExt.cmd c)))
        { store := procEntryStore p ent, factory := M }) cEnd evsT
      (structuredProcStart cfg M.factory p extraNames tag body free)
      (procStartState cfg p extraNames tag free) [] := by
  obtain ⟨hσ, hV, habs⟩ := procStart_storeOK (cfg := cfg) (extraNames := extraNames) (tag := tag)
    hfree
    hent
  have hc : IConfig.absV M (procStartV (procCfg cfg p extraNames tag free).pre p ent)
      (structuredProcStart cfg M.factory p extraNames tag body free) =
      .stmts ((procPres p).map (fun c => Stmt.cmd (CmdExt.cmd c)) ++ body ++
          (procPosts p).map (fun c => Stmt.cmd (CmdExt.cmd c)))
        { store := procEntryStore p ent, factory := M } := by
    simp only [structuredProcStart, IConfig.absV, IEnv.absV, habs]
  refine ⟨procStartV (procCfg cfg p extraNames tag free).pre p ent, [], evsT, _,
    ⟨⟨hσ, rfl⟩, trivial⟩, hV,
    by simp [PCTrue, procStartState], by simp [DefsTrue, procStartState],
    ⟨by simp [DefsWF, procStartState], by simp [procStartState], by simp [procStartState]⟩,
    ?_, rfl, ?_, ?_, rfl, by simp [EvsMatch],
    fun _ h => by simp at h⟩
  · rw [structuredRefSim_absV, hc]; exact procStart_typesOK hwf hent
  · rw [structuredRefSim_absV, hc]; exact .refl _
  · rw [structuredRefSim_absV, hc]; exact hrun

/-- The reference configuration a run of a structured procedure `p` with body `body` starts from,
    under the modeled factory `M` with the entry values `ent`: the body wrapped in its contract
    (`Procedure.contractWrapped`) in the entry store (`procEntryStore`). -/
@[expose] def structuredEntryConfig (M : ModeledFactory CoreLParams) (p : Procedure)
    (body : List Statement) (ent : CoreIdent → SemValue) : Config Expression Command :=
  .stmts (p.contractWrapped body) { store := procEntryStore p ent, factory := M }

/-- The start's path state of a run is below its counter (`PathBelow`): it has no path
    condition, obligations or definitions. -/
private theorem procStartState_below (cfg : ExploreCfg) (p : Procedure) (extraNames : List String)
    (tag : String) {free : Bool} (pre : String) (n : Nat) :
    PathBelow pre n (procStartState cfg p extraNames tag free) :=
  ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h), MemoSound.empty _⟩

/-- **A failing check of a run of a structured procedure has a matching obligation.** For a
    reference run from the procedure's entry configuration emitting `evs0 ++ [ev]`, where `ev`
    is a check and the assumptions of `evs0` hold, some obligation on the way to some node of
    the explorer's tree matches `ev` under some valuation (`ObMatches`). -/
private theorem structured_proc_linkW {σ : Type} (cfg : ExploreCfg) (maxSteps runFuel : Nat)
    (M : ModeledFactory CoreLParams) (p : Procedure) (cl : ExplorerClient σ)
    (start? : Option σ) (extraNames : List String) (tag : String) {body : List Statement}
    {isOpaque : Bool} (hb : p.body = .structured body isOpaque) {π : String → Option Procedure}
    (hF : ExplorerFactoryOK M.factory) {free : Bool} (hfree : ProcNamesFree free p)
    (hwf : ProcFormalsOK p) {ent : CoreIdent → SemValue} (hent : EntryValuesOK M p ent)
    {evsT : Trace Expression} {cEnd : Config Expression Command}
    (hrun : StepStmtStarE Expression (EvalCommandE π)
      (structuredEntryConfig M p body ent) evsT cEnd)
    (hok : ∀ evs x, StepStmtStarE Expression (EvalCommandE π)
      (structuredEntryConfig M p body ent) evs x →
        NextOK (procCfg cfg p extraNames tag free).pre M x)
    (hc : (exploreProcWith cfg maxSteps runFuel M.factory p cl start? extraNames tag
      (pol := .never) (procNamesFree := free)).result.completeness = .complete)
    {evs0 : Trace Expression} {ev : Event Expression} (htr : evsT = evs0 ++ [ev])
    (hA : Trace.AssumptionsHold Expression (BigStep.evalInterp (P := Expression)) () evs0)
    (hev : ∀ a, ev ≠ .assume a) :
    ∃ i, ∃ o ∈ chainObls (exploreProcWith cfg maxSteps runFuel M.factory p cl start?
      extraNames tag (pol := .never) (procNamesFree := free)).result.nodes i,
      ∃ V, ObMatches M V o ev := by
  obtain ⟨start, hj, hcfg, hst, -, hnodes⟩ :=
    exploreProcWith_structured cfg maxSteps runFuel M.factory p cl start? extraNames tag hb free
  rw [completeness_of_nodes hnodes] at hc
  rw [hnodes]
  unfold structuredEntryConfig at hrun hok
  rw [contractWrapped_eq] at hrun hok
  have hstart := structured_start_tracks (cfg := cfg) (extraNames := extraNames) (tag := tag)
    (body := body) hfree hwf hent hrun
  rw [← hcfg, ← hst] at hstart
  have hq := procStart_structured_below cfg M.factory p extraNames tag hb
    hF.wf free hfree
  refine RefSim.failure_matched (structuredRefSim_sound hF) _ _ evsT hok hj hstart ⟨?_, ?_⟩ hc
    htr hA hev
  · rw [hcfg, hst]; exact hq
  · rw [hst]; exact procStartState_below ..

end -- public section

end Core.SymExec
