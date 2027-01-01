/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PathExplorer.RefSimMergeCFG
public import Strata.Languages.Core.PathExplorer.RefSimFrameCFG
public import Strata.Languages.Core.PathExplorer.RefSemWellTypedCFG
public import Strata.Languages.Core.PathExplorer.TreeRun.StepGroundCFG
public import Strata.Languages.Core.PathExplorerSiblings
public import Strata.Languages.Core.PathExplorerComplete
import all Strata.Languages.Core.PathExplorer.RefSim
import all Strata.Languages.Core.PathExplorer.RefSimCmd
import all Strata.Languages.Core.PathExplorer.RefSimCFG
import all Strata.Languages.Core.PathExplorer.RefSimStart
import all Strata.Languages.Core.PathExplorer.RefSimDeclCFG
import all Strata.Languages.Core.PathExplorer.RefSimMergeCFG
import Strata.Languages.Core.PathExplorer.RefSimMergeCover
import all Strata.Languages.Core.PathExplorer.RefSemWellTypedCFG
import all Strata.Languages.Core.PathExplorer.ProcStart
import all Strata.Languages.Core.PathExplorer.ProcStartCFG
import all Strata.Languages.Core.PathExplorer.TreeRun.Names
import all Strata.Languages.Core.PathExplorer.TreeRun.CFG
import all Strata.Languages.Core.PathExplorer.TreeRun.MergeNames
import all Strata.Languages.Core.PathExplorer.TreeRun.MergeNamesCFG
import all Strata.Languages.Core.PathExplorer.TreeRun.OblKnown
import all Strata.Languages.Core.PathExplorer.TreeRun.StepGround
import all Strata.Languages.Core.PathExplorer.TreeRun.StepGroundCFG
import all Strata.Languages.Core.PathExplorer.TreeRun.Scope
import all Strata.Languages.Core.PathExplorer.Typing.Core
import all Strata.Languages.Core.PathExplorer.Typing.Loop
import all Strata.Languages.Core.PathExplorer.Typing.CFG
import all Strata.Languages.Core.PathExplorer.Typing.MergeCFG
import all Strata.Languages.Core.PathExplorer
import all Strata.Languages.Core.PathExplorerProps
import all Strata.Languages.Core.PathExplorerFresh
import all Strata.Languages.Core.PathExplorerMerging
import all Strata.Languages.Core.PathExplorerJoins
import all Strata.Languages.Core.PathExplorerSiblings
import all Strata.Languages.Core.PathExplorerSymTable
import all Strata.Languages.Core.PathExplorerComplete
import Strata.Languages.Core.Typing.Props.TypingSpecProps

/-! # CFG runs track every reference run under any merge policy

The path explorer (`--vcgen symexec`) on a CFG body `G`, under any merge policy, covers every
reference run (`StepCFGE` with `EvalCommandE π`) that its start tracks: a failing check of the
run has a matching obligation among the explorer's obligations
(`cfg_failure_matched`; for a CFG procedure's run from its entry configuration, for a
procedure the type checker accepts, `cfg_proc_failure_matched_anyPolicy`).

The proof instantiates the coverage with one table of the run's symbols
(`cfg_covers_symTable`) with
* the per-path facts `cmcBase`: the configuration and path state below the counter, the path's
  scoping (`PathIn`, `BlockCfgIn`), typing (`LiveT` for `BlockCfgTyped`), drawn symbols from the
  start's counter on (`ChoicesFrom`), grounded path condition (`PcGround`), the blocks that
  declare the locals its store binds (`CFGDeclsAt`) and base store; steps keep them
  (`cmc_stepSem`) and so do merges (`cmc_mergeSem`);
* the followed path's property `RefSim.TrackW` up to `CFGDropExt`
  (`PathExplorer/RefSimMergeCover`): the tracking property of the CFG step simulation up to the
  locals merges leave out (`RefSim.TracksUpTo` of `cfgRefSim` with `CFGDropExt`) and
  obligations that know only names the path knows (`OblKnown`); steps keep it
  (`RefSim.trackW_step` with `cfgRefSim_extFrame`, `cfg_step_oblKnown`), or the tracking
  property's escape (`RefSim.TrackBl`) holds, and merges keep it from either branch
  (`cfg_merge_tracks`, `mergeBranches_oblKnown`); a run covered with these has an obligation
  matching a failing check (`RefSim.symCovered_failure_matched`).

`cfg_proc_failure_matched_anyPolicy` concludes with an obligation of the run; that the
obligation procedure body written from the run's tree reaches the matching check is
`claim_of_matched`. The link for the merge policy `never`, `cfg_proc_failure_matched`, states a
different fact: it takes the per-block scopes (`CFGScopes`) and a typed contract
(`ProcSpecTyped`), each in a context of its own, where `cfg_proc_failure_matched_anyPolicy` takes
the type checker's acceptance of the procedure (`ProcWellTyped`), one context for the body and the
contract; and it names the obligation's path (`chainObls`).
-/

namespace Core.SymExec

open Imperative Lambda TypeSpec

section MergeCoverCFG

variable {scfg : ExploreCfg}

/-- The per-path facts at the counter `n`, for a factory `F`, start names `B`, the typing
    `BlockCfgTyped` of the CFG `G` (context `C`, program `P`, labels `Ok`, per-block scopes
    `Sc`), reachable blocks `R` and body scopes `ts`, a base store `b0` and the start's counter
    `n0`: the configuration and path state are below `n`, the path's counter is at most `n` and
    `n` at least `n0`, the path is `PathIn` with its configuration `BlockCfgIn` the names it
    knows, it is `LiveT`, its drawn symbols are from `n0` on, its path condition is `PcGround`,
    it is `CFGDeclsAt`, and its configuration reads `b0`. -/
private def cmcBase (F : Lambda.Factory CoreLParams) (B : NameSet) (C : LContext CoreLParams)
    (P : Program) (G : Core.DetCFG) (Ok : String → Prop) (Sc : String → TypeScopes)
    (R : String → Prop) (ts : TypeScopes) (b0 : RStore Expression) (n0 n : Nat)
    (c : BlockConfig scfg) (st : PathState) : Prop :=
  BlockCfgBelow scfg n c ∧ StateBelow scfg.pre n st ∧ st.next ≤ n ∧ n0 ≤ n ∧
    PathIn scfg.pre B st ∧ BlockCfgIn scfg F (PathKnown B st) c ∧
    LiveT scfg.pre (fun T k => BlockCfgTyped scfg C P G Ok Sc T k) (c, st) ∧
    ChoicesFrom scfg.pre n0 st.choices ∧ PcGround F st.pc ∧ CFGDeclsAt G R ts c st ∧
    (letI := symLang scfg; ((cfgShape scfg G).env c).store.base = b0)

variable {F : Lambda.Factory CoreLParams} {B : NameSet} {C : LContext CoreLParams}
  {P : Program} {G : Core.DetCFG} {Ok : String → Prop} {Sc : String → TypeScopes}
  {R : String → Prop} {ts : TypeScopes} {b0 : RStore Expression} {n0 : Nat}
  {M : ModeledFactory CoreLParams} {π : String → Option Procedure}
  {r₀ rEnd : CFGConfig String Command Expression} {evsT : Trace Expression}

/-- `cmcBase` holds at every larger counter. -/
private theorem cmcBase_mono :
    ∀ n n' (c : BlockConfig scfg) st, n ≤ n' → cmcBase F B C P G Ok Sc R ts b0 n0 n c st →
      cmcBase F B C P G Ok Sc R ts b0 n0 n' c st :=
  fun _ _ _ _ h ⟨h1, h2, h3, h4, rest⟩ =>
    ⟨BlockCfgBelow.mono h h1, h2.mono h, Nat.le_trans h3 h, Nat.le_trans h4 h, rest⟩

/-- **CFG steps keep `cmcBase` and `RefSim.TrackW`, or `RefSim.TrackBl` holds**
    (`StepSemBodyS`), for a CFG `G` that is `CFGScoped` and that the CFG type checker accepts
    (`CFGWellTypedWith`, with reachable blocks `R`), a factory meeting `ExplorerFactoryOK` and a
    reference run from `r₀` whose reached configurations meet `CFGNextOK`. -/
private theorem cmc_stepSem {Pw : Program} {Cw : LContext CoreLParams} {Γ : String → TypeScopes}
    (hWs : CFGScoped C P G Ok Sc) (hwt : CFGWellTypedWith Pw Cw ts G R Γ)
    (hF : ExplorerFactoryOK M.factory)
    (hok : ∀ evs x, ReflTransTrace (StepCFGE Expression (EvalCommandE π)) r₀ evs x →
      CFGNextOK scfg.pre M x) :
    StepSemBodyS (cfgShape scfg G) n0 (cmcBase F B C P G Ok Sc R ts b0 n0)
      ((cfgRefSim scfg M π G).TrackW CFGDropExt B r₀ rEnd evsT)
      ((cfgRefSim scfg M π G).TrackBl CFGDropExt r₀ rEnd evsT) := by
  intro n c st hb hend fuel S _
  obtain ⟨hcb, hsb, hle, h0, hpi, hci, hlt, hcf, hpg, hdc, hbase⟩ := hb
  have hfr := cfg_step_seed_fresh G fuel n c st hcb hsb.1 hsb.2.1 hsb.2.2
  refine ⟨fun x hx c' hc' => ?_, fun os hw => ?_⟩
  · obtain ⟨hn, hpb, hcb', -⟩ := hfr x hx
    obtain ⟨hpi', hci'⟩ := cfg_stepKnown G F B fuel c st n hle hci hpi x hx
    obtain ⟨-, hlt'⟩ := cfg_stepTyped hWs F _ fuel c st n hlt hci x hx
    obtain ⟨hcf', hpg'⟩ := cfg_step_choicesFrom_pcGround G fuel c st n hpi hci h0 hcf hpg x hx
    exact ⟨hcb' c' hc', hpb.stateBelow, Nat.le_refl _, Nat.le_trans h0 hn,
      ⟨hpi'.pc, (fun _ h => by cases h), hpi'.defs, hpi'.memo, hpi'.kfun, hpi'.below,
        hpi'.types, hpi'.defFv⟩, hci' c' hc', hlt' c' hc', hcf', hpg',
      cfg_step_declsAt hwt c st hdc fuel n hle x hx c' hc',
      (cfgShape_step_base G fuel c _ x hx c' hc').trans hbase⟩
  · obtain ⟨htr, hko⟩ := hw
    rcases RefSim.trackW_step (cfgRefSim_sound (c := scfg) (π := π) G hF)
        (cfgRefSim_extFrame scfg M π G)
        (fun _ _ _ _ h ⟨hc, hfac⟩ => ⟨⟨hc.1.mono h, hc.2⟩, hfac⟩) hok hle hcb hsb hend htr fuel
      with he | ⟨x, hx, h⟩
    · exact Or.inl he
    · refine Or.inr ⟨x, hx, ?_⟩
      rcases h with ⟨c', hc', htr'⟩ | hs
      · exact Or.inl ⟨c', hc', fun _ _ _ => ⟨htr', cfg_step_oblKnown hle hci hpi hko x hx⟩⟩
      · exact Or.inr hs

/-- **CFG merges keep `cmcBase` and `RefSim.TrackW`** (`MergeSemS`), for a CFG `G` the CFG
    type checker accepts (`CFGWellTypedWith`, with reachable blocks `R`) and start names below
    the start's counter. -/
private theorem cmc_mergeSem {σ : Type} {Pw : Program} {Cw : LContext CoreLParams}
    {Γ : String → TypeScopes} (hwt : CFGWellTypedWith Pw Cw ts G R Γ)
    (hBb : ∀ p, B p → ∃ k < n0, ∃ nm, p.1 = symIdent scfg.pre k nm) :
    MergeSemS (cfgShape scfg G) σ n0 (cmcBase F B C P G Ok Sc R ts b0 n0)
      ((cfgRefSim scfg M π G).TrackW CFGDropExt B r₀ rEnd evsT) := by
  intro j n a b m d u n' _ hag hat h _ ha hb S hS
  obtain ⟨hca, hsa, hna, h0a, hpa, hcia, hla, hfa, hga, hda, hba⟩ := ha
  obtain ⟨hcb, hsb, hnb, -, hpb, hcib, hlb, hfb, hgb, hdb, hbb⟩ := hb
  obtain ⟨hnn, hcm, hsm⟩ := mergeBranches_fresh (P := fun k n => BlockCfgBelow scfg n k)
    (fun _ _ _ h hk => BlockCfgBelow.mono h hk) (cfgShape_joinFresh scfg G) h ⟨hca, hsa⟩
    ⟨hcb, hsb⟩
  obtain ⟨hpm, hcim, hfm, hgm⟩ :=
    cfg_mergeBranches_pathIn h hS hpa hpb hcia hcib hna hnb hfa hfb hga hgb
  have hab : (letI := symLang scfg;
      ((cfgShape scfg G).env a.cfg).store.base = ((cfgShape scfg G).env b.cfg).store.base) :=
    hba.trans hbb.symm
  refine ⟨⟨hcm, hsm, Nat.le_of_eq (mergeBranches_next h).2, Nat.le_trans h0a hnn, hpm, hcim,
    cfg_mergeBranches_liveT h hla hlb, hfm, hgm, cfg_merge_declsAt h hab hda,
    (cfgShape_mergeBranches_base G h).trans hba⟩, fun os hw _ _ _ => ?_⟩
  rcases hw with ⟨htr, hko⟩ | ⟨htr, hko⟩
  · exact ⟨cfg_merge_tracks (.inl rfl) hwt h hat.1 hS hBb hpa hpb hcia hcib hna hnb hfa hfb hga
      hgb hla hlb hag hab hda htr hko, mergeBranches_oblKnown h (.inl hko)⟩
  · exact ⟨cfg_merge_tracks (.inr rfl) hwt h hat.2 hS hBb hpa hpb hcia hcib hna hnb hfa hfb hga
      hgb hla hlb hag hab hdb htr hko, mergeBranches_oblKnown h (.inr hko)⟩

/-- At a start with no path condition, obligations, choices, definitions or memo, the per-path
    facts `cmcBase` hold at the start's counter, with the start's base store, for start names `B`
    below it that are `KnownFunctional`, declared types that are ground and name no symbol
    (`TKeys`), and the configuration below the counter, `BlockCfgIn` the names `B`, typed by its
    declared types (`BlockCfgTyped`) and `CFGDeclsAt`. -/
private theorem cmc_start {σ : Type} {start : Entry (BlockConfig scfg) σ}
    (hpc : start.st.pc = []) (hseg : start.st.segment = []) (hch : start.st.choices = [])
    (hdefs : start.st.defs = []) (hmemo : start.st.memo = {}) (hB : KnownFunctional B)
    (hBb : ∀ p, B p → ∃ k < start.st.next, ∃ nm, p.1 = symIdent scfg.pre k nm)
    (htypes : ∀ (y : CoreIdent) (τ : LMonoTy), start.st.types[y]? = some τ → τ.IsGround)
    (hk : BlockCfgIn scfg F (KnownNames B [] []) start.cfg)
    (hT : BlockCfgTyped scfg C P G Ok Sc start.st.types start.cfg)
    (hTK : TKeys scfg.pre start.st.types) (hbel : BlockCfgBelow scfg start.st.next start.cfg)
    (hdecl : CFGDeclsAt G R ts start.cfg start.st) :
    cmcBase F B C P G Ok Sc R ts
      (letI := symLang scfg; ((cfgShape scfg G).env start.cfg).store.base) start.st.next
      start.st.next start.cfg start.st := by
  letI := symLang scfg
  have hms : MemoSound start.st.memo start.st.defs := by rw [hmemo]; exact MemoSound.empty _
  refine ⟨hbel, StateBelow.start hpc hdefs hms, Nat.le_refl _, Nat.le_refl _,
    PathIn.start hpc hseg hch hdefs hms hB hBb htypes,
    (by unfold PathKnown; rw [hch, hdefs]; exact hk),
    ⟨hT, PathT.start hdefs hseg hmemo hpc, hTK⟩,
    (fun e c hc _ => by rw [hch] at hc; cases hc), (fun p hp => by rw [hpc] at hp; cases hp),
    hdecl, rfl⟩

/-- **Under any merge policy, a CFG run is covered with the tracking property up to the dropped
    locals.** For a CFG `G` that is `CFGScoped` and that the CFG type checker accepts, a factory
    meeting `ExplorerFactoryOK`, a start as in `cmc_start` with no open joins and the tracking
    property (`RefSim.Tracks` of `cfgRefSim`) with no obligations, against a reference run from
    `r₀` whose reached configurations meet `CFGNextOK`, a complete run is `SymCovered` with
    `cmcBase`, and `RefSim.TrackW` and `RefSim.TrackBl` up to `CFGDropExt`. -/
private theorem cfg_tracks_covered {σ : Type} {Pw : Program} {Cw : LContext CoreLParams}
    {Γ : String → TypeScopes} (hWs : CFGScoped C P G Ok Sc)
    (hwt : CFGWellTypedWith Pw Cw ts G R Γ) (hF : ExplorerFactoryOK M.factory)
    {maxSteps : Nat} {start : Entry (BlockConfig scfg) σ} {cl : ExplorerClient σ}
    {pol : MergePolicy} {proc : String} (hj : start.joins = [])
    (hpc : start.st.pc = []) (hseg : start.st.segment = []) (hch : start.st.choices = [])
    (hdefs : start.st.defs = []) (hmemo : start.st.memo = {}) (hB : KnownFunctional B)
    (hBb : ∀ p, B p → ∃ k < start.st.next, ∃ nm, p.1 = symIdent scfg.pre k nm)
    (htypes : ∀ (y : CoreIdent) (τ : LMonoTy), start.st.types[y]? = some τ → τ.IsGround)
    (hk : BlockCfgIn scfg F (KnownNames B [] []) start.cfg)
    (hT : BlockCfgTyped scfg C P G Ok Sc start.st.types start.cfg)
    (hTK : TKeys scfg.pre start.st.types) (hbel : BlockCfgBelow scfg start.st.next start.cfg)
    (hdecl : CFGDeclsAt G R ts start.cfg start.st)
    (hok : ∀ evs x, ReflTransTrace (StepCFGE Expression (EvalCommandE π)) r₀ evs x →
      CFGNextOK scfg.pre M x)
    (hstart : (cfgRefSim scfg M π G).Tracks r₀ rEnd evsT start.cfg start.st [])
    (hc : (exploreWith (cfgShape scfg G) maxSteps start cl pol proc).result.completeness =
      .complete) :
    SymCovered (cfgShape scfg G) start.st.next
      (cmcBase F B C P G Ok Sc R ts
        (letI := symLang scfg; ((cfgShape scfg G).env start.cfg).store.base) start.st.next)
      ((cfgRefSim scfg M π G).TrackW CFGDropExt B r₀ rEnd evsT)
      ((cfgRefSim scfg M π G).TrackBl CFGDropExt r₀ rEnd evsT)
      (exploreWith (cfgShape scfg G) maxSteps start cl pol proc) :=
  cfg_covers_symTable cmcBase_mono (fun _ _ _ h => ⟨h.1, h.2.1⟩) RefSim.trackW_local
    (fun _ => cmc_mergeSem hwt hBb) (cmc_stepSem hWs hwt hF hok) hj hdefs
    (fun k hk => by obtain ⟨_, h, -⟩ := hk; rw [hch] at h; cases h)
    (cmc_start hpc hseg hch hdefs hmemo hB hBb htypes hk hT hTK hbel hdecl)
    ⟨RefSim.tracksUpTo_of_tracks CFGDropExt.refl hstart, fun o ho => by cases ho⟩
    (exploreWith_ended_finished (cfgShape_endsAllowed scfg G) hj hc)

/-- **Under any merge policy, a failing check of a reference run of a CFG body has a matching
    obligation.** For a CFG `G` that is `CFGScoped` (context `C`, program `P`, labels `Ok`,
    per-block scopes `Sc`) and that the CFG type checker accepts (`CFGWellTypedWith` from the
    body scopes `ts`, with reachable blocks `R`), a factory meeting `ExplorerFactoryOK` and a
    complete run of the explorer on `G`, under any merge policy and with any client, from a start
    with no open joins, path condition, obligations, choices, definitions or memo, with start
    names `B` below its counter that are `KnownFunctional`, ground declared types that name no
    symbol (`TKeys`), its configuration below the counter, `BlockCfgIn` the names `B`, typed by
    its declared types (`BlockCfgTyped`) and `CFGDeclsAt`, and with the tracking property
    (`RefSim.Tracks` of `cfgRefSim`) against a reference run from `r₀` emitting `evs0 ++ [ev]`,
    whose reached configurations meet `CFGNextOK`, where `ev` is a check and the assumptions of
    `evs0` hold: some obligation of the run matches `ev` under some valuation (`ObMatches`). -/
private theorem cfg_failure_matched {σ : Type} {Pw : Program}
    {Cw : LContext CoreLParams} {Γ : String → TypeScopes} (hWs : CFGScoped C P G Ok Sc)
    (hwt : CFGWellTypedWith Pw Cw ts G R Γ) (hF : ExplorerFactoryOK M.factory)
    {maxSteps : Nat} {start : Entry (BlockConfig scfg) σ} {cl : ExplorerClient σ}
    {pol : MergePolicy} {proc : String} (hj : start.joins = [])
    (hpc : start.st.pc = []) (hseg : start.st.segment = []) (hch : start.st.choices = [])
    (hdefs : start.st.defs = []) (hmemo : start.st.memo = {}) (hB : KnownFunctional B)
    (hBb : ∀ p, B p → ∃ k < start.st.next, ∃ nm, p.1 = symIdent scfg.pre k nm)
    (htypes : ∀ (y : CoreIdent) (τ : LMonoTy), start.st.types[y]? = some τ → τ.IsGround)
    (hk : BlockCfgIn scfg F (KnownNames B [] []) start.cfg)
    (hT : BlockCfgTyped scfg C P G Ok Sc start.st.types start.cfg)
    (hTK : TKeys scfg.pre start.st.types) (hbel : BlockCfgBelow scfg start.st.next start.cfg)
    (hdecl : CFGDeclsAt G R ts start.cfg start.st)
    (hok : ∀ evs x, ReflTransTrace (StepCFGE Expression (EvalCommandE π)) r₀ evs x →
      CFGNextOK scfg.pre M x)
    (hstart : (cfgRefSim scfg M π G).Tracks r₀ rEnd evsT start.cfg start.st [])
    (hc : (exploreWith (cfgShape scfg G) maxSteps start cl pol proc).result.completeness =
      .complete)
    {evs0 : Trace Expression} {ev : Event Expression} (htr : evsT = evs0 ++ [ev])
    (hA : Trace.AssumptionsHold Expression (BigStep.evalInterp (P := Expression)) () evs0)
    (hev : ∀ a, ev ≠ .assume a) :
    ∃ o ∈ (exploreWith (cfgShape scfg G) maxSteps start cl pol proc).result.obligations,
      ∃ V, ObMatches M V o ev :=
  RefSim.symCovered_failure_matched (cfgRefSim_sound (c := scfg) (π := π) G hF)
    (cfgRefSim_extFrame scfg M π G) (cfg_tracks_covered hWs hwt hF hj hpc hseg hch hdefs hmemo
      hB hBb htypes hk hT hTK hbel hdecl hok hstart hc) htr hA hev

/-- The store a run of `p` starts from (`procStartStore`) binds only formals and the `old`
    names of in-out parameters. -/
private theorem procStartStore_bound (cfg : ExploreCfg) (p : Procedure) {x : CoreIdent}
    {v : Expression.Expr}
    (h : @IStore.get _ (symLang cfg) _ (procStartStore cfg p).1 x = some v) :
    x ∈ (procFormals p).map (·.1) ∨ ∃ g ∈ p.header.inputs.keys,
      p.header.outputs.keys.contains g = true ∧ x = CoreIdent.mkOld g.name :=
  procStartStore_inv cfg p (fun x _ => x ∈ (procFormals p).map (·.1) ∨
      ∃ g ∈ p.header.inputs.keys, p.header.outputs.keys.contains g = true ∧
        x = CoreIdent.mkOld g.name)
    (fun _ _ hk => .inl (List.mem_map_of_mem (List.mem_of_getElem? hk)))
    (fun g hg hgo _ _ => .inr ⟨g, hg, hgo, rfl⟩) h

/-- The store a run of `p` starts from binds only variables its body scopes declare. -/
private theorem procStartStore_bodyScoped (cfg : ExploreCfg) (p : Procedure) (ts : TypeScopes)
    {x : CoreIdent} {v : Expression.Expr}
    (h : @IStore.get _ (symLang cfg) _ (procStartStore cfg p).1 x = some v) :
    (procBodyScopes ts p).find? x ≠ none := by
  intro hn
  obtain ⟨hin, hout, hold⟩ := procBodyScopes_find?_none hn
  rcases procStartStore_bound cfg p h with hx | ⟨g, hg, hgo, rfl⟩
  · obtain ⟨xt, hxt, rfl⟩ := List.mem_map.1 hx
    unfold procFormals at hxt
    rcases List.mem_append.1 hxt with hxt | hxt
    · exact hin (by rw [ListMap.keys_eq_map_fst]; exact List.mem_map_of_mem hxt)
    · exact hout (by
        rw [ListMap.keys_eq_map_fst]; exact List.mem_map_of_mem (List.mem_filter.1 hxt).1)
  · refine hold g ?_ rfl
    have hg' := hg
    rw [ListMap.keys_eq_map_fst] at hg'
    obtain ⟨⟨g1, t⟩, hgt, hg1⟩ := List.mem_map.1 hg'
    have hg1' : g1 = g := hg1
    subst hg1'
    have hmem : (g1, t) ∈ p.header.getInoutParams.toList := by
      simp only [Procedure.Header.getInoutParams, Core.getInoutParams, ListMap.toList] at hgt ⊢
      exact List.mem_filter.2 ⟨hgt, hgo⟩
    rw [ListMap.keys_eq_map_fst]
    exact List.mem_map_of_mem hmem

end MergeCoverCFG

/-- **Under any merge policy, a failing check of a run of a CFG procedure has a matching
    obligation.** For a factory meeting `ExplorerFactoryOK`, a procedure `q` with a CFG body `g`
    that the type checker accepts (`ProcWellTyped`, in one context `C` for the body and the
    contract, over global scopes `ts` that bind nothing), with `verifyCFG q g` meeting `CFGPre`,
    formals meeting `ProcFormalsOK`, the run's symbols avoiding `q`'s names (`ProcNamesFree`),
    the wrapped CFG's expressions with ground annotations and operators at instances of the
    factory's functions, and a complete run of the explorer over `q` under any merge policy:
    every reference run of `q`'s wrapped CFG (`wrapProcCFG q g`) from its entry configuration
    (`cfgEntryConfig`), at entry values of the formals' types (`EntryValuesOK`), whose last event
    is a check after assumptions that hold has an obligation of the run matching it under some
    valuation (`ObMatches`). -/
public theorem cfg_proc_failure_matched_anyPolicy {σ : Type} (cfg : ExploreCfg)
    (maxSteps runFuel : Nat) (M : ModeledFactory CoreLParams) (q : Procedure)
    (cl : ExplorerClient σ) (start? : Option σ) (extraNames : List String) (tag : String)
    (pol : MergePolicy) {g : Core.DetCFG} {o : Bool} (hb : q.body = .cfg g o)
    {π : String → Option Procedure} {P : Program} {C : LContext CoreLParams} {ts : TypeScopes}
    (hwtq : ProcWellTyped P C ts q) (hts : ∀ x, ts.find? x = none)
    (hCP : PassiveVC.CFGPre (PassiveVC.verifyCFG q g)) (hfo : ProcFormalsOK q)
    (hF : ExplorerFactoryOK M.factory) {free : Bool} (hfree : ProcNamesFree free q)
    {ent : CoreIdent → SemValue} (hent : EntryValuesOK M q ent)
    (hag : (ContextualRewrite.cfgExprs (wrapProcCFG q g)).all DefInline.annGround = true)
    (hops : (ContextualRewrite.cfgExprs (wrapProcCFG q g)).all (opsInstantiated M.factory) =
      true)
    {evsT : Trace Expression} {cEnd : CFGConfig String Command Expression}
    (hrun : StepCFGStarE Expression (EvalCommandE π) (cfgEntryConfig M q g ent) evsT cEnd)
    (hc : (exploreProcWith cfg maxSteps runFuel M.factory q cl start? extraNames tag
      (pol := pol) (procNamesFree := free)).result.completeness = .complete)
    {evs0 : Trace Expression} {ev : Event Expression} (htr : evsT = evs0 ++ [ev])
    (hA : Trace.AssumptionsHold Expression (BigStep.evalInterp (P := Expression)) () evs0)
    (hev : ∀ a, ev ≠ .assume a) :
    ∃ o ∈ (exploreProcWith cfg maxSteps runFuel M.factory q cl start? extraNames tag
      (pol := pol) (procNamesFree := free)).result.obligations, ∃ V, ObMatches M V o ev := by
  obtain ⟨R, Γs, hW, hWG⟩ := wrapProcCFG_wellTyped_of_proc hwtq hts hb
  have hscope : CFGScopes q g := ⟨P, C, ts, R, Γs, hts, hW⟩
  have hspec : ProcSpecTyped q :=
    ⟨C, ts, hts, hwtq.preconditionsTyped, hwtq.postconditionsTyped⟩
  have hsnap := hscope.snapshotsTyped
  obtain ⟨hsig, htext, C', P', Ok, Sc, hWs, hokE, hsc⟩ :=
    cfgProc_startTyped cfg M.factory extraNames tag hb hfo hCP hscope hspec hag hF hops hfree
  obtain ⟨start, hj, hcfg, hstt, -, hnodes⟩ :=
    exploreProcWith_cfg cfg maxSteps runFuel M.factory q cl start? extraNames tag hb free pol
  rw [completeness_of_nodes hnodes] at hc
  have hobl : (exploreProcWith cfg maxSteps runFuel M.factory q cl start? extraNames tag
      (pol := pol) (procNamesFree := free)).result.obligations =
      (exploreWith (cfgShape _ (wrapProcCFG q g)) maxSteps start cl pol
        q.header.name.name).result.obligations := by
    unfold Result.obligations; rw [hnodes]; rfl
  rw [hobl]
  have hstart := cfg_start_tracks (cfg := cfg) (extraNames := extraNames) (tag := tag) (g := g)
    hfree hfo hent hrun
  rw [← hcfg, ← hstt] at hstart
  obtain ⟨B, hB, hBb, hE⟩ := procStart_known cfg q extraNames tag hfree hsig hF
  have hbel := procStart_cfg_below cfg M.factory q extraNames tag hb hF.wf free hfree
  have hty0 : RunTyCFG C P q g R Γs (procBodyScopes ts q) (cfgEntryConfig M q g ent) :=
    runTyCFG_entry hts hfo hent
  have hok : ∀ evs x, ReflTransTrace (StepCFGE Expression (EvalCommandE π))
      (cfgEntryConfig M q g ent) evs x → CFGNextOK (procCfg cfg q extraNames tag free).pre M x :=
    fun _ x h => nextOK_of_runTyCFG hts hW hspec hCP hsnap hbel.1 hag hops x
      (RunTyCFG.star hW h hty0) (StepCFGStarE.preserves_factory h).symm
  refine cfg_failure_matched hWs hWG hF hj (by rw [hstt]; rfl) (by rw [hstt]; rfl)
    (by rw [hstt]; rfl) (by rw [hstt]; rfl) (by rw [hstt]; rfl) hB (by rw [hstt]; exact hBb)
    (by rw [hstt]; exact procTypes_ground q hsig) (by rw [hcfg]; exact ⟨htext, hE⟩)
    (by rw [hcfg, hstt]; exact ⟨rfl, hokE, hsc, procStartStore_typed hfo _⟩)
    (by rw [hstt]; exact tKeys_procTypes _ q _ _ hfree) (by rw [hcfg, hstt]; exact hbel) ?_ hok
    hstart hc htr hA hev
  rw [hcfg]
  exact ⟨rfl, hWG.entryReachable, fun x v hx hn =>
    absurd hn (procStartStore_bodyScoped _ q ts hx)⟩

end Core.SymExec
