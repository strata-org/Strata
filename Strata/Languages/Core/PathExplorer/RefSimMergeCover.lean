/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PathExplorer.RefSimMerge
public import Strata.Languages.Core.PathExplorerSiblings
public import Strata.Languages.Core.PathExplorerComplete
import all Strata.Languages.Core.PathExplorer.RefSim
import all Strata.Languages.Core.PathExplorer.RefSimCmd
import all Strata.Languages.Core.PathExplorer.RefSimStructured
import all Strata.Languages.Core.PathExplorer.RefSimMerge
import all Strata.Languages.Core.PathExplorer.TreeRun.Names
import all Strata.Languages.Core.PathExplorer.TreeRun.Structured
import all Strata.Languages.Core.PathExplorer.TreeRun.MergeNames
import all Strata.Languages.Core.PathExplorer.TreeRun.OblKnown
import all Strata.Languages.Core.PathExplorer.TreeRun.StepGround
import all Strata.Languages.Core.PathExplorer.TreeRun.Scope
import all Strata.Languages.Core.PathExplorer.Typing.Core
import all Strata.Languages.Core.PathExplorer.Typing.Structured
import all Strata.Languages.Core.PathExplorer.Typing.Loop
import all Strata.Languages.Core.PathExplorer.Typing.Merge
import all Strata.Languages.Core.PathExplorer
import all Strata.Languages.Core.PathExplorerProps
import all Strata.Languages.Core.PathExplorerFresh
import all Strata.Languages.Core.PathExplorerMerging
import all Strata.Languages.Core.PathExplorerJoins
import all Strata.Languages.Core.PathExplorerSiblings
import all Strata.Languages.Core.PathExplorerSymTable
import all Strata.Languages.Core.PathExplorerComplete
import all Strata.Languages.Core.SymExec

/-! # Structured runs track every reference run under any merge policy

The path explorer (`--vcgen symexec`) on a structured body, under any merge policy, covers every
reference run (`StepStmtE` with `EvalCommandE π`) that its start tracks: a failing check of the
run has a matching obligation among the explorer's obligations
(`structured_failure_matched`; for a procedure's run from its entry configuration,
`structured_proc_failure_matched_anyPolicy`).

The proof instantiates the coverage with one table of the run's symbols
(`structured_covers_symTable`) with
* the per-path facts `mcBase`: the configuration and path state below the counter, the path's
  scoping (`PathIn`, `CfgIn`), typing (`LiveT`), drawn symbols from the start's counter on
  (`ChoicesFrom`), grounded path condition (`PcGround`) and base store (`StmtBase`); steps keep
  them (`mc_stepSem`) and so do merges (`mc_mergeSem`);
* the followed path's property `RefSim.TrackW` at equality: the tracking property of the
  structured step simulation (`RefSim.TracksUpTo (· = ·)` of `structuredRefSim`, which is
  `RefSim.Tracks`) and obligations that know only names the path knows (`OblKnown`); steps keep
  it (`RefSim.trackW_step`, `structured_step_oblKnown`), or the tracking property's escape
  (`RefSim.TrackBl`) holds, and merges keep it from either branch
  (`structured_merge_tracks`, `mergeBranches_oblKnown`).

The first section holds what the structured and the CFG coverage share, for any step simulation
`S` and relation `Ext` with the frame property (`RefSim.ExtFrame`): the followed path's property
`RefSim.TrackW` (`RefSim.TracksUpTo` and `OblKnown`, ignoring the counter and the table) and
its escape `RefSim.TrackBl`; `RefSim.trackW_step`, a step from the step input at the explorer's
counter keeps the tracking property up to `Ext` or its escape holds; and
`RefSim.symCovered_failure_matched`, a run `SymCovered` with these has an obligation matching a
failing check.

`structured_proc_failure_matched_anyPolicy` concludes with an obligation of the run; that the
obligation procedure body written from the run's tree reaches the matching check is
`claim_of_matched`. The link for the merge policy `never`, `structured_proc_failure_matched`,
states a different fact: it allows statements that redeclare a name in scope, which
`StmtsTyped` rules out (through `NoShadow`); it takes `Statements.WellTyped`, `hsnap` and
`stmtTextOK` where `structured_proc_failure_matched_anyPolicy` takes `hsig`, `StmtsTyped`,
`TypingCompat`, `BlockOKA` and `hok`; and it names the obligation's path (`chainObls`).
-/

namespace Core.SymExec

open Imperative Lambda

/-! ## The followed path's property, for any step simulation -/

public section

universe u

namespace RefSim

variable {scfg : ExploreCfg} {C : Type} {sh : ProcBodyShape scfg C}
  {M : ModeledFactory CoreLParams} {R : Type u} {refStep : R → Trace Expression → R → Prop}

/-- The followed path's property: it tracks the reference run up to `Ext` (`TracksUpTo`) with
    the obligations `os`, which know only names it knows (`OblKnown`, for start names `B`). It
    ignores the counter and the table. -/
@[expose] def TrackW (S : RefSim scfg sh M R refStep) (Ext : R → R → Prop) (B : NameSet)
    (r₀ rEnd : R) (evsT : Trace Expression) (_ : Nat) (_ : SymTable) (c : C) (st : PathState)
    (os : List Obl) : Prop :=
  S.TracksUpTo Ext r₀ rEnd evsT c st os ∧ OblKnown scfg.pre B st os

/-- Where the followed path may stop being followed: the escape of the tracking property up to
    `Ext` (`TracksEscapeUpTo`). It ignores the counter and the table. -/
@[expose] def TrackBl (S : RefSim scfg sh M R refStep) (Ext : R → R → Prop) (r₀ rEnd : R)
    (evsT : Trace Expression) (_ : Nat) (_ : SymTable) (c : C) (st : PathState)
    (os : List Obl) : Prop :=
  S.TracksEscapeUpTo Ext r₀ rEnd evsT c st os

/-- `TrackW` carries over to a larger counter and an agreeing table (`WLocalS`). -/
theorem trackW_local {S : RefSim scfg sh M R refStep} {Ext : R → R → Prop} {B : NameSet}
    {r₀ rEnd : R} {evsT : Trace Expression} {Base : Nat → C → PathState → Prop} :
    WLocalS Base (S.TrackW Ext B r₀ rEnd evsT) :=
  fun _ _ _ _ _ _ _ _ _ _ h => h

/-- The tracking property up to `Ext` carries over to the path state with a larger counter and
    no obligations recorded since the last flush, for an `Inv` that holds at every larger
    counter. -/
private theorem tracksUpTo_reseed {S : RefSim scfg sh M R refStep} {Ext : R → R → Prop}
    (hInv : ∀ V n n' c, n ≤ n' → S.Inv V n c → S.Inv V n' c) {r₀ rEnd : R}
    {evsT : Trace Expression} {c : C} {st : PathState} {os : List Obl} {n : Nat}
    (hn : st.next ≤ n) (h : S.TracksUpTo Ext r₀ rEnd evsT c st os) :
    S.TracksUpTo Ext r₀ rEnd evsT c { st with next := n, segment := [] } os := by
  obtain ⟨V, evsDone, evsRest, r, hinv, hV, hpc, hdefs, hwf, htok, hext, hreach, hrest, happ,
    hm, hob⟩ := h
  exact ⟨V, evsDone, evsRest, r, hInv V _ _ c hn hinv, hV.mono hn, hpc, hdefs, hwf, htok, hext,
    hreach, hrest, happ, hm, fun o ho => (hob o ho).mono hn⟩

/-- **A step keeps the tracking property up to `Ext`, or its escape holds.** For a sound step
    simulation, a relation `Ext` with the frame property (`ExtFrame`), an `Inv` that holds at
    every larger counter and a reference run from `r₀` whose reached configurations meet
    `NextOK`: at a configuration that has not ended, below the explorer's counter `n` with its
    path state, with the tracking property up to `Ext`, its escape (`TracksEscapeUpTo`) holds,
    or the explorer's step from the step input at `n` has an outcome that continues with the
    tracking property up to `Ext` (its path state without the step's obligations, which are
    appended oldest first) or stops. -/
theorem trackW_step {S : RefSim scfg sh M R refStep} {Ext : R → R → Prop} (hS : S.Sound)
    (hE : S.ExtFrame Ext) (hInv : ∀ V n n' c, n ≤ n' → S.Inv V n c → S.Inv V n' c)
    {r₀ rEnd : R} {evsT : Trace Expression}
    (hok : ∀ evs x, ReflTransTrace refStep r₀ evs x → S.NextOK x) {n : Nat} {c : C}
    {st : PathState} {os : List Obl} (hle : st.next ≤ n) (hbel : S.Below n c)
    (hsb : StateBelow scfg.pre n st) (hend : sh.ended c = none)
    (htr : S.TracksUpTo Ext r₀ rEnd evsT c st os) (fuel : Nat) :
    S.TracksEscapeUpTo Ext r₀ rEnd evsT c st os ∨
      ∃ x ∈ sh.step fuel c scfg (stepInput sh c st n),
        (∃ c', x.1 = .ok c' ∧ S.TracksUpTo Ext r₀ rEnd evsT c' { x.2 with segment := [] }
          (os ++ x.2.segment.reverse)) ∨ ∃ r, x.1 = .stop r := by
  have hsi : stepInput sh c { st with next := n, segment := [] } n = stepInput sh c st n := rfl
  rcases stepClosedObls_tracksUpTo hS hE r₀ rEnd evsT hok c { st with next := n, segment := [] }
      os ⟨tracksUpTo_reseed hInv hle htr, hbel, ⟨hsb.1, (fun _ h => by cases h), hsb.2.1,
        hsb.2.2⟩⟩ hend fuel n (Nat.le_refl _) with ⟨he, -⟩ | ⟨x, hx, h⟩
  · exact Or.inl he
  · rw [hsi] at hx
    refine Or.inr ⟨x, hx, ?_⟩
    rcases h with ⟨c', hc', htr', -⟩ | hs
    · exact Or.inl ⟨c', hc', htr'⟩
    · exact Or.inr hs

/-- **A failing check of a run covered with the tracking property up to `Ext` has a matching
    obligation.** For a sound step simulation and a relation `Ext` with the frame property, a
    run `SymCovered` with `TrackW` and `TrackBl` against a reference run emitting
    `evs0 ++ [ev]`, where `ev` is a check and the assumptions of `evs0` hold: some obligation of
    the run matches `ev` under some valuation (`ObMatches`). -/
theorem symCovered_failure_matched {S : RefSim scfg sh M R refStep} {Ext : R → R → Prop}
    (hS : S.Sound) (hE : S.ExtFrame Ext) {σ : Type} {n0 : Nat}
    {Base : Nat → C → PathState → Prop} {B : NameSet} {r₀ rEnd : R} {evsT : Trace Expression}
    {r : Explored σ}
    (h : SymCovered sh n0 Base (S.TrackW Ext B r₀ rEnd evsT) (S.TrackBl Ext r₀ rEnd evsT) r)
    {evs0 : Trace Expression} {ev : Event Expression} (htr : evsT = evs0 ++ [ev])
    (hA : Trace.AssumptionsHold Expression (BigStep.evalInterp (P := Expression)) () evs0)
    (hev : ∀ a, ev ≠ .assume a) :
    ∃ o ∈ r.result.obligations, ∃ V, ObMatches M V o ev := by
  obtain ⟨os, h⟩ := h
  rcases h with ⟨en, -, c, stk, ⟨n, T, -, -, htr', -⟩, -, hf, hway⟩ |
    ⟨en, -, l, stk, -, ⟨c, ⟨n, T, -, -, htr', -⟩, hwhy⟩, -⟩ |
    ⟨n, T, c, st, -, -, -, hb, i, os', stk, hpre, hway⟩
  · obtain ⟨o, ho, V, hmo⟩ := tracksUpTo_finished_matched hS hE htr' hf htr hev
    exact ⟨o, hway.mem_obligations o ho, V, hmo⟩
  · exact (tracksUpTo_not_infeasible hS htr' hwhy).elim
  · obtain ⟨o, ho, V, hmo⟩ := tracksEscapeUpTo_matched hS hE hb htr hA hev
    exact ⟨o, hway.mem_obligations o (hpre.subset ho), V, hmo⟩

end RefSim

end -- public section

section MergeCover

variable {scfg : ExploreCfg}

/-- The per-path facts at the counter `n`, for a factory `F`, start names `B`, entry typing
    `Γ0`, base store `b0` and the start's counter `n0`: the configuration and path state are below
    `n`, the path's counter is at most `n` and `n` at least `n0`, the path is `PathIn` with its
    configuration `CfgIn` the names it knows, it is `LiveT`, its drawn symbols are from `n0` on, its
    path condition is `PcGround`, and its configuration reads `b0`. -/
private def mcBase (F : Lambda.Factory CoreLParams) (B : NameSet) (Γ0 : VarTyping Expression)
    (b0 : RStore Expression) (n0 n : Nat) (c : StmtConfig scfg) (st : PathState) : Prop :=
  CfgBelow scfg n c ∧ StateBelow scfg.pre n st ∧ st.next ≤ n ∧ n0 ≤ n ∧ PathIn scfg.pre B st ∧
    CfgIn scfg F (PathKnown B st) c ∧ LiveT scfg.pre (fun T k => CfgTyped scfg T Γ0 k) (c, st) ∧
    ChoicesFrom scfg.pre n0 st.choices ∧ PcGround F st.pc ∧ StmtBase b0 c

variable {F : Lambda.Factory CoreLParams} {B : NameSet} {Γ0 : VarTyping Expression}
  {b0 : RStore Expression} {n0 : Nat} {M : ModeledFactory CoreLParams}
  {π : String → Option Procedure} {r₀ rEnd : Config Expression Command} {evsT : Trace Expression}

/-- `mcBase` holds at every larger counter. -/
private theorem mcBase_mono :
    ∀ n n' (c : StmtConfig scfg) st, n ≤ n' → mcBase F B Γ0 b0 n0 n c st →
      mcBase F B Γ0 b0 n0 n' c st :=
  fun _ _ _ _ h ⟨h1, h2, h3, h4, rest⟩ =>
    ⟨CfgBelow.mono h h1, h2.mono h, Nat.le_trans h3 h, Nat.le_trans h4 h, rest⟩

/-- **Structured steps keep `mcBase` and `RefSim.TrackW`, or `RefSim.TrackBl` holds**
    (`StepSemBodyS`), for a factory meeting `ExplorerFactoryOK` and a reference run from `r₀`
    whose reached configurations meet `NextOK`. -/
private theorem mc_stepSem (hF : ExplorerFactoryOK M.factory)
    (hok : ∀ evs x, ReflTransTrace (StepStmtE Expression (EvalCommandE π)) r₀ evs x →
      NextOK scfg.pre M x) :
    StepSemBodyS (structuredShape scfg) n0 (mcBase F B Γ0 b0 n0)
      ((structuredRefSim scfg M π).TrackW (· = ·) B r₀ rEnd evsT)
      ((structuredRefSim scfg M π).TrackBl (· = ·) r₀ rEnd evsT) := by
  intro n c st hb hend fuel S _
  obtain ⟨hcb, hsb, hle, h0, hpi, hci, hlt, hcf, hpg, hbase⟩ := hb
  have hfr := structured_step_seed_fresh fuel n c st hcb hsb.1 hsb.2.1 hsb.2.2
  refine ⟨fun x hx c' hc' => ?_, fun os hw => ?_⟩
  · obtain ⟨hn, hpb, hcb', -⟩ := hfr x hx
    obtain ⟨hpi', hci'⟩ := structured_stepKnown F B fuel c st n hle hci hpi x hx
    obtain ⟨-, hlt'⟩ := structured_stepTyped (Γ0 := Γ0) F _ fuel c st n hlt hci x hx
    obtain ⟨hcf', hpg'⟩ :=
      structured_step_choicesFrom_pcGround fuel c st n hpi hci h0 hcf hpg x hx
    exact ⟨hcb' c' hc', hpb.stateBelow, Nat.le_refl _, Nat.le_trans h0 hn,
      ⟨hpi'.pc, (fun _ h => by cases h), hpi'.defs, hpi'.memo, hpi'.kfun, hpi'.below,
        hpi'.types, hpi'.defFv⟩, hci' c' hc', hlt' c' hc', hcf', hpg',
      structuredShape_step_base fuel c _ hbase x hx c' hc'⟩
  · obtain ⟨htr, hko⟩ := hw
    rcases RefSim.trackW_step (structuredRefSim_sound (c := scfg) (π := π) hF)
        (RefSim.extFrame_eq _) (fun _ _ _ _ h ⟨hc, ht⟩ => ⟨cfgOK_mono h hc, ht⟩) hok hle hcb hsb
        hend htr fuel with he | ⟨x, hx, h⟩
    · exact Or.inl he
    · refine Or.inr ⟨x, hx, ?_⟩
      rcases h with ⟨c', hc', htr'⟩ | hs
      · exact Or.inl ⟨c', hc', fun _ _ _ =>
          ⟨htr', structured_step_oblKnown hle hci hpi hko x hx⟩⟩
      · exact Or.inr hs

/-- **Structured merges keep `mcBase` and `RefSim.TrackW`** (`MergeSemS`), for start names
    below the start's counter. -/
private theorem mc_mergeSem {σ : Type}
    (hBb : ∀ p, B p → ∃ k < n0, ∃ nm, p.1 = symIdent scfg.pre k nm) :
    MergeSemS (structuredShape scfg) σ n0 (mcBase F B Γ0 b0 n0)
      ((structuredRefSim scfg M π).TrackW (· = ·) B r₀ rEnd evsT) := by
  intro j n a b m d u n' _ hag _ h _ ha hb S hS
  obtain ⟨hca, hsa, hna, h0a, hpa, hcia, hla, hfa, hga, hba⟩ := ha
  obtain ⟨hcb, hsb, hnb, -, hpb, hcib, hlb, hfb, hgb, hbb⟩ := hb
  obtain ⟨hnn, hcm, hsm⟩ := mergeBranches_fresh (P := fun k n => CfgBelow scfg n k)
    (fun _ _ _ h hk => CfgBelow.mono h hk) (structuredShape_joinFresh scfg) h ⟨hca, hsa⟩
    ⟨hcb, hsb⟩
  obtain ⟨hpm, hcim, hfm, hgm⟩ :=
    structured_mergeBranches_pathIn h hS hpa hpb hcia hcib hna hnb hfa hfb hga hgb
  refine ⟨⟨hcm, hsm, Nat.le_of_eq (mergeBranches_next h).2, Nat.le_trans h0a hnn, hpm, hcim,
    structured_mergeBranches_liveT h hla hlb, hfm, hgm,
    structuredShape_mergeBranches_base h hba⟩, fun os hw _ _ _ => ?_⟩
  rcases hw with ⟨htr, hko⟩ | ⟨htr, hko⟩ <;>
    exact ⟨structured_merge_tracks (by first | exact .inl rfl | exact .inr rfl)
      h hS hBb hpa hpb hcia hcib hna hnb hfa hfb hga hgb hla hlb hag hba hbb htr hko,
      mergeBranches_oblKnown h (by first | exact .inl hko | exact .inr hko)⟩

/-- At a start with no path condition, obligations, choices, definitions or memo, whose
    configuration lists statements, the per-path facts `mcBase` hold at the start's counter, for
    start names `B` below it that are `KnownFunctional`, declared types that are ground and name
    no symbol (`TKeys`), and the configuration below the counter, `CfgIn` the names `B` and typed
    by its declared types (`CfgTyped`). -/
private theorem mc_start {σ : Type} {start : Entry (StmtConfig scfg) σ} {ss : List Statement}
    {env : @IEnv Expression (symLang scfg)}
    (hcfg : start.cfg = (letI := symLang scfg; .stmts ss env)) (hpc : start.st.pc = [])
    (hseg : start.st.segment = []) (hch : start.st.choices = []) (hdefs : start.st.defs = [])
    (hmemo : start.st.memo = {}) (hB : KnownFunctional B)
    (hBb : ∀ p, B p → ∃ k < start.st.next, ∃ nm, p.1 = symIdent scfg.pre k nm)
    (htypes : ∀ (y : CoreIdent) (τ : LMonoTy), start.st.types[y]? = some τ → τ.IsGround)
    (hk : CfgIn scfg F (KnownNames B [] []) start.cfg)
    (hT : CfgTyped scfg start.st.types Γ0 start.cfg) (hTK : TKeys scfg.pre start.st.types)
    (hbel : CfgBelow scfg start.st.next start.cfg) :
    mcBase F B Γ0 (letI := symLang scfg; env.store.base) start.st.next start.st.next start.cfg
      start.st := by
  letI := symLang scfg
  have hms : MemoSound start.st.memo start.st.defs := by rw [hmemo]; exact MemoSound.empty _
  refine ⟨hbel, StateBelow.start hpc hdefs hms, Nat.le_refl _, Nat.le_refl _,
    PathIn.start hpc hseg hch hdefs hms hB hBb htypes,
    (by unfold PathKnown; rw [hch, hdefs]; exact hk),
    ⟨hT, PathT.start hdefs hseg hmemo hpc, hTK⟩,
    (fun e c hc _ => by rw [hch] at hc; cases hc), (fun p hp => by rw [hpc] at hp; cases hp),
    by rw [hcfg]; exact ⟨trivial, rfl⟩⟩

/-- **Under any merge policy, a structured run is covered with the tracking property.** For a
    factory meeting `ExplorerFactoryOK`, a start as in `mc_start` with no open joins and the
    tracking property (`RefSim.Tracks` of `structuredRefSim`) with no obligations, against a
    reference run from `r₀` whose reached configurations meet `NextOK`, a complete run is
    `SymCovered` with `mcBase`, and `RefSim.TrackW` and `RefSim.TrackBl` at equality. -/
private theorem structured_tracks_covered {σ : Type} (hF : ExplorerFactoryOK M.factory)
    {maxSteps : Nat} {start : Entry (StmtConfig scfg) σ} {cl : ExplorerClient σ}
    {pol : MergePolicy} {proc : String} {ss : List Statement}
    {env : @IEnv Expression (symLang scfg)}
    (hcfg : start.cfg = (letI := symLang scfg; .stmts ss env)) (hj : start.joins = [])
    (hpc : start.st.pc = []) (hseg : start.st.segment = []) (hch : start.st.choices = [])
    (hdefs : start.st.defs = []) (hmemo : start.st.memo = {}) (hB : KnownFunctional B)
    (hBb : ∀ p, B p → ∃ k < start.st.next, ∃ nm, p.1 = symIdent scfg.pre k nm)
    (htypes : ∀ (y : CoreIdent) (τ : LMonoTy), start.st.types[y]? = some τ → τ.IsGround)
    (hk : CfgIn scfg F (KnownNames B [] []) start.cfg)
    (hT : CfgTyped scfg start.st.types Γ0 start.cfg) (hTK : TKeys scfg.pre start.st.types)
    (hbel : CfgBelow scfg start.st.next start.cfg)
    (hok : ∀ evs x, ReflTransTrace (StepStmtE Expression (EvalCommandE π)) r₀ evs x →
      NextOK scfg.pre M x)
    (hstart : (structuredRefSim scfg M π).Tracks r₀ rEnd evsT start.cfg start.st [])
    (hc : (exploreWith (structuredShape scfg) maxSteps start cl pol proc).result.completeness =
      .complete) :
    SymCovered (structuredShape scfg) start.st.next
      (mcBase F B Γ0 (letI := symLang scfg; env.store.base) start.st.next)
      ((structuredRefSim scfg M π).TrackW (· = ·) B r₀ rEnd evsT)
      ((structuredRefSim scfg M π).TrackBl (· = ·) r₀ rEnd evsT)
      (exploreWith (structuredShape scfg) maxSteps start cl pol proc) :=
  structured_covers_symTable hcfg mcBase_mono (fun _ _ _ h => ⟨h.1, h.2.1⟩) RefSim.trackW_local
    (fun _ => mc_mergeSem hBb)
    (mc_stepSem hF hok) hj hdefs (fun k hk => by obtain ⟨_, h, -⟩ := hk; rw [hch] at h; cases h)
    (mc_start hcfg hpc hseg hch hdefs hmemo hB hBb htypes hk hT hTK hbel)
    ⟨hstart, fun o ho => by cases ho⟩
    (exploreWith_ended_finished (structuredShape_endsAllowed scfg) hj hc)

/-- **Under any merge policy, a failing check of a reference run of a structured body has a
    matching obligation.** For a factory meeting `ExplorerFactoryOK` and a complete run of the
    explorer, under any merge policy and with any client, from a start with no open joins whose
    configuration lists statements, with no path condition, obligations, choices, definitions or
    memo, with start names `B` below its counter that are `KnownFunctional`, ground declared types
    that name no symbol (`TKeys`), its configuration below the counter, `CfgIn` the names `B` and
    typed by its declared types for an entry typing `Γ0` (`CfgTyped`), and with the tracking
    property (`RefSim.Tracks` of `structuredRefSim`) against a reference run from `r₀` emitting
    `evs0 ++ [ev]`, whose reached configurations meet `NextOK`, where `ev` is a check and the
    assumptions of `evs0` hold: some obligation of the run matches `ev` under some valuation
    (`ObMatches`). -/
private theorem structured_failure_matched {σ : Type} (hF : ExplorerFactoryOK M.factory)
    {maxSteps : Nat} {start : Entry (StmtConfig scfg) σ} {cl : ExplorerClient σ}
    {pol : MergePolicy} {proc : String} {ss : List Statement}
    {env : @IEnv Expression (symLang scfg)}
    (hcfg : start.cfg = (letI := symLang scfg; .stmts ss env)) (hj : start.joins = [])
    (hpc : start.st.pc = []) (hseg : start.st.segment = []) (hch : start.st.choices = [])
    (hdefs : start.st.defs = []) (hmemo : start.st.memo = {}) (hB : KnownFunctional B)
    (hBb : ∀ p, B p → ∃ k < start.st.next, ∃ nm, p.1 = symIdent scfg.pre k nm)
    (htypes : ∀ (y : CoreIdent) (τ : LMonoTy), start.st.types[y]? = some τ → τ.IsGround)
    (hk : CfgIn scfg F (KnownNames B [] []) start.cfg)
    (hT : CfgTyped scfg start.st.types Γ0 start.cfg) (hTK : TKeys scfg.pre start.st.types)
    (hbel : CfgBelow scfg start.st.next start.cfg)
    (hok : ∀ evs x, ReflTransTrace (StepStmtE Expression (EvalCommandE π)) r₀ evs x →
      NextOK scfg.pre M x)
    (hstart : (structuredRefSim scfg M π).Tracks r₀ rEnd evsT start.cfg start.st [])
    (hc : (exploreWith (structuredShape scfg) maxSteps start cl pol proc).result.completeness =
      .complete)
    {evs0 : Trace Expression} {ev : Event Expression} (htr : evsT = evs0 ++ [ev])
    (hA : Trace.AssumptionsHold Expression (BigStep.evalInterp (P := Expression)) () evs0)
    (hev : ∀ a, ev ≠ .assume a) :
    ∃ o ∈ (exploreWith (structuredShape scfg) maxSteps start cl pol proc).result.obligations,
      ∃ V, ObMatches M V o ev :=
  RefSim.symCovered_failure_matched (structuredRefSim_sound (c := scfg) (π := π) hF)
    (RefSim.extFrame_eq _) (structured_tracks_covered hF hcfg hj hpc hseg hch hdefs hmemo hB hBb
      htypes hk hT hTK hbel hok hstart hc) htr hA hev

/-- **Under any merge policy, a failing check of a run of a structured procedure has a matching
    obligation.** For a factory meeting `ExplorerFactoryOK`, a procedure `p` with a structured
    body none of whose names the run's symbols could take (`ProcNamesFree`), formals meeting
    `ProcFormalsOK` of ground types, statements that are `BlockOKA` for the run's prefix and
    typed under a typing `Γ0` of the procedure's entry (`StmtsTyped`) that its declared types
    (`procTypes`) are compatible with, and a complete run of the explorer over `p` under any
    merge policy: every reference run from the procedure's entry configuration
    (`structuredEntryConfig`, for entry values meeting `EntryValuesOK`) whose reached
    configurations meet `NextOK` and whose last event is a check after assumptions that hold
    has an obligation of the run matching it under some valuation (`ObMatches`). -/
public theorem structured_proc_failure_matched_anyPolicy {σ : Type} (cfg : ExploreCfg)
    (maxSteps runFuel : Nat) (M : ModeledFactory CoreLParams) (p : Procedure)
    (cl : ExplorerClient σ) (start? : Option σ) (extraNames : List String) (tag : String)
    (pol : MergePolicy) {body : List Statement} {isOpaque : Bool}
    (hb : p.body = .structured body isOpaque) {π : String → Option Procedure}
    (hF : ExplorerFactoryOK M.factory) {free : Bool} (hfree : ProcNamesFree free p)
    (hwf : ProcFormalsOK p) (hsig : ∀ xt ∈ procFormals p, xt.2.IsGround)
    (htext : BlockOKA (procCfg cfg p extraNames tag free).pre M.factory (p.contractWrapped body))
    {Γ0 : VarTyping Expression} {D : List Expression.Ident}
    (hl : StmtsTyped Γ0 D (p.contractWrapped body)) (hcompat : TypingCompat (procTypes p) Γ0)
    {ent : CoreIdent → SemValue} (hent : EntryValuesOK M p ent)
    {evsT : Trace Expression} {cEnd : Config Expression Command}
    (hrun : StepStmtStarE Expression (EvalCommandE π)
      (structuredEntryConfig M p body ent) evsT cEnd)
    (hok : ∀ evs x, StepStmtStarE Expression (EvalCommandE π)
      (structuredEntryConfig M p body ent) evs x →
        NextOK (procCfg cfg p extraNames tag free).pre M x)
    (hc : (exploreProcWith cfg maxSteps runFuel M.factory p cl start? extraNames tag
      (pol := pol) (procNamesFree := free)).result.completeness = .complete)
    {evs0 : Trace Expression} {ev : Event Expression} (htr : evsT = evs0 ++ [ev])
    (hA : Trace.AssumptionsHold Expression (BigStep.evalInterp (P := Expression)) () evs0)
    (hev : ∀ a, ev ≠ .assume a) :
    ∃ o ∈ (exploreProcWith cfg maxSteps runFuel M.factory p cl start? extraNames tag
      (pol := pol) (procNamesFree := free)).result.obligations, ∃ V, ObMatches M V o ev := by
  obtain ⟨start, hj, hcfg, hstt, -, hnodes⟩ :=
    exploreProcWith_structured cfg maxSteps runFuel M.factory p cl start? extraNames tag hb free
      pol
  rw [completeness_of_nodes hnodes] at hc
  have hobl : (exploreProcWith cfg maxSteps runFuel M.factory p cl start? extraNames tag
      (pol := pol) (procNamesFree := free)).result.obligations =
      (exploreWith (structuredShape _) maxSteps start cl pol p.header.name.name).result.obligations
      := by
    unfold Result.obligations; rw [hnodes]
  rw [hobl]
  unfold structuredEntryConfig at hrun hok
  rw [contractWrapped_eq] at hrun hok htext hl
  have hstart := structured_start_tracks (cfg := cfg) (extraNames := extraNames) (tag := tag)
    (body := body) hfree hwf hent hrun
  rw [← hcfg, ← hstt] at hstart
  obtain ⟨B, hB, hBb, hE⟩ := procStart_known cfg p extraNames tag hfree hsig hF
  have hbel := procStart_structured_below cfg M.factory p extraNames tag hb hF.wf free hfree
  have hcfg' := hcfg
  unfold structuredProcStart at hcfg'
  exact structured_failure_matched hF hcfg' hj (by rw [hstt]; rfl) (by rw [hstt]; rfl)
    (by rw [hstt]; rfl) (by rw [hstt]; rfl) (by rw [hstt]; rfl) hB (by rw [hstt]; exact hBb)
    (by rw [hstt]; exact procTypes_ground p hsig) (by rw [hcfg]; exact ⟨htext, hE⟩)
    (by rw [hcfg, hstt]; exact ⟨Γ0, D, fun _ _ h => h, hcompat, hl, procStartStore_typed hwf _⟩)
    (by rw [hstt]; exact tKeys_procTypes _ p _ _ hfree) (by rw [hcfg, hstt]; exact hbel) hok hstart
    hc htr hA hev

end MergeCover

end Core.SymExec
