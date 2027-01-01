/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PathExplorer.RefSimCmd
public import Strata.Languages.Core.PathExplorerObligations
public import Strata.Languages.Core.PathExplorerComplete
import all Strata.Languages.Core.PathExplorer.RefSimCmd
import Strata.DL.Imperative.BigStep.StoreAgree

/-! # The path explorer's step simulation of a reference semantics

**The generic theorem**, `RefSim.failure_matched`. Take any body shape `sh` of the path explorer
(`--vcgen symexec`), any reference semantics (configurations `R`, steps `refStep` that emit
events), and a step simulation `S : RefSim scfg sh M R refStep` between them that is sound
(`RefSim.Sound`). Run the explorer to completion with any client, from a start at the root with
no open joins, never merging (policy `.never`). Let the start track (`RefSim.Tracks`) a
reference run from `r₀` whose reached configurations meet `NextOK`, and let the run end with a
check `ev` after events whose assumptions hold. Then some obligation on the way to some node of
the explorer's tree matches `ev` (`ObMatches`) under some model of its symbols: of its kind,
label and metadata, with its path condition and definitions true and its condition evaluating
as `ev`'s.

* `RefSim.TracksUpTo`: the tracking property up to a relation `Ext` between the
  configuration's reference configuration and the run's point; a CFG merge needs it
  (`CFGDropExt`, `PathExplorer/RefSimDropCFG`), as the merged store leaves out locals the run
  binds. It is closed under the explorer's steps (`RefSim.stepClosedObls_tracksUpTo`,
  `StepClosedObls`) when `Ext` has the frame property `RefSim.ExtFrame` (a step of the run's
  point is matched by a step of the configuration `Ext` relates to it, with events observed
  alike, `Event.obs`, and `Ext` kept; `Ext` carries `NextOK` back), with escape
  `RefSim.TracksEscapeUpTo` (the run ended, or the configuration's next step runs an `assume`
  or an `assert` whose condition is not true).
* `RefSim.tracksUpTo_cover`: hence, by `exploreWith_covers_obls`, some path finishes with the
  tracking property up to `Ext` for the obligations on the way to its node, or some
  configuration has it and its escape.
* `RefSim.tracksUpTo_finished`: at a finished configuration the tracking property up to `Ext`
  is at the end of the run; `RefSim.tracksUpTo_finished_matched` and
  `RefSim.tracksEscapeUpTo_matched`: there, and at the escape, a failing check that ends the
  run is matched by one of the path's obligations (`ObMatches`); `RefSim.failure_matched_upTo`
  puts these together.
* `RefSim.stepClosedObls_tracks`, `RefSim.tracks_cover`, `RefSim.tracks_finished`,
  `RefSim.failure_matched`: the same for the tracking property itself (`RefSim.Tracks`), with
  escape `RefSim.TracksEscape`; these are the case `Ext := (· = ·)`, as `Tracks` and
  `TracksEscape` are their up-to forms at equality, which has the frame property
  (`RefSim.extFrame_eq`).
* `RefSim.out_tracks`: an outcome of a step that emits no event, keeps the model, records no
  obligation and changes at most the path condition meets the step conclusion (`StepConcl`);
  the instances' step lemmas use it for such steps.

What an instance proves (`RefSim.Sound`): the shape's ended configurations are allowed
(`EndsAllowed`); steps keep the configuration and path state below the counter (`keepsBelow`,
`below_mono`, `seedFresh`); a finished configuration stands for one without reference steps
(`finished_final`); a reference step at `AssumeFails` ends with an assumption, which fails
(`assumeFails_step`); and the step lemma (`step`): a reference step from a kept configuration
is matched by some outcome of the explorer's step from its step input, or `AssumeFails` holds.
The per-command part of a step lemma is shape-independent and public (`PathExplorer/RefSimCmd`:
`cmd_tracks`, `baseCmd_tracks`, `resolveGuard_tracks`, `forkBranch_tracks`, and the definitions
they mention), and so is the start of a run (`PathExplorer/RefSimStart`: `procStart_storeOK`);
the other lemmas there are private.

The instance for structured bodies is `structuredRefSim`, sound by `structuredRefSim_sound`
(both public, `PathExplorer/RefSimStructured`); the public links go through it:
`structured_proc_failure_matched` (`PathExplorer/RefSemWellTyped`), for the merge policy
`never`, and `structured_proc_failure_matched_anyPolicy` (`PathExplorer/RefSimMergeCover`). The
instance for CFG bodies is `cfgRefSim` (`PathExplorer/RefSimCFG`).

The client is arbitrary: nothing in the simulation reads it. `RefSim.failure_matched` and
`RefSim.failure_matched_upTo` cover runs that never merge; under any merge policy,
`RefSim.symCovered_failure_matched` (`PathExplorer/RefSimMergeCover`) covers a run `SymCovered`
with `RefSim.TrackW`, which steps keep or whose escape `RefSim.TrackBl` holds
(`RefSim.trackW_step`), and which merges keep from either branch.
-/

namespace Core.SymExec

open Imperative Lambda

public section

universe u

/-- An obligation that matches an event matches every event observed like it. -/
private theorem ObMatches.of_obs {M : ModeledFactory CoreLParams} {V : ValStore CoreLParams}
    {o : Obl} {ev ev' : Event Expression} (h : ev'.obs = ev.obs) (hm : ObMatches M V o ev') :
    ObMatches M V o ev := by
  cases ev with
  | assert a =>
    cases ev' with
    | assert a' =>
      simp only [Event.obs, Prod.mk.injEq, true_and] at h
      obtain ⟨hl, -, hmd, hf, he⟩ := h
      simp only [ObMatches] at hm ⊢
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hm
      exact ⟨hf ▸ h1, h2, hl ▸ h3, hmd ▸ h4, h5, h6, h7, h8.trans he⟩
    | assume | check | cover => simp [Event.obs] at h
  | check a =>
    cases ev' with
    | check a' =>
      simp only [Event.obs, Prod.mk.injEq, true_and] at h
      obtain ⟨hl, -, hmd, hf, he⟩ := h
      simp only [ObMatches] at hm ⊢
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hm
      exact ⟨hf ▸ h1, h2, hl ▸ h3, hmd ▸ h4, h5, h6, h7, h8.trans he⟩
    | assume | assert | cover => simp [Event.obs] at h
  | cover a =>
    cases ev' with
    | cover a' =>
      simp only [Event.obs, Prod.mk.injEq, true_and] at h
      obtain ⟨hl, -, hmd, hf, he⟩ := h
      simp only [ObMatches] at hm ⊢
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hm
      exact ⟨hf ▸ h1, h2, hl ▸ h3, hmd ▸ h4, h5, h6, h7, h8.trans he⟩
    | assume | assert | check => simp [Event.obs] at h
  | assume a =>
    cases ev' with
    | assume => exact hm.elim
    | assert | check | cover => simp [Event.obs] at h

/-- Obligations that match events match all events observed like them. -/
private theorem EvsMatch.of_obs {M : ModeledFactory CoreLParams} {V : ValStore CoreLParams} :
    ∀ {os : List Obl} {evs evs' : Trace Expression},
      evs'.map Event.obs = evs.map Event.obs → EvsMatch M V os evs' → EvsMatch M V os evs
  | _, [], [], _, hm => hm
  | _, _ :: _, [], h, _ => by simp at h
  | _, [], _ :: _, h, _ => by simp at h
  | os, ev :: evs, ev' :: evs', h, hm => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨h1, h2⟩ := h
    cases ev' with
    | assume a' =>
      cases ev with
      | assume a =>
        simp only [Event.obs, Prod.mk.injEq, true_and] at h1
        obtain ⟨-, -, -, hf, he⟩ := h1
        simp only [EvsMatch] at hm ⊢
        exact ⟨by rw [← he, ← hf]; exact hm.1, EvsMatch.of_obs h2 hm.2⟩
      | assert | check | cover => simp [Event.obs] at h1
    | assert a' =>
      cases os with
      | nil => simp [EvsMatch] at hm
      | cons o os =>
        cases ev with
        | assume | check | cover => simp [Event.obs] at h1
        | assert a =>
          simp only [EvsMatch] at hm ⊢
          exact ⟨hm.1.of_obs h1, EvsMatch.of_obs h2 hm.2⟩
    | check a' =>
      cases os with
      | nil => simp [EvsMatch] at hm
      | cons o os =>
        cases ev with
        | assume | assert | cover => simp [Event.obs] at h1
        | check a =>
          simp only [EvsMatch] at hm ⊢
          exact ⟨hm.1.of_obs h1, EvsMatch.of_obs h2 hm.2⟩
    | cover a' =>
      cases os with
      | nil => simp [EvsMatch] at hm
      | cons o os =>
        cases ev with
        | assume | assert | check => simp [Event.obs] at h1
        | cover a =>
          simp only [EvsMatch] at hm ⊢
          exact ⟨hm.1.of_obs h1, EvsMatch.of_obs h2 hm.2⟩

/-- A step simulation of a reference semantics, with configurations `R` and steps `refStep`, by
    the path explorer (`--vcgen symexec`) on the body shape `sh` under the modeled factory `M`:
    what ties an explorer configuration and a model of its symbols to a reference
    configuration. `RefSim.Sound` states what the simulation must meet. -/
structure RefSim (scfg : ExploreCfg) {C : Type} (sh : ProcBodyShape scfg C)
    (M : ModeledFactory CoreLParams) (R : Type u) (refStep : R → Trace Expression → R → Prop) where
  /-- The reference configuration an explorer configuration stands for under a model. -/
  absV : ValStore CoreLParams → C → R
  /-- The store of a reference configuration. -/
  refStore : R → SemanticStore Expression
  /-- What a model keeps along an explorer configuration at a counter. -/
  Inv : ValStore CoreLParams → Nat → C → Prop
  /-- An explorer configuration mentions only symbols below a counter. -/
  Below : Nat → C → Prop
  /-- What the explorer needs of the next step of a reference configuration. -/
  NextOK : R → Prop
  /-- The next step of a reference configuration runs an `assume` or an `assert` whose condition
      is not true. -/
  AssumeFails : R → Prop

namespace RefSim

variable {scfg : ExploreCfg} {C : Type} {sh : ProcBodyShape scfg C}
  {M : ModeledFactory CoreLParams} {R : Type u} {refStep : R → Trace Expression → R → Prop}

/-- One explorer step from `c` and path state `st`, under the model `V`, matches a reference
    step with events `evs` to `r'`: some outcome stops, or continues at a configuration kept
    (`Inv`) under a model `V'` that agrees with `V` below the counter and stands for `r'`, with
    the path condition and definitions true, the types kept, and new obligations matching
    `evs`. -/
@[expose] def StepConcl (S : RefSim scfg sh M R refStep) (fuel : Nat) (c : C) (st : PathState)
    (V : ValStore CoreLParams) (evs : Trace Expression) (r' : R) : Prop :=
  ∃ o ∈ sh.step fuel c scfg st,
      (∃ c' V' os, o.1 = .ok c' ∧ S.Inv V' o.2.next c' ∧ S.absV V' c' = r' ∧
        ContTracks M scfg.pre st o.2 V V' os evs (S.refStore r')) ∨
      ∃ r, o.1 = .stop r

/-- An outcome of a step that continues at `c'` with the model unchanged, records no obligation
    and changes at most the path condition, which stays true, meets `StepConcl`. -/
theorem out_tracks (S : RefSim scfg sh M R refStep) {V : ValStore CoreLParams} {fuel : Nat}
    {c c' : C} {st st' : PathState} {evs : Trace Expression} {r' : R}
    (hmem : (.ok c', st') ∈ sh.step fuel c scfg st)
    (hshape : st' = { st with pc := st'.pc }) (hpc' : PCTrue M V st'.pc)
    (hinv : S.Inv V st.next c') (habs : S.absV V c' = r') (hevs : evs = [])
    (htok : TypesOK st (S.refStore r')) (hV : VBelow M scfg.pre st.next V)
    (hdefs : DefsTrue M V st.defs) (hwf : PathWF V st) (hpcs' : ∀ p ∈ st'.pc, SortedIn V p.2.1) :
    S.StepConcl fuel c st V evs r' := by
  subst hevs
  have e1 : st'.next = st.next := by rw [hshape]
  have e2 : st'.defs = st.defs := by rw [hshape]
  have e3 : st'.types = st.types := by rw [hshape]
  have e4 : st'.segment = st.segment := by rw [hshape]
  refine ⟨_, hmem, Or.inl ⟨c', V, [], rfl, e1 ▸ hinv, habs, fun _ _ => rfl, e1 ▸ hV,
    hpc', e2 ▸ hdefs, ⟨e2 ▸ hwf.1, e2 ▸ hwf.2.1, hpcs'⟩, e1 ▸ Nat.le_refl _, e3, ?_, by simp [e4],
    by simp [EvsMatch]⟩⟩
  intro y ty w hy; rw [e3] at hy; exact htok y ty w hy

/-- What a step simulation must meet for the path explorer's runs to cover the reference
    runs. -/
structure Sound (S : RefSim scfg sh M R refStep) : Prop where
  /-- The body's ended configurations are allowed ones. -/
  endsAllowed : EndsAllowed sh
  /-- Steps keep the configuration and the path state below the path's counter. -/
  keepsBelow : StepKeeps sh (fun c st => S.Below st.next c ∧ PathBelow scfg.pre st.next st)
  /-- `Below` holds at every larger counter. -/
  below_mono : ∀ {n m : Nat} {c : C}, n ≤ m → S.Below n c → S.Below m c
  /-- A step from the step input at a seed leaves its path state below its counter. -/
  seedFresh : ∀ (fuel seed : Nat) (c : C) (st : PathState), S.Below seed c →
    (∀ p ∈ st.pc, SymsBelow scfg.pre seed p.2.1) → DefsBelow scfg.pre seed st.defs →
    MemoSound st.memo st.defs →
    ∀ o ∈ sh.step fuel c scfg (stepInput sh c st seed), PathBelow scfg.pre o.2.next o.2
  /-- A finished explorer configuration stands for a reference configuration without steps. -/
  finished_final : ∀ (V : ValStore CoreLParams) (c : C), sh.ended c = some .finished →
    ∀ evs r, ¬ refStep (S.absV V c) evs r
  /-- A reference step at `AssumeFails` emits events ending with an assumption, which does not
      hold (an `assert` emits its check first). -/
  assumeFails_step : ∀ (V : ValStore CoreLParams) (c : C) {evs : Trace Expression} {r : R},
    S.AssumeFails (S.absV V c) → refStep (S.absV V c) evs r →
    ∃ pre a, evs = pre ++ [.assume a] ∧ ¬ (BigStep.evalInterp (P := Expression)).holds () a
  /-- A reference step from a kept configuration is matched by the explorer's step from its
      step input at any seed at least the counter, unless `AssumeFails` holds. -/
  step : ∀ (fuel : Nat) (c : C) (st : PathState) (V : ValStore CoreLParams)
    (evs : Trace Expression) (r' : R) (seed : Nat), st.next ≤ seed → sh.ended c = none →
    S.Inv V st.next c → S.Below st.next c → VBelow M scfg.pre st.next V → PCTrue M V st.pc →
    DefsTrue M V st.defs → PathWF V st → PathBelow scfg.pre st.next st →
    TypesOK st (S.refStore (S.absV V c)) → S.NextOK (S.absV V c) →
    refStep (S.absV V c) evs r' →
    S.AssumeFails (S.absV V c) ∨ S.StepConcl fuel c (stepInput sh c st seed) V evs r'

/-- The tracking property of a path up to `Ext`, against a reference run from `r₀` with events
    `evsT` to `rEnd`: some model `V` keeps the path's configuration (`Inv`), with the path
    condition, definitions and types true under `V`; the configuration stands for a configuration
    that `Ext` relates to a point `r` of the run reached from `r₀` with events `evsDone`, from
    which the rest of the run, with events `evsRest`, reaches `rEnd`; and the path's obligations
    `os` match `evsDone`, with their data below the path's counter. A CFG merge leaves out locals
    that the run binds, so the merged path tracks the run only up to such a relation. -/
@[expose] def TracksUpTo (S : RefSim scfg sh M R refStep) (Ext : R → R → Prop) (r₀ rEnd : R)
    (evsT : Trace Expression) (c : C) (st : PathState) (os : List Obl) : Prop :=
  ∃ V evsDone evsRest r,
    S.Inv V st.next c ∧ VBelow M scfg.pre st.next V ∧ PCTrue M V st.pc ∧
    DefsTrue M V st.defs ∧ PathWF V st ∧ TypesOK st (S.refStore (S.absV V c)) ∧
    Ext (S.absV V c) r ∧ ReflTransTrace refStep r₀ evsDone r ∧
    ReflTransTrace refStep r evsRest rEnd ∧
    evsDone ++ evsRest = evsT ∧ EvsMatch M V os evsDone ∧
    ∀ o ∈ os, OblDataBelow scfg.pre st.next o

/-- The tracking property of a path: the tracking property up to equality (`TracksUpTo`), where
    the configuration stands for a point of the run itself. -/
abbrev Tracks (S : RefSim scfg sh M R refStep) (r₀ rEnd : R) (evsT : Trace Expression)
    (c : C) (st : PathState) (os : List Obl) : Prop :=
  S.TracksUpTo (· = ·) r₀ rEnd evsT c st os

/-- The tracking property implies the tracking property up to any reflexive relation. -/
theorem tracksUpTo_of_tracks {S : RefSim scfg sh M R refStep} {Ext : R → R → Prop}
    (hrefl : ∀ r, Ext r r) {r₀ rEnd : R} {evsT : Trace Expression} {c : C} {st : PathState}
    {os : List Obl} (h : S.Tracks r₀ rEnd evsT c st os) :
    S.TracksUpTo Ext r₀ rEnd evsT c st os := by
  obtain ⟨V, evsDone, evsRest, r, h1, h2, h3, h4, h5, h6, rfl, h7, h8, h9, h10, h11⟩ := h
  exact ⟨V, evsDone, evsRest, _, h1, h2, h3, h4, h5, h6, hrefl _, h7, h8, h9, h10, h11⟩

/-- The frame property of a relation `Ext` between reference configurations, for the step
    simulation `S`: when `Ext r r'`, every step of `r'` is matched by a step of `r` whose events
    are observed alike (`Event.obs`), to configurations `Ext` relates again; and `r` meets
    `NextOK` when `r'` does. -/
structure ExtFrame (S : RefSim scfg sh M R refStep) (Ext : R → R → Prop) : Prop where
  /-- A step of the extended configuration is matched by a step of the configuration. -/
  step : ∀ {r r' y : R} {evs : Trace Expression}, Ext r r' → refStep r' evs y →
    ∃ evs' y', refStep r evs' y' ∧ Ext y' y ∧ evs'.map Event.obs = evs.map Event.obs
  /-- The configuration meets `NextOK` when the extended configuration does. -/
  nextOK : ∀ {r r' : R}, Ext r r' → S.NextOK r' → S.NextOK r

/-- Equality has the frame property. -/
theorem extFrame_eq (S : RefSim scfg sh M R refStep) : S.ExtFrame (· = ·) where
  step := by
    intro r r' y evs hr h
    change r = r' at hr
    subst hr
    exact ⟨evs, y, h, rfl, rfl⟩
  nextOK := by
    intro r r' hr h
    change r = r' at hr
    subst hr
    exact h

/-- The escape of the tracking property up to `Ext`: some model `V` makes the path condition
    and the definitions true, the configuration stands for a configuration `Ext` relates to a
    point `r` of the run reached from `r₀` with events `evsDone` that the path's obligations
    match, from which the rest of the run, with events `evsRest`, reaches `rEnd`; and either `r`
    is the run's end with all its events, or the configuration's next step runs an `assume` or
    an `assert` whose condition is not true. -/
@[expose] def TracksEscapeUpTo (S : RefSim scfg sh M R refStep) (Ext : R → R → Prop)
    (r₀ rEnd : R) (evsT : Trace Expression) (c : C) (st : PathState) (os : List Obl) : Prop :=
  ∃ V evsDone evsRest r, PCTrue M V st.pc ∧ DefsTrue M V st.defs ∧ Ext (S.absV V c) r ∧
    ReflTransTrace refStep r₀ evsDone r ∧ ReflTransTrace refStep r evsRest rEnd ∧
    evsDone ++ evsRest = evsT ∧ EvsMatch M V os evsDone ∧
    ((r = rEnd ∧ evsDone = evsT) ∨ S.AssumeFails (S.absV V c))

/-- The escape of the tracking property: its escape up to equality (`TracksEscapeUpTo`), where
    the configuration stands for a point of the run itself. -/
abbrev TracksEscape (S : RefSim scfg sh M R refStep) (r₀ rEnd : R)
    (evsT : Trace Expression) (c : C) (st : PathState) (os : List Obl) : Prop :=
  S.TracksEscapeUpTo (· = ·) r₀ rEnd evsT c st os

/-- **The tracking property up to `Ext` is closed under the explorer's steps.** For a sound step
    simulation, a relation `Ext` with the frame property (`ExtFrame`) and a reference run from
    `r₀` to `rEnd` every reached configuration of which meets `NextOK`: the tracking property up
    to `Ext` (`TracksUpTo`), with the configuration and path data below the counter, is
    step-closed (`StepClosedObls`), with escape `TracksEscapeUpTo`. -/
theorem stepClosedObls_tracksUpTo {S : RefSim scfg sh M R refStep} {Ext : R → R → Prop}
    (hS : S.Sound) (hE : S.ExtFrame Ext) (r₀ rEnd : R) (evsT : Trace Expression)
    (hok : ∀ evs x, ReflTransTrace refStep r₀ evs x → S.NextOK x) :
    StepClosedObls sh
      (fun c st os => S.TracksUpTo Ext r₀ rEnd evsT c st os ∧
        (S.Below st.next c ∧ PathBelow scfg.pre st.next st))
      (fun c st os => S.TracksEscapeUpTo Ext r₀ rEnd evsT c st os ∧
        (S.Below st.next c ∧ PathBelow scfg.pre st.next st)) := by
  refine StepClosedObls.and ?_ hS.keepsBelow
  intro c st os hp hq hend fuel seed hseed
  obtain ⟨V, evsDone, evsRest, r, hinv, hV, hpc, hdefs, hwf, htok, hext, hreach, hrest, happ,
    hm, hob⟩ := hp
  obtain ⟨hbel, hb⟩ := hq
  cases hrest with
  | refl => exact Or.inl ⟨V, evsDone, [], _, hpc, hdefs, hext, hreach, .refl _, happ, hm,
      Or.inl ⟨rfl, by simpa using happ⟩⟩
  | step _ e y rest _ hs hr =>
    obtain ⟨e', y', hs', hext', hobs⟩ := hE.step hext hs
    rcases hS.step fuel c st V e' y' seed hseed hend hinv hbel hV hpc hdefs hwf hb htok
        (hE.nextOK hext (hok _ _ hreach)) hs' with hf | ⟨o, ho, h⟩
    · exact Or.inl ⟨V, evsDone, e ++ rest, r, hpc, hdefs, hext, hreach,
        .step _ e y rest _ hs hr, happ, hm, Or.inr hf⟩
    · refine Or.inr ⟨o, ho, ?_⟩
      rcases h with ⟨c', V', os', hos, hinv', habs, hag, hVb, hpc', hdefs', hwf', hle, -,
        htok', hseg, hm', hdeq⟩ | hst
      · have hfresh := hS.seedFresh fuel seed c st (hS.below_mono hseed hbel)
          (fun p hp => (hb.pc p hp).mono hseed) (hb.defs.mono hseed) hb.memo o ho
        have hsegr : o.2.segment.reverse = os'.reverse := by simp [hseg, stepInput]
        have hle' : st.next ≤ o.2.next := Nat.le_trans hseed hle
        refine Or.inl ⟨c', hos, V', evsDone ++ e, rest, y, hinv', hVb, hpc', hdefs', hwf',
          by rw [habs]; exact htok', by rw [habs]; exact hext', ?_, hr,
          by rw [List.append_assoc]; exact happ, ?_, ?_⟩
        · simpa using ReflTransTrace.trans _ hreach (ReflTransTrace.step _ e y [] y hs (.refl y))
        · rw [hsegr]
          exact EvsMatch.append
            (EvsMatch.agree hag (fun o ho => (hob o ho).mono hseed) hm) (EvsMatch.of_obs hobs hm')
        · intro ob hob'
          rcases List.mem_append.mp hob' with hob' | hob'
          · exact (hob ob hob').mono hle'
          · rw [List.mem_reverse] at hob'
            have hbel_ob := hfresh.segment ob hob'
            refine ⟨hbel_ob.2, hbel_ob.1, ?_⟩
            rw [hseg, List.mem_append] at hob'
            rcases hob' with hob' | hob'
            · rw [hdeq ob hob']
              exact (hb.defs.mono hseed).mono hle
            · simp [stepInput] at hob'
      · exact Or.inr hst

/-- At a finished configuration, the tracking property up to `Ext` is at the end of the
    reference run: the configuration stands for a configuration `Ext` relates to `rEnd`, and the
    obligations match all of the run's events. -/
theorem tracksUpTo_finished {S : RefSim scfg sh M R refStep} {Ext : R → R → Prop}
    (hS : S.Sound) (hE : S.ExtFrame Ext) {r₀ rEnd : R} {evsT : Trace Expression} {c : C}
    {st : PathState} {os : List Obl} (h : S.TracksUpTo Ext r₀ rEnd evsT c st os)
    (hf : sh.ended c = some .finished) :
    ∃ V, Ext (S.absV V c) rEnd ∧ PCTrue M V st.pc ∧ DefsTrue M V st.defs ∧
      ReflTransTrace refStep r₀ evsT rEnd ∧ EvsMatch M V os evsT := by
  obtain ⟨V, evsDone, evsRest, r, -, -, hpc, hdefs, -, -, hext, hreach, hrest, happ, hm, -⟩ := h
  cases hrest with
  | refl =>
    simp only [List.append_nil] at happ
    subst happ
    exact ⟨V, hext, hpc, hdefs, hreach, hm⟩
  | step _ _ _ _ _ hs _ =>
    obtain ⟨_, _, hs', -⟩ := hE.step hext hs
    exact absurd hs' (hS.finished_final V c hf _ _)

/-- **At a finished configuration, a failing check that ends the run is matched.** For a sound
    step simulation and a relation `Ext` with the frame property, at a finished configuration
    with the tracking property up to `Ext` against a run emitting `evs0 ++ [ev]`, where `ev` is
    a check: some obligation of the path matches `ev` under some valuation (`ObMatches`). -/
theorem tracksUpTo_finished_matched {S : RefSim scfg sh M R refStep} {Ext : R → R → Prop}
    (hS : S.Sound) (hE : S.ExtFrame Ext) {r₀ rEnd : R} {evsT : Trace Expression} {c : C}
    {st : PathState} {os : List Obl} (h : S.TracksUpTo Ext r₀ rEnd evsT c st os)
    (hf : sh.ended c = some .finished) {evs0 : Trace Expression} {ev : Event Expression}
    (htr : evsT = evs0 ++ [ev]) (hev : ∀ a, ev ≠ .assume a) :
    ∃ o ∈ os, ∃ V, ObMatches M V o ev := by
  obtain ⟨V, -, -, -, -, hm⟩ := tracksUpTo_finished hS hE h hf
  obtain ⟨o, ho, hmo⟩ := evsMatch_last hev hm htr
  exact ⟨o, ho, V, hmo⟩

/-- **At the escape, a failing check that ends the run is matched.** For a sound step simulation
    and a relation `Ext` with the frame property, at a configuration with the escape of the
    tracking property up to `Ext` (`TracksEscapeUpTo`) against a run emitting `evs0 ++ [ev]`,
    where `ev` is a check and the assumptions of `evs0` hold: some obligation of the path
    matches `ev` under some valuation (`ObMatches`). -/
theorem tracksEscapeUpTo_matched {S : RefSim scfg sh M R refStep} {Ext : R → R → Prop}
    (hS : S.Sound) (hE : S.ExtFrame Ext) {r₀ rEnd : R} {evsT : Trace Expression} {c : C}
    {st : PathState} {os : List Obl} (h : S.TracksEscapeUpTo Ext r₀ rEnd evsT c st os)
    {evs0 : Trace Expression} {ev : Event Expression} (htr : evsT = evs0 ++ [ev])
    (hA : Trace.AssumptionsHold Expression (BigStep.evalInterp (P := Expression)) () evs0)
    (hev : ∀ a, ev ≠ .assume a) :
    ∃ o ∈ os, ∃ V, ObMatches M V o ev := by
  obtain ⟨V, evsDone, evsRest, r, -, -, hext, -, hrest, happ, hm, hend⟩ := h
  -- The run's rest is empty: the failing assumption its first step would end with comes before
  -- `ev`.
  have hnil : evsRest = [] := by
    rcases hend with ⟨-, hd⟩ | hfail
    · rw [hd] at happ; simpa using happ
    · cases hrest with
      | refl => rfl
      | step _ e y rest _ hs _ =>
        exfalso
        obtain ⟨e', y', hs', -, hobs⟩ := hE.step hext hs
        obtain ⟨pre, a', rfl, ha'⟩ := hS.assumeFails_step V c hfail hs'
        obtain ⟨e0, ev1, rfl⟩ : ∃ e0 ev1, e = e0 ++ [ev1] := by
          rcases List.eq_nil_or_concat e with rfl | ⟨e0, ev1, rfl⟩
          · simp at hobs
          · exact ⟨e0, ev1, List.concat_eq_append ..⟩
        rw [List.map_append, List.map_append] at hobs
        have hobs : [Event.assume a'].map Event.obs = [ev1].map Event.obs :=
          (List.append_inj' hobs (by simp)).2
        have hmem : ev1 ∈ evs0 ++ [ev] := by
          rw [← htr, ← happ]; simp
        cases ev1 with
        | assume a =>
          rcases List.mem_append.1 hmem with h1 | h1
          · exact ha' (feasible_obs (evs := [.assume a]) hobs
              (fun b hb => by
                rw [List.mem_singleton] at hb
                cases hb
                exact hA _ h1) a' List.mem_cons_self)
          · exact hev a (List.mem_singleton.1 h1).symm
        | assert | check | cover => simp [Event.obs] at hobs
  rw [hnil, List.append_nil] at happ
  obtain ⟨o, ho, hmo⟩ := evsMatch_last hev hm (happ.trans htr)
  exact ⟨o, ho, V, hmo⟩

/-- A path with the tracking property up to `Ext`, for a sound step simulation, does not end
    infeasible. -/
private theorem tracksUpTo_not_infeasible {S : RefSim scfg sh M R refStep}
    {Ext : R → R → Prop} (hS : S.Sound) {r₀ rEnd : R} {evsT : Trace Expression} {c : C}
    {st : PathState} {os : List Obl} (htr : S.TracksUpTo Ext r₀ rEnd evsT c st os) {l : String}
    (hwhy : sh.ended c = some (.infeasible l) ∨
      ∃ before, infeasibleStatus before st = some (.infeasible l)) : False := by
  obtain ⟨V, -, -, -, -, -, hpc, -⟩ := htr
  rcases hwhy with hend | ⟨before, hinf⟩
  · exact hS.endsAllowed.not_infeasible c l hend
  · exact infeasibleStatus_sound hinf (holds := DenTrue M V) (denTrue_not_false (M := M) (σ := V))
      hpc

/-- **The explorer's paths track every reference run up to `Ext`.** For a sound step
    simulation and a relation `Ext` with the frame property, let a complete run of the explorer
    that never merges, with any client, start at the root with no open joins from a
    configuration and path state with the tracking property up to `Ext` (`TracksUpTo`) for no
    obligations, against a reference run from `r₀` to `rEnd` whose reached configurations meet
    `NextOK`, with the configuration and path data below the counter. Then some path finishes
    with the tracking property up to `Ext` for the obligations on the way to its node
    (`chainObls`), or some configuration, path state and obligations have the tracking property
    up to `Ext` and its escape (`TracksEscapeUpTo`), with the configuration and path data below
    the counter, the obligations starting the way to some node of the tree. -/
theorem tracksUpTo_cover {S : RefSim scfg sh M R refStep} {Ext : R → R → Prop} (hS : S.Sound)
    (hE : S.ExtFrame Ext) {σ : Type} {maxSteps : Nat} {start : Entry C σ}
    {cl : ExplorerClient σ} {proc : String} (r₀ rEnd : R) (evsT : Trace Expression)
    (hok : ∀ evs x, ReflTransTrace refStep r₀ evs x → S.NextOK x)
    (hj : start.joins = [])
    (hstart : S.TracksUpTo Ext r₀ rEnd evsT start.cfg start.st [])
    (hq : S.Below start.st.next start.cfg ∧ PathBelow scfg.pre start.st.next start.st)
    (hc : (exploreWith sh maxSteps start cl .never proc).result.completeness = .complete) :
    (∃ en ∈ (exploreWith sh maxSteps start cl .never proc).ended, ∃ c,
        S.TracksUpTo Ext r₀ rEnd evsT c en.st
          (chainObls (exploreWith sh maxSteps start cl .never proc).result.nodes en.node) ∧
        en.env = IEnv.ofSym (sh.env c) ∧ sh.ended c = some .finished) ∨
      ∃ c st os, S.TracksUpTo Ext r₀ rEnd evsT c st os ∧
        S.TracksEscapeUpTo Ext r₀ rEnd evsT c st os ∧
        S.Below st.next c ∧ PathBelow scfg.pre st.next st ∧
        ∃ i < (exploreWith sh maxSteps start cl .never proc).result.nodes.size,
          os <+: chainObls (exploreWith sh maxSteps start cl .never proc).result.nodes i := by
  rcases exploreWith_covers_obls hS.endsAllowed hj
      (stepClosedObls_tracksUpTo hS hE r₀ rEnd evsT hok) ⟨hstart, hq⟩ hc with
    ⟨en, hen, c, ⟨hp, -⟩, he, hf⟩ | ⟨en, -, l, -, c, ⟨hp, -⟩, hwhy⟩ |
      ⟨c, st, os, ⟨hp, hq'⟩, ⟨hb, -⟩, i, hi, hpre⟩
  · exact Or.inl ⟨en, hen, c, hp, he, hf⟩
  · exact (tracksUpTo_not_infeasible hS hp hwhy).elim
  · exact Or.inr ⟨c, st, os, hp, hb, hq'.1, hq'.2, i, hi, hpre⟩

/-- **A failing check of a reference run has a matching obligation, up to `Ext`.** For a sound
    step simulation, a relation `Ext` with the frame property and a complete run of the explorer
    that never merges, with any client, from a start at the root with no open joins with the
    tracking property up to `Ext` against a reference run from `r₀` emitting `evs0 ++ [ev]`,
    where `ev` is a check and the assumptions of `evs0` hold: some obligation on the way to some
    node of the tree matches `ev` under some valuation (`ObMatches`). -/
theorem failure_matched_upTo {S : RefSim scfg sh M R refStep} {Ext : R → R → Prop}
    (hS : S.Sound) (hE : S.ExtFrame Ext) {σ : Type} {maxSteps : Nat} {start : Entry C σ}
    {cl : ExplorerClient σ} {proc : String} (r₀ rEnd : R) (evsT : Trace Expression)
    (hok : ∀ evs x, ReflTransTrace refStep r₀ evs x → S.NextOK x)
    (hj : start.joins = [])
    (hstart : S.TracksUpTo Ext r₀ rEnd evsT start.cfg start.st [])
    (hq : S.Below start.st.next start.cfg ∧ PathBelow scfg.pre start.st.next start.st)
    (hc : (exploreWith sh maxSteps start cl .never proc).result.completeness = .complete)
    {evs0 : Trace Expression} {ev : Event Expression} (htr : evsT = evs0 ++ [ev])
    (hA : Trace.AssumptionsHold Expression (BigStep.evalInterp (P := Expression)) () evs0)
    (hev : ∀ a, ev ≠ .assume a) :
    ∃ i, ∃ o ∈ chainObls (exploreWith sh maxSteps start cl .never proc).result.nodes i,
      ∃ V, ObMatches M V o ev := by
  rcases tracksUpTo_cover hS hE r₀ rEnd evsT hok hj hstart hq hc with
    ⟨en, -, c, hp, -, hf⟩ | ⟨c, st, os, -, hb, -, -, i, -, hpre⟩
  · obtain ⟨o, ho, V, hmo⟩ := tracksUpTo_finished_matched hS hE hp hf htr hev
    exact ⟨en.node, o, ho, V, hmo⟩
  · obtain ⟨o, ho, V, hmo⟩ := tracksEscapeUpTo_matched hS hE hb htr hA hev
    exact ⟨i, o, hpre.subset ho, V, hmo⟩

/-- **The tracking property is closed under the explorer's steps.** For a sound step simulation
    and a reference run from `r₀` to `rEnd` every reached configuration of which meets `NextOK`:
    the tracking property (`Tracks`), with the configuration and path data below the counter, is
    step-closed (`StepClosedObls`), with escape `TracksEscape`. -/
theorem stepClosedObls_tracks {S : RefSim scfg sh M R refStep} (hS : S.Sound)
    (r₀ rEnd : R) (evsT : Trace Expression)
    (hok : ∀ evs x, ReflTransTrace refStep r₀ evs x → S.NextOK x) :
    StepClosedObls sh
      (fun c st os => S.Tracks r₀ rEnd evsT c st os ∧
        (S.Below st.next c ∧ PathBelow scfg.pre st.next st))
      (fun c st os => S.TracksEscape r₀ rEnd evsT c st os ∧
        (S.Below st.next c ∧ PathBelow scfg.pre st.next st)) :=
  stepClosedObls_tracksUpTo hS (extFrame_eq S) r₀ rEnd evsT hok

/-- **The explorer's paths track every reference run.** For a sound step simulation, let a
    complete run of the explorer that never merges, with any client, start at the root with no
    open joins from a configuration and path state with the tracking property (`Tracks`) for no
    obligations, against a reference run from `r₀` to `rEnd` whose reached configurations meet
    `NextOK`, with the configuration and path data below the counter. Then some path finishes
    with the tracking property for the obligations on the way to its node (`chainObls`), or some
    configuration, path state and obligations have the tracking property and its escape
    (`TracksEscape`), the obligations starting the way to some node of the tree. -/
theorem tracks_cover {S : RefSim scfg sh M R refStep} (hS : S.Sound) {σ : Type}
    {maxSteps : Nat} {start : Entry C σ} {cl : ExplorerClient σ} {proc : String}
    (r₀ rEnd : R) (evsT : Trace Expression)
    (hok : ∀ evs x, ReflTransTrace refStep r₀ evs x → S.NextOK x)
    (hj : start.joins = [])
    (hstart : S.Tracks r₀ rEnd evsT start.cfg start.st [])
    (hq : S.Below start.st.next start.cfg ∧ PathBelow scfg.pre start.st.next start.st)
    (hc : (exploreWith sh maxSteps start cl .never proc).result.completeness = .complete) :
    (∃ en ∈ (exploreWith sh maxSteps start cl .never proc).ended, ∃ c,
        S.Tracks r₀ rEnd evsT c en.st
          (chainObls (exploreWith sh maxSteps start cl .never proc).result.nodes en.node) ∧
        en.env = IEnv.ofSym (sh.env c) ∧ sh.ended c = some .finished) ∨
      ∃ c st os, S.Tracks r₀ rEnd evsT c st os ∧ S.TracksEscape r₀ rEnd evsT c st os ∧
        S.Below st.next c ∧ PathBelow scfg.pre st.next st ∧
        ∃ i < (exploreWith sh maxSteps start cl .never proc).result.nodes.size,
          os <+: chainObls (exploreWith sh maxSteps start cl .never proc).result.nodes i := by
  rcases tracksUpTo_cover hS (extFrame_eq S) r₀ rEnd evsT hok hj hstart hq hc with
    ⟨en, hen, c, hp, he, hf⟩ | ⟨c, st, os, hp, hb, hbel, hpb, i, hi, hpre⟩
  · exact Or.inl ⟨en, hen, c, hp, he, hf⟩
  · exact Or.inr ⟨c, st, os, hp, hb, hbel, hpb, i, hi, hpre⟩

/-- At a finished configuration, the tracking property is at the end of the reference run: the
    configuration stands for `rEnd`, and the obligations match all of the run's events. -/
theorem tracks_finished {S : RefSim scfg sh M R refStep} (hS : S.Sound) {r₀ rEnd : R}
    {evsT : Trace Expression} {c : C} {st : PathState} {os : List Obl}
    (h : S.Tracks r₀ rEnd evsT c st os) (hf : sh.ended c = some .finished) :
    ∃ V, S.absV V c = rEnd ∧ PCTrue M V st.pc ∧ DefsTrue M V st.defs ∧
      ReflTransTrace refStep r₀ evsT rEnd ∧ EvsMatch M V os evsT :=
  tracksUpTo_finished hS (extFrame_eq S) h hf

/-- **A failing check of a reference run has a matching obligation.** For a sound step
    simulation and a complete run of the explorer that never merges, with any client, from a
    start at the root with no open joins with the tracking property against a reference run from
    `r₀` emitting `evs0 ++ [ev]`, where `ev` is a check and the assumptions of `evs0` hold: some
    obligation on the way to some node of the tree matches `ev` under some valuation
    (`ObMatches`): of its kind, label and metadata, with its path condition and definitions true
    and its condition evaluating as `ev`'s. -/
theorem failure_matched {S : RefSim scfg sh M R refStep} (hS : S.Sound) {σ : Type}
    {maxSteps : Nat} {start : Entry C σ} {cl : ExplorerClient σ} {proc : String}
    (r₀ rEnd : R) (evsT : Trace Expression)
    (hok : ∀ evs x, ReflTransTrace refStep r₀ evs x → S.NextOK x)
    (hj : start.joins = [])
    (hstart : S.Tracks r₀ rEnd evsT start.cfg start.st [])
    (hq : S.Below start.st.next start.cfg ∧ PathBelow scfg.pre start.st.next start.st)
    (hc : (exploreWith sh maxSteps start cl .never proc).result.completeness = .complete)
    {evs0 : Trace Expression} {ev : Event Expression} (htr : evsT = evs0 ++ [ev])
    (hA : Trace.AssumptionsHold Expression (BigStep.evalInterp (P := Expression)) () evs0)
    (hev : ∀ a, ev ≠ .assume a) :
    ∃ i, ∃ o ∈ chainObls (exploreWith sh maxSteps start cl .never proc).result.nodes i,
      ∃ V, ObMatches M V o ev :=
  failure_matched_upTo hS (extFrame_eq S) r₀ rEnd evsT hok hj hstart hq hc htr
    hA hev

end RefSim

end -- public section

end Core.SymExec
