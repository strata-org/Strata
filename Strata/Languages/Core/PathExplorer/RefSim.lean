/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PathExplorer.RefSimCmd
public import Strata.Languages.Core.PathExplorerObligations
public import Strata.Languages.Core.PathExplorerComplete
import all Strata.Languages.Core.PathExplorer.RefSimCmd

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

* `RefSim.stepClosedObls_tracks`: the tracking property is closed under the explorer's steps
  (`StepClosedObls`), with escape `RefSim.TracksEscape` (the run ended, or its next step runs
  an `assume` whose condition is not true).
* `RefSim.tracks_cover`: hence, by `exploreWith_covers_obls`, some path finishes with the
  tracking property for the obligations on the way to its node, or some configuration has the
  tracking property and its escape.
* `RefSim.tracks_finished`: at a finished configuration the tracking property is at the end of
  the run.
* `RefSim.out_tracks`: an outcome of a step that emits no event, keeps the model, records no
  obligation and changes at most the path condition meets the step conclusion (`StepConcl`);
  the instances' step lemmas use it for such steps.

What an instance proves (`RefSim.Sound`): the shape's ended configurations are allowed
(`EndsAllowed`); steps keep the configuration and path state below the counter (`keepsBelow`,
`below_mono`, `seedFresh`); a finished configuration stands for one without reference steps
(`finished_final`); a reference step at `AssumeFails` emits one assumption, which fails
(`assumeFails_step`); and the step lemma (`step`): a reference step from a kept configuration
is matched by some outcome of the explorer's step from its step input, or `AssumeFails` holds.
The per-command part of a step lemma is shape-independent and public (`PathExplorer/RefSimCmd`:
`cmd_tracks`, `baseCmd_tracks`, `resolveGuard_tracks`, `forkBranch_tracks`, and the definitions
they mention), and so is the start of a run (`PathExplorer/RefSimStart`: `procStart_storeOK`);
the other lemmas there are private.

The instance for structured bodies is `structuredRefSim`, sound by `structuredRefSim_sound`
(both public, `PathExplorer/RefSimStructured`); the public link
`structured_proc_failure_matched` (`PathExplorer/RefSemWellTyped`) goes through it. The instance
for CFG bodies is `cfgRefSim` (`PathExplorer/RefSimCFG`).

The client is arbitrary: nothing in the simulation reads it. The merge policy is `.never`, and
nothing in `RefSim` mentions merge policies; covering merges would add a join condition, that
the explorer's join keeps `Inv` and `absV` up to the merged store.
-/

namespace Core.SymExec

open Imperative Lambda

public section

universe u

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
  /-- The next step of a reference configuration runs an `assume` whose condition is not true. -/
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

/-- What a step simulation must meet for the path explorer's runs that never merge to cover the
    reference runs. -/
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
  /-- A reference step at `AssumeFails` emits one assumption, which does not hold. -/
  assumeFails_step : ∀ (V : ValStore CoreLParams) (c : C) {evs : Trace Expression} {r : R},
    S.AssumeFails (S.absV V c) → refStep (S.absV V c) evs r →
    ∃ a, evs = [.assume a] ∧ ¬ (BigStep.evalInterp (P := Expression)).holds () a
  /-- A reference step from a kept configuration is matched by the explorer's step from its
      step input at any seed at least the counter, unless `AssumeFails` holds. -/
  step : ∀ (fuel : Nat) (c : C) (st : PathState) (V : ValStore CoreLParams)
    (evs : Trace Expression) (r' : R) (seed : Nat), st.next ≤ seed → sh.ended c = none →
    S.Inv V st.next c → S.Below st.next c → VBelow M scfg.pre st.next V → PCTrue M V st.pc →
    DefsTrue M V st.defs → PathWF V st → PathBelow scfg.pre st.next st →
    TypesOK st (S.refStore (S.absV V c)) → S.NextOK (S.absV V c) →
    refStep (S.absV V c) evs r' →
    S.AssumeFails (S.absV V c) ∨ S.StepConcl fuel c (stepInput sh c st seed) V evs r'

/-- The tracking property of a path, against a reference run from `r₀` with events `evsT` to
    `rEnd`: some model `V` keeps the path's configuration (`Inv`), with the path condition,
    definitions and types true under `V`; the configuration stands for a point of the run reached
    from `r₀` with events `evsDone`, from which the rest of the run, with events `evsRest`,
    reaches `rEnd`; and the path's obligations `os` match `evsDone`, with their data below the
    path's counter. -/
@[expose] def Tracks (S : RefSim scfg sh M R refStep) (r₀ rEnd : R) (evsT : Trace Expression)
    (c : C) (st : PathState) (os : List Obl) : Prop :=
  ∃ V evsDone evsRest,
    S.Inv V st.next c ∧ VBelow M scfg.pre st.next V ∧ PCTrue M V st.pc ∧
    DefsTrue M V st.defs ∧ PathWF V st ∧ TypesOK st (S.refStore (S.absV V c)) ∧
    ReflTransTrace refStep r₀ evsDone (S.absV V c) ∧
    ReflTransTrace refStep (S.absV V c) evsRest rEnd ∧
    evsDone ++ evsRest = evsT ∧ EvsMatch M V os evsDone ∧
    ∀ o ∈ os, OblDataBelow scfg.pre st.next o

/-- The escape of the tracking property: some model `V` makes the path condition and the
    definitions true, the configuration stands for a point of the run reached from `r₀` with
    events `evsDone` that the path's obligations match, from which the rest of the run, with
    events `evsRest`, reaches `rEnd`; and either that point is the run's end with all its events,
    or the run's next step runs an `assume` whose condition is not true. -/
@[expose] def TracksEscape (S : RefSim scfg sh M R refStep) (r₀ rEnd : R)
    (evsT : Trace Expression) (c : C) (st : PathState) (os : List Obl) : Prop :=
  ∃ V evsDone evsRest, PCTrue M V st.pc ∧ DefsTrue M V st.defs ∧
    ReflTransTrace refStep r₀ evsDone (S.absV V c) ∧
    ReflTransTrace refStep (S.absV V c) evsRest rEnd ∧
    evsDone ++ evsRest = evsT ∧ EvsMatch M V os evsDone ∧
    ((S.absV V c = rEnd ∧ evsDone = evsT) ∨ S.AssumeFails (S.absV V c))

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
        (S.Below st.next c ∧ PathBelow scfg.pre st.next st)) := by
  refine StepClosedObls.and ?_ hS.keepsBelow
  intro c st os hp hq hend fuel seed hseed
  obtain ⟨V, evsDone, evsRest, hinv, hV, hpc, hdefs, hwf, htok, hreach, hrest, happ, hm,
    hob⟩ := hp
  obtain ⟨hbel, hb⟩ := hq
  cases hrest with
  | refl => exact Or.inl ⟨V, evsDone, [], hpc, hdefs, hreach, .refl _, happ, hm,
      Or.inl ⟨rfl, by simpa using happ⟩⟩
  | step _ e y rest _ hs hr =>
    rcases hS.step fuel c st V e y seed hseed hend hinv hbel hV hpc hdefs hwf hb htok
        (hok _ _ hreach) hs with hf | ⟨o, ho, h⟩
    · exact Or.inl ⟨V, evsDone, e ++ rest, hpc, hdefs, hreach, .step _ e y rest _ hs hr, happ, hm,
        Or.inr hf⟩
    · refine Or.inr ⟨o, ho, ?_⟩
      rcases h with ⟨c', V', os', hos, hinv', habs, hag, hVb, hpc', hdefs', hwf', hle, -,
        htok', hseg, hm', hdeq⟩ | hst
      · have hfresh := hS.seedFresh fuel seed c st (hS.below_mono hseed hbel)
          (fun p hp => (hb.pc p hp).mono hseed) (hb.defs.mono hseed) hb.memo o ho
        have hsegr : o.2.segment.reverse = os'.reverse := by simp [hseg, stepInput]
        have hle' : st.next ≤ o.2.next := Nat.le_trans hseed hle
        refine Or.inl ⟨c', hos, V', evsDone ++ e, rest, hinv', hVb, hpc', hdefs', hwf',
          by rw [habs]; exact htok', ?_, by rw [habs]; exact hr,
          by rw [List.append_assoc]; exact happ, ?_, ?_⟩
        · rw [habs]
          simpa using ReflTransTrace.trans _ hreach (ReflTransTrace.step _ e y [] y hs (.refl y))
        · rw [hsegr]
          exact EvsMatch.append
            (EvsMatch.agree hag (fun o ho => (hob o ho).mono hseed) hm) hm'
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
  rcases exploreWith_covers_obls hS.endsAllowed hj
      (stepClosedObls_tracks hS r₀ rEnd evsT hok) ⟨hstart, hq⟩ hc with
    ⟨en, hen, c, ⟨hp, -⟩, he, hf⟩ | ⟨en, -, l, -, c, ⟨hp, -⟩, hwhy⟩ |
      ⟨c, st, os, ⟨hp, hq'⟩, ⟨hb, -⟩, i, hi, hpre⟩
  · exact Or.inl ⟨en, hen, c, hp, he, hf⟩
  · exfalso
    obtain ⟨V, -, -, -, -, hpc, -⟩ := hp
    rcases hwhy with hend | ⟨before, hinf⟩
    · exact hS.endsAllowed.not_infeasible c l hend
    · exact infeasibleStatus_sound hinf (holds := DenTrue M V) (denTrue_not_false (M := M) (σ := V))
        hpc
  · exact Or.inr ⟨c, st, os, hp, hb, hq'.1, hq'.2, i, hi, hpre⟩

/-- At a finished configuration, the tracking property is at the end of the reference run: the
    configuration stands for `rEnd`, and the obligations match all of the run's events. -/
theorem tracks_finished {S : RefSim scfg sh M R refStep} (hS : S.Sound) {r₀ rEnd : R}
    {evsT : Trace Expression} {c : C} {st : PathState} {os : List Obl}
    (h : S.Tracks r₀ rEnd evsT c st os) (hf : sh.ended c = some .finished) :
    ∃ V, S.absV V c = rEnd ∧ PCTrue M V st.pc ∧ DefsTrue M V st.defs ∧
      ReflTransTrace refStep r₀ evsT rEnd ∧ EvsMatch M V os evsT := by
  obtain ⟨V, evsDone, evsRest, -, -, hpc, hdefs, -, -, hreach, hrest, happ, hm, -⟩ := h
  cases hrest with
  | refl =>
    simp only [List.append_nil] at happ
    subst happ
    exact ⟨V, rfl, hpc, hdefs, hreach, hm⟩
  | step _ _ _ _ _ hs _ => exact absurd hs (hS.finished_final V c hf _ _)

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
      ∃ V, ObMatches M V o ev := by
  rcases tracks_cover hS r₀ rEnd evsT hok hj hstart hq hc with
    ⟨en, -, c, hp, -, hf⟩ | ⟨c, st, os, -, hb, -, -, i, -, hpre⟩
  · obtain ⟨V, -, -, -, -, hm⟩ := tracks_finished hS hp hf
    obtain ⟨o, ho, hmo⟩ := evsMatch_last hev hm htr
    exact ⟨en.node, o, ho, V, hmo⟩
  · obtain ⟨V, evsDone, evsRest, -, -, -, hrest, happ, hm, hend⟩ := hb
    -- The run's rest is empty: a failing assumption at its start would come before `ev`.
    have hnil : evsRest = [] := by
      rcases hend with ⟨-, hd⟩ | hfail
      · rw [hd] at happ; simpa using happ
      · cases hrest with
        | refl => rfl
        | step _ e y rest _ hs _ =>
          obtain ⟨a, rfl, ha⟩ := hS.assumeFails_step V c hfail hs
          exfalso
          rw [htr] at happ
          have hmem : Event.assume a ∈ evs0 ++ [ev] := by
            rw [← happ]; simp
          rcases List.mem_append.1 hmem with h | h
          · exact ha (hA a h)
          · exact hev a (List.mem_singleton.1 h).symm
    rw [hnil, List.append_nil] at happ
    obtain ⟨o, ho, hmo⟩ := evsMatch_last hev hm (happ.trans htr)
    exact ⟨i, o, hpre.subset ho, V, hmo⟩

end RefSim

end -- public section

end Core.SymExec
