/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsFrameOK
import Strata.Util.ListUtilsProps
import all Init.Data.String.TakeDrop
import Init.Data.String.Lemmas.Pattern.TakeDrop.String
import all Strata.Languages.Cortex.Semantics
import all Strata.Languages.Cortex.SafeRefsProps
import all Strata.Languages.Cortex.Module
import all Strata.Languages.Cortex.LangDef
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicit
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitProps
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitSim
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitNew
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsProc
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsRel
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsStep
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsEvents
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsCall
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsEntry
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsCallSim
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsAbstract
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsCmd
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsFrame
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsSteps
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsBody
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsFrameOK

/-! # Bodies of the input simulated by the output's

A run of a body of a procedure of the input from an entry state is simulated by a run of its
lowering from a related entry state: the output runs the entry block of the lowered body to the
input's entry, and then simulates the input's steps (`CfgGoal`).

## Key results

- `trace_sim`: the runs of a frame of the input are simulated, by mutual induction.
- `procFrame_ok`, `body_returned`, `body_raised`.
-/

namespace Cortex.HeapExplicit

open Imperative Lambda Cortex.Sem

public section

/-- The checks of a normal return of a procedure of the input name no variable with the prefix
`$heap`. -/
theorem exitChecks_chk {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {p : Procedure}
    (hp : p ∈ Γ.procedures) :
    ∀ c ∈ exitChecks (Program.unordered Γ).ctx p, ChkCmd Γ (.cmd c) := by
  intro c hc
  simp only [exitChecks, List.mem_flatMap, List.mem_map] at hc
  obtain ⟨⟨x, t⟩, hxt, c₀, hc₀, rfl⟩ := hc
  have h := checkVar_chk (run_predOff hrun) (vars := constrainedVars (Program.unordered Γ).ctx
    (p.inputs ++ p.outputs) p.body) (assert := true) (md := p.md)
    (run_paramsReserved hrun hp _ (List.mem_append_right _ hxt)) c₀ hc₀
  split
  · refine guardCheck_chk (run_sfNamesPlain hrun) ?_ (Bool.eq_false_iff.2 fun h => ?_) h <;>
      unfold String.isPrefixOf at * <;> rw [String.startsWith_string_iff] at * <;>
      simp [pfx, Core.CoreIdent.oldStr] at *
  · exact h

/-- The names of a body of a procedure of the input have no prefix `$heap`. -/
theorem run_bodyNames {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {p : Procedure}
    (hp : p ∈ Γ.procedures) {b : Body} (hb : p.body = some b) :
    ∀ x ∈ b.used ++ b.declared ++ b.handlers.map (·.binder), ¬ pfx.isPrefixOf x.name := by
  intro x hx
  refine run_names_off hrun _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨p, hp, ?_⟩)))
  simp only [procVarNames, hb, Option.map_some, Option.getD_some, List.mem_append, List.mem_map]
  exact .inl (.inr ⟨x, by simpa [or_assoc] using hx, rfl⟩)

/-- The frame of a body of a procedure of the input and the frame of its lowering satisfy
`FrameOK` for the types the body declares. -/
theorem procFrame_ok {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {p p' : Procedure}
    (hp : p ∈ Γ.procedures) (hl : LoweredProc Γ p p') {b b' : Body} (hb : p.body = some b)
    (hb' : p'.body = some b')
    (hlow : lowerBody Γ (entryRefInputs Γ p) (refParams Γ p) b = .ok b') (hin : HeapInputOK Γ) :
    FrameOK Γ Γ' (entryRefInputs Γ p) (refParams Γ p) (declAnn Γ p b)
      (procFrame (Program.unordered Γ).ctx p b) (procFrame (Program.unordered Γ').ctx p' b') := by
  refine frameOK_of hrun hp hb rfl hlow hl.throws ?_ ?_ (fun c hc => exitChecks_chk hrun hp c hc)
    (run_bodyNames hrun hp hb) (fun _ _ h => h) hin
  · exact procVars_lowered hrun hl.inputs hl.outputs hb hb' hlow
  · exact exitChecks_lowered hrun hl.inputs hl.outputs hl.md hb hb' hlow hp

/-- A run of a body of a procedure of the input from an entry state, simulated in the body's
frame (`CfgGoal`), is simulated by a run of the lowered body from a related entry state, which
runs the lowered body's entry block first. -/
theorem body_core {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {f : Fac}
    (hwf : WellFormedSemanticEval (P := Core.Expression) f)
    (hm : HeapApiModel (Program.unordered Γ).ctx f) (hin : HeapInputOK Γ) {p p' : Procedure}
    (hp : p ∈ Γ.procedures)
    (hl : LoweredProc Γ p p') {b : Body} (hb : p.body = some b) {s₀ s₀' : CState}
    (he : EntryRel Γ f p s₀ s₀') {evs : Trace Core.Expression} {c₂ : CConfig}
    (ih : CfgGoal Γ Γ' f
      (.atBlock ((procFrame (Program.unordered Γ).ctx p b).cfg (Program.unordered Γ).ctx)
        b.cfg.entry s₀) evs c₂) :
    ∃ b', p'.body = some b' ∧ ∃ c₂' evs',
      ReflTransTrace (StepCortex (Program.unordered Γ').ctx (EvalIRCmd (Program.unordered Γ').ctx))
        (.atBlock ((procFrame (Program.unordered Γ').ctx p' b').cfg (Program.unordered Γ').ctx)
          b'.cfg.entry s₀')
        evs' c₂' ∧
      HTrace evs evs' ∧
      CfgRel Γ Γ' f (refParams Γ p) (declAnn Γ p b) (procFrame (Program.unordered Γ).ctx p b)
        (procFrame (Program.unordered Γ').ctx p' b') c₂ c₂' := by
  obtain ⟨b', hb', hlow⟩ := hl.bodySome b hb
  have hok := procFrame_ok hrun hp hl hb hb' hlow hin
  have hf : s₀.env.factory = f := he.safe.1
  have hf' : s₀'.env.factory = f := he.factory.trans hf
  have hpo := run_paramsOff hrun hp
  have hnames := run_bodyNames hrun hp hb
  have hvars : ∀ q ∈ bodyTemps Γ b,
      (procFrame (Program.unordered Γ').ctx p' b').vars.lookup q.1 = none := by
    intro q hq
    simp only [procFrame, procVars, hb']
    rw [lookup_filter_key (fun x => !(p'.outputs.map (·.1.name)).contains x),
      lowered_temps_none hrun hlow (ps := p'.inputs ++ p'.outputs)
      (fun xt hxt => ?_) (fun lb hlb x t e md hc => hnames x ?_) q hq]
    · split <;> rfl
    · rw [hl.inputs, hl.outputs] at hxt
      rcases List.mem_append.mp hxt with h | h
      · exact hpo.1 _ (List.mem_map_of_mem (f := Prod.fst) (a := xt) h)
      · exact hpo.2.1 _ (List.mem_map_of_mem (f := Prod.fst) (a := xt) h)
    · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨lb, hlb, List.mem_flatMap.mpr ⟨_, hc, by simp [IRCmd.declared]⟩⟩))
  have hrefs : ∀ x ∈ entryRefInputs Γ p, hasSafeT x.2 = true ∧ ∃ v, s₀'.env.store x.1 = some v ∧
      IsOfTy f v x.2 ∧ SafeRef f s₀.heap v := by
    intro x hx
    simp only [entryRefInputs] at hx
    split at hx
    · obtain ⟨⟨x', ty⟩, hxt, hx⟩ := List.mem_filterMap.mp hx
      obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hx
      obtain ⟨he₁, hst⟩ := safeMono?_some ht
      have hxi : x' ∈ p.inputs.map Prod.fst := List.mem_map_of_mem (f := Prod.fst) hxt
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (he.inputs x' hxi)
      have hd := run_declAnn_params hrun hp hb (x', ty)
        (List.mem_append_left _ (List.mem_append_left _ hxt))
      rw [he₁] at hd
      exact ⟨hst, v, (he.offHeap x' (hpo.1 x' hxi)).trans hv, he.typed b hb x' v t hv hd,
        he.safe.2.1 x' v hv⟩
    · cases hx
  rcases s₀' with ⟨⟨σ', f₀⟩, hpv, e', T'⟩
  rcases s₀ with ⟨⟨σ₀, f₁⟩, h₀, e₀, T⟩
  obtain ⟨he₀, he'⟩ := he.exn
  simp only at hf hf' he₀ he'
  subst hf hf' he₀ he'
  obtain ⟨σ₁, evs₁, htr₁, ht₁, htemps, hkeep⟩ := entry_runs hrun hwf hm
    (fr' := procFrame (Program.unordered Γ').ctx p' b') (hp := hpv)
    hlow hvars he.heap
    he.heapTy (fun q hq => he.fresh (ident q.1) (bodyTemps_pfx q hq).1 (bodyTemps_pfx q hq).2)
    hrefs fun x hx => by
      simp only [entryRefInputs] at hx
      split at hx
      · obtain ⟨⟨x', ty⟩, hxt, hx⟩ := List.mem_filterMap.mp hx
        obtain ⟨t, -, rfl⟩ := Option.map_eq_some_iff.mp hx
        exact run_inputs_ne_old hrun hp (List.mem_map_of_mem (f := Prod.fst) hxt)
      · cases hx
  have hne : ∀ y : Core.Expression.Ident, (¬ pfx.isPrefixOf y.name ∨ y = ident heapVar) →
      ∀ q ∈ bodyTemps Γ b, y ≠ ident q.1 := by
    intro y hy q hq hyq
    rcases hy with hy | rfl
    · exact hy (hyq ▸ (bodyTemps_pfx q hq).1)
    · exact (bodyTemps_pfx q hq).2 hyq.symm
  have hs : SRel Γ f₀ (declAnn Γ p b) (bodyTemps Γ b) (bodyRefVars Γ (refParams Γ p) b)
      ⟨⟨σ₀, f₀⟩, h₀, none, T⟩ ⟨⟨σ₁, f₀⟩, hpv, none, T'⟩ := by
    refine ⟨⟨rfl, fun y hy => (hkeep y (hne y (.inl hy))).trans (he.offHeap y hy),
      (hkeep _ (hne _ (.inr rfl))).trans he.heap, fun q hq => ?_, rfl, he.outHeap, he.outAlloc,
        he.times⟩,
      he.safe, he.heapTy, he.refs b hb, he.typed b hb, he.noHeap, he.constrained,
      he.finite⟩
    obtain ⟨u, hu, hut⟩ := htemps q hq
    refine ⟨u, hu, ?_⟩
    rw [temp_erase hrun hq]; exact hut
  obtain ⟨c₂', evs₂, htr₂, ht₂, hc₂⟩ := ih _ _ _ _ _ hok
    (.atBlock ((procFrame (Program.unordered Γ').ctx p' b').cfg (Program.unordered Γ').ctx) b.cfg.entry
      ⟨⟨σ₁, f₀⟩, hpv, none, T'⟩)
    ⟨rfl, rfl, rfl, hs, rfl⟩
  exact ⟨b', hb', c₂', evs₁ ++ evs₂, .trans _ htr₁ htr₂, HTrace.pre ht₁ ht₂, hc₂⟩

/-- A run of a body of the input to a normal return is simulated (`BodyGoal`). -/
theorem body_returned {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {f : Fac}
    (hwf : WellFormedSemanticEval (P := Core.Expression) f)
    (hm : HeapApiModel (Program.unordered Γ).ctx f) (hin : HeapInputOK Γ) {p : Procedure}
    {b : Body} {s₀ sE : CState} {evs : Trace Core.Expression} (hb : p.body = some b)
    (htr : ReflTransTrace (StepCortex (Program.unordered Γ).ctx (EvalIRCmd (Program.unordered Γ).ctx))
      (.atBlock ((procFrame (Program.unordered Γ).ctx p b).cfg (Program.unordered Γ).ctx)
        b.cfg.entry s₀) evs (.returned sE))
    (ih : CfgGoal Γ Γ' f
      (.atBlock ((procFrame (Program.unordered Γ).ctx p b).cfg (Program.unordered Γ).ctx)
        b.cfg.entry s₀) evs (.returned sE)) :
    BodyGoal Γ Γ' f p s₀ evs (.returned sE) := by
  intro p' s₀' hp hl he
  obtain ⟨b', hb', c₂', evs', htr', ht, hc⟩ := body_core hrun hwf hm hin hp hl hb he ih
  cases c₂' <;> simp only [CfgRel] at hc
  exact ⟨evs', _, .returned hb' htr', ht, b, hb, hc.1,
    (trace_safe hm htr he.safe he.exn.1).2.2⟩

/-- A run of a body of the input to an exception is simulated (`BodyGoal`). -/
theorem body_raised {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {f : Fac}
    (hwf : WellFormedSemanticEval (P := Core.Expression) f)
    (hm : HeapApiModel (Program.unordered Γ).ctx f) (hin : HeapInputOK Γ) {p : Procedure}
    {b : Body} {s₀ sE : CState} {v : SemValue} {evs : Trace Core.Expression} (hb : p.body = some b)
    (htr : ReflTransTrace (StepCortex (Program.unordered Γ).ctx (EvalIRCmd (Program.unordered Γ).ctx))
      (.atBlock ((procFrame (Program.unordered Γ).ctx p b).cfg (Program.unordered Γ).ctx)
        b.cfg.entry s₀) evs (.raised sE v))
    (ih : CfgGoal Γ Γ' f
      (.atBlock ((procFrame (Program.unordered Γ).ctx p b).cfg (Program.unordered Γ).ctx)
        b.cfg.entry s₀) evs (.raised sE v)) :
    BodyGoal Γ Γ' f p s₀ evs (.raised sE v) := by
  intro p' s₀' hp hl he
  obtain ⟨b', hb', c₂', evs', htr', ht, hc⟩ := body_core hrun hwf hm hin hp hl hb he ih
  cases c₂' <;> simp only [CfgRel] at hc
  obtain ⟨rfl, hs, hsv⟩ := hc
  exact ⟨evs', _, .raised hb' htr', ht, rfl, b, hb, hs, hsv,
    (trace_safe hm htr he.safe he.exn.1).2.2⟩

/-- A command that is no call has nothing to simulate as a call (`CmdGoal`). -/
theorem cmdGoal_noncall {Γ Γ' : UnorderedProgram} {f : Fac} {s s₁ : CState} {c : IRCmd}
    {evs : Trace Core.Expression}
    (h : ∀ lhs n args md, c ≠ .call lhs n args md)
    (h' : ∀ lhs o m args md, c ≠ .virtualCall lhs o m args md) : CmdGoal Γ Γ' f s c s₁ evs := by
  rintro (⟨_, _, _, _, hc⟩ | ⟨_, _, _, _, _, hc⟩)
  · exact absurd hc (h _ _ _ _)
  · exact absurd hc (h' _ _ _ _ _)

/-- **The runs of a frame of the input are simulated.** Every run of the input in a frame,
through blocks, calls and handlers, is simulated by a run of the output in the frame's lowering
(`CfgGoal`): by mutual induction over commands, calls and bodies. -/
theorem trace_sim {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {f : Fac}
    (hwf : WellFormedSemanticEval (P := Core.Expression) f)
    (hm : HeapApiModel (Program.unordered Γ).ctx f) (hrt : RefTagModel (Program.unordered Γ).ctx f)
    (hin : HeapInputOK Γ) {c c' : CConfig}
    {evs : Trace Core.Expression}
    (h : ReflTransTrace (StepCortex (Program.unordered Γ).ctx (EvalIRCmd (Program.unordered Γ).ctx))
      c evs c') : CfgGoal Γ Γ' f c evs c' := by
  refine EvalIRCmd.rec_1
    (motive_1 := fun s c s₁ evs _ => CmdGoal Γ Γ' f s c s₁ evs)
    (motive_2 := fun s lhs n args md s₁ evs _ => CallGoal Γ Γ' f s lhs n args md s₁ evs)
    (motive_3 := fun p s₀ evs r _ => BodyGoal Γ Γ' f p s₀ evs r)
    (motive_4 := fun c evs c' _ => CfgGoal Γ Γ' f c evs c')
    (motive_5 := fun c evs c' _ => CfgGoal Γ Γ' f c evs c')
    (motive_6 := fun c evs c' _ => CfgGoal Γ Γ' f c evs c')
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ h
  iterate 13
    · intros
      exact cmdGoal_noncall (fun _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)
  · exact fun _ ih => cmd_call ih
  · exact fun hv ht _ ih => cmd_vcall hrun hv ht ih
  · exact fun hfp habs hcf hss0 hnu _ hnd hrd hgb hrel hup ih =>
      callNormal_sim hrun hm hfp habs hcf hss0 hnu hnd hrd hgb hrel hup ih
  · exact fun hfp habs hcf hss0 hnu _ hnd hgb ih =>
      callRaised_sim hrun hm hfp habs hcf hss0 hnu hnd hgb ih
  · exact fun hfp habs hcf hss0 hhav hh't hgr hss1 hnd hrd hgb hrel hup =>
      callAbstract_sim hrun hm hfp habs hcf hss0 hhav hh't hgr hss1 hnd hrd hgb hrel hup
  · exact fun hb htr ih => body_returned hrun hwf hm hin hb htr ih
  · exact fun hb htr ih => body_raised hrun hwf hm hin hb htr ih
  · exact fun c => CfgGoal.refl c
  · exact fun _ _ _ _ _ _ _ ih ih' => ih.trans ih'
  · exact fun _ ih => ih
  · exact fun h hx hty hl hh hst ih => caught_goal hrun hwf hm hrt h hx hty hl hh hst ih
  · exact fun h hx hty hl hh hth ih => throws_goal hrun hwf hm hrt h hx hty hl hh hth ih
  · exact fun h hx hty hl hh hth ih => nothrows_goal hrun hwf hm hrt h hx hty hl hh hth ih
  · exact fun hp hi ha hn hpre hfl hy hst hw hu =>
      unwrapNull_goal hrun hp hi ha hn hpre hfl hy hst hw hu
  · exact fun hl => fetch_goal hrun hl
  · exact fun h ih => normal_goal hrun hwf hm hrt h rfl ih
  · exact fun hc => goto_goal hrun (b := true) hc
  · exact fun hc => goto_goal hrun (b := false) hc
  · exact nondet_goal true
  · exact nondet_goal false
  · exact finish_goal

end -- public section

end Cortex.HeapExplicit
