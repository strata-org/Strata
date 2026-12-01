/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.HeapExplicitCallsFrameOK
import Strata.Util.ListUtilsProps
import all Init.Data.String.TakeDrop
import Init.Data.String.Lemmas.Pattern.TakeDrop.String
import all Strata.Languages.Cortex.Semantics
import all Strata.Languages.Cortex.SafeRefsProps
import all Strata.Languages.Cortex.Module
import all Strata.Languages.Cortex.LangDef
import all Strata.Languages.Cortex.HeapExplicit
import all Strata.Languages.Cortex.HeapExplicitProps
import all Strata.Languages.Cortex.HeapExplicitSim
import all Strata.Languages.Cortex.HeapExplicitNew
import all Strata.Languages.Cortex.HeapExplicitCallsProc
import all Strata.Languages.Cortex.HeapExplicitCallsRel
import all Strata.Languages.Cortex.HeapExplicitCallsStep
import all Strata.Languages.Cortex.HeapExplicitCallsEvents
import all Strata.Languages.Cortex.HeapExplicitCallsCall
import all Strata.Languages.Cortex.HeapExplicitCallsEntry
import all Strata.Languages.Cortex.HeapExplicitCallsCallSim
import all Strata.Languages.Cortex.HeapExplicitCallsAbstract
import all Strata.Languages.Cortex.HeapExplicitCallsCmd
import all Strata.Languages.Cortex.HeapExplicitCallsFrame
import all Strata.Languages.Cortex.HeapExplicitCallsSteps
import all Strata.Languages.Cortex.HeapExplicitCallsBody
import all Strata.Languages.Cortex.HeapExplicitCallsFrameOK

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

/-- The postconditions the pass adds to a procedure are free. -/
theorem refEnsures_free (Γ : UnorderedProgram) (p : Procedure) :
    (refEnsures Γ p).filter (!·.free) = [] := by
  have h : ∀ (f : List Postcondition → String × Expr → Postcondition),
      (∀ acc lc, (f acc lc).free = true) → ∀ (cs : List (String × Expr)) acc,
      acc.filter (!·.free) = [] →
      (cs.foldl (fun acc lc => acc ++ [f acc lc]) acc).filter (!·.free) = [] := by
    intro f hf cs
    induction cs with
    | nil => exact fun _ h => h
    | cons c cs ih => intro acc ha; exact ih _ (by simp [List.filter_append, ha, hf])
  exact h _ (fun _ _ => rfl) _ [] rfl

/-- The checks of a normal return of a procedure of the input name no variable with the prefix
`$heap`. -/
theorem exitChecks_chk {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {p : Procedure}
    (hp : p ∈ Γ.procedures) :
    ∀ c ∈ exitChecks (Program.unordered Γ).ctx p, ChkCmd Γ (.cmd c) := by
  intro c hc
  simp only [exitChecks, List.mem_flatMap, List.mem_map] at hc
  obtain ⟨⟨x, t⟩, hxt, c₀, hc₀, rfl⟩ := hc
  have hx : ¬ pfx.isPrefixOf x.name :=
    (run_paramsOff hrun hp).2.1 x (List.mem_map_of_mem (f := Prod.fst) (a := (x, t)) hxt)
  have h := checkVar_chk (run_predOff hrun) (vars := constrainedVars (Program.unordered Γ).ctx
    (p.inputs ++ p.outputs) p.body) (assert := true) (md := p.md) hx c₀ hc₀
  split
  · refine guardCheck_chk ?_ h
    unfold String.isPrefixOf
    rw [String.startsWith_string_iff]
    simp [pfx]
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

/-- The frame of a body of a procedure of the input and the frame of its lowering, entered at
stores that agree off the heap's names, satisfy `FrameOK` for the types the body declares. -/
theorem procFrame_ok {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {p p' : Procedure}
    (hp : p ∈ Γ.procedures) (hl : LoweredProc Γ p p') {b b' : Body} (hb : p.body = some b)
    (hb' : p'.body = some b')
    (hlow : lowerBody Γ (entryRefInputs Γ p) (refParams Γ p) b = .ok b') {σ₀ σ₀' : Store}
    (hσ : OffHeap σ₀ σ₀') :
    FrameOK Γ Γ' (entryRefInputs Γ p) (refParams Γ p) (declAnn Γ p b)
      (procFrame (Program.unordered Γ).ctx p b σ₀) (procFrame (Program.unordered Γ').ctx p' b' σ₀') := by
  refine frameOK_of hrun hp hb rfl hlow hl.throws ?_ ?_ ?_ ?_ ?_ (fun c hc => exitChecks_chk hrun hp c hc)
    (run_bodyNames hrun hp hb) fun _ h => h
  · simp only [procFrame, hl.ensures, List.filter_append]
    split
    · simp
    · simp [refEnsures_free]
  · intro post hpost x hx
    have h := (run_contractOff hrun hp).2 post hpost x hx
    simp only [reservedName, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    exact ⟨by simpa using h.1, fun he => h.2 (by rw [he])⟩
  · intro x hx hxo
    simp only [procFrame, hl.inputs, hl.outputs]
    exact entryOld_agree hrun (run_paramsOff hrun hp).1 hσ hx hxo
  · exact procVars_lowered hrun hl.inputs hl.outputs hb hb' hlow
  · exact exitChecks_lowered hrun hl.inputs hl.outputs hl.md hb hb' hlow hp

/-- A run of a body of a procedure of the input from an entry state, simulated in the body's
frame (`CfgGoal`), is simulated by a run of the lowered body from a related entry state, which
runs the lowered body's entry block first. -/
theorem body_core {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {f : Fac}
    (hwf : WellFormedSemanticEval (P := Core.Expression) f)
    (hm : HeapApiModel (Program.unordered Γ).ctx f) {p p' : Procedure} (hp : p ∈ Γ.procedures)
    (hl : LoweredProc Γ p p') {b : Body} (hb : p.body = some b) {s₀ s₀' : CState}
    (he : EntryRel Γ f p s₀ s₀') {evs : List CEvent} {c₂ : CConfig}
    (ih : CfgGoal Γ Γ' f (.atBlock (procFrame (Program.unordered Γ).ctx p b s₀.env.store)
      b.cfg.entry s₀) evs c₂) :
    ∃ b', p'.body = some b' ∧ ∃ c₂' evs',
      ReflTransTrace (StepCortex (Program.unordered Γ').ctx (EvalIRCmd (Program.unordered Γ').ctx))
        (.atBlock (procFrame (Program.unordered Γ').ctx p' b' s₀'.env.store) b'.cfg.entry s₀')
        evs' c₂' ∧
      HTrace (evs.flatMap CEvent.erase) (evs'.flatMap CEvent.erase) ∧
      CfgRel Γ Γ' f (refParams Γ p) (declAnn Γ p b) (procFrame (Program.unordered Γ).ctx p b s₀.env.store)
        (procFrame (Program.unordered Γ').ctx p' b' s₀'.env.store) c₂ c₂' := by
  obtain ⟨b', hb', hlow⟩ := hl.bodySome b hb
  have hok := procFrame_ok hrun hp hl hb hb' hlow he.offHeap (σ₀' := s₀'.env.store)
  have hf : s₀.env.factory = f := he.safe.1
  have hf' : s₀'.env.factory = f := he.factory.trans hf
  have hpo := run_paramsOff hrun hp
  have hnames := run_bodyNames hrun hp hb
  have hvars : ∀ q ∈ bodyTemps Γ b,
      (procFrame (Program.unordered Γ').ctx p' b' s₀'.env.store).vars.lookup q.1 = none := by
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
  have hrefs : ∀ x ∈ entryRefInputs Γ p, ∃ v, s₀'.env.store x = some v ∧ IsOfTy f v refTy ∧
      SafeRef f s₀.heap v := by
    intro x hx
    simp only [entryRefInputs] at hx
    split at hx
    · have hxi : x ∈ p.inputs.map Prod.fst := by
        simp only [refInputs, List.mem_map, List.mem_filter] at hx ⊢
        obtain ⟨xt, ⟨hxt, -⟩, rfl⟩ := hx
        exact ⟨xt, hxt, rfl⟩
      have hxr : x.name ∈ bodyRefVars Γ (refParams Γ p) b := by
        simp only [refInputs, List.mem_map, List.mem_filter] at hx
        obtain ⟨⟨x', t⟩, ⟨hxt, hr⟩, rfl⟩ := hx
        refine List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨x', ?_, rfl⟩))
        simp only [refParams, List.mem_map, List.mem_filter]
        refine ⟨(x', t), ⟨List.mem_append_left _ hxt, ?_⟩, rfl⟩
        unfold isRefTy
        revert hr
        cases eraseTy Γ t with
        | forAll vs m => cases vs <;> simp
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (he.inputs x hxi)
      refine ⟨v, (he.offHeap x (hpo.1 x hxi)).trans hv, he.refs b hb x.name hxr v hv,
        he.safe.2.1 x v hv⟩
    · cases hx
  rcases s₀' with ⟨⟨σ', f₀⟩, hpv⟩
  rcases s₀ with ⟨⟨σ₀, f₁⟩, h₀⟩
  simp only at hf hf'
  subst hf hf'
  obtain ⟨σ₁, evs₁, htr₁, ht₁, htemps, hkeep⟩ := entry_runs hrun hwf hm
    (fr' := procFrame (Program.unordered Γ').ctx p' b' σ') (hp := hpv) hlow hvars he.heap
    he.heapTy (fun q hq => he.fresh (ident q.1) (bodyTemps_pfx q hq).1 (bodyTemps_pfx q hq).2)
    hrefs
  have hne : ∀ y : Core.Expression.Ident, (¬ pfx.isPrefixOf y.name ∨ y = ident heapVar) →
      ∀ q ∈ bodyTemps Γ b, y ≠ ident q.1 := by
    intro y hy q hq hyq
    rcases hy with hy | rfl
    · exact hy (hyq ▸ (bodyTemps_pfx q hq).1)
    · exact (bodyTemps_pfx q hq).2 hyq.symm
  have hs : SRel Γ f₀ (declAnn Γ p b) (bodyTemps Γ b) (bodyRefVars Γ (refParams Γ p) b)
      ⟨⟨σ₀, f₀⟩, h₀⟩ ⟨⟨σ₁, f₀⟩, hpv⟩ := by
    refine ⟨⟨rfl, fun y hy => (hkeep y (hne y (.inl hy))).trans (he.offHeap y hy),
      (hkeep _ (hne _ (.inr rfl))).trans he.heap, fun q hq => ?_, he.outHeap, he.outAlloc⟩,
      he.safe, he.heapTy, he.refs b hb, he.typed b hb, he.noHeap⟩
    obtain ⟨u, hu, hut⟩ := htemps q hq
    refine ⟨u, hu, ?_⟩
    rcases bodyTemps_cases hq with rfl | rfl
    · rw [run_eraseMono_refTy hrun]; exact hut
    · rw [run_eraseMono_heapTy hrun]; exact hut
  obtain ⟨c₂', evs₂, htr₂, ht₂, hc₂⟩ := ih _ _ _ _ _ hok
    (.atBlock (procFrame (Program.unordered Γ').ctx p' b' σ') b.cfg.entry ⟨⟨σ₁, f₀⟩, hpv⟩)
    ⟨rfl, rfl, rfl, hs⟩
  exact ⟨b', hb', c₂', evs₁ ++ evs₂, .trans _ htr₁ htr₂, HTrace.pre ht₁ ht₂, hc₂⟩

/-- A run of a body of the input to a normal return is simulated (`BodyGoal`). -/
theorem body_returned {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {f : Fac}
    (hwf : WellFormedSemanticEval (P := Core.Expression) f)
    (hm : HeapApiModel (Program.unordered Γ).ctx f) {p : Procedure} {b : Body} {s₀ sE : CState}
    {evs : List CEvent} (hb : p.body = some b)
    (htr : ReflTransTrace (StepCortex (Program.unordered Γ).ctx (EvalIRCmd (Program.unordered Γ).ctx))
      (.atBlock (procFrame (Program.unordered Γ).ctx p b s₀.env.store) b.cfg.entry s₀) evs
      (.returned sE))
    (ih : CfgGoal Γ Γ' f (.atBlock (procFrame (Program.unordered Γ).ctx p b s₀.env.store)
      b.cfg.entry s₀) evs (.returned sE)) :
    BodyGoal Γ Γ' f p s₀ evs (.returned sE) := by
  intro p' s₀' hp hl he
  obtain ⟨b', hb', c₂', evs', htr', ht, hc⟩ := body_core hrun hwf hm hp hl hb he ih
  cases c₂' <;> simp only [CfgRel] at hc
  exact ⟨evs', _, .returned hb' htr', ht, b, hb, hc,
    (trace_safe hm htr he.safe).2.1 _ rfl _ rfl⟩

/-- A run of a body of the input to an exception is simulated (`BodyGoal`). -/
theorem body_raised {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {f : Fac}
    (hwf : WellFormedSemanticEval (P := Core.Expression) f)
    (hm : HeapApiModel (Program.unordered Γ).ctx f) {p : Procedure} {b : Body} {s₀ sE : CState}
    {v : SemValue} {evs : List CEvent} (hb : p.body = some b)
    (htr : ReflTransTrace (StepCortex (Program.unordered Γ).ctx (EvalIRCmd (Program.unordered Γ).ctx))
      (.atBlock (procFrame (Program.unordered Γ).ctx p b s₀.env.store) b.cfg.entry s₀) evs
      (.raised sE v))
    (ih : CfgGoal Γ Γ' f (.atBlock (procFrame (Program.unordered Γ).ctx p b s₀.env.store)
      b.cfg.entry s₀) evs (.raised sE v)) :
    BodyGoal Γ Γ' f p s₀ evs (.raised sE v) := by
  intro p' s₀' hp hl he
  obtain ⟨b', hb', c₂', evs', htr', ht, hc⟩ := body_core hrun hwf hm hp hl hb he ih
  cases c₂' <;> simp only [CfgRel] at hc
  obtain ⟨rfl, hs, hsv⟩ := hc
  exact ⟨evs', _, .raised hb' htr', ht, rfl, b, hb, hs, hsv,
    (trace_safe hm htr he.safe).2.1 _ rfl _ rfl⟩

/-- A command that is no call has nothing to simulate as a call (`CmdGoal`). -/
theorem cmdGoal_noncall {Γ Γ' : UnorderedProgram} {f : Fac} {s s₁ : CState} {c : IRCmd}
    {o : COutcome} {evs : List CEvent}
    (h : ∀ lhs n args md, c ≠ .call lhs n args md)
    (h' : ∀ lhs o m args md, c ≠ .virtualCall lhs o m args md) : CmdGoal Γ Γ' f s c s₁ o evs := by
  rintro (⟨_, _, _, _, hc⟩ | ⟨_, _, _, _, _, hc⟩)
  · exact absurd hc (h _ _ _ _)
  · exact absurd hc (h' _ _ _ _ _)

/-- **The runs of a frame of the input are simulated.** Every run of the input in a frame,
through blocks, calls and handlers, is simulated by a run of the output in the frame's lowering
(`CfgGoal`): by mutual induction over commands, calls and bodies. -/
theorem trace_sim {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {f : Fac}
    (hwf : WellFormedSemanticEval (P := Core.Expression) f)
    (hm : HeapApiModel (Program.unordered Γ).ctx f) {c c' : CConfig} {evs : List CEvent}
    (h : ReflTransTrace (StepCortex (Program.unordered Γ).ctx (EvalIRCmd (Program.unordered Γ).ctx))
      c evs c') : CfgGoal Γ Γ' f c evs c' := by
  refine EvalIRCmd.rec_1
    (motive_1 := fun s c s₁ o evs _ => CmdGoal Γ Γ' f s c s₁ o evs)
    (motive_2 := fun s lhs n args md s₁ o evs _ => CallGoal Γ Γ' f s lhs n args md s₁ o evs)
    (motive_3 := fun p s₀ evs r _ => BodyGoal Γ Γ' f p s₀ evs r)
    (motive_4 := fun c evs c' _ => CfgGoal Γ Γ' f c evs c')
    (motive_5 := fun c evs c' _ => CfgGoal Γ Γ' f c evs c')
    (motive_6 := fun c evs c' _ => CfgGoal Γ Γ' f c evs c')
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  iterate 6
    · intros
      exact cmdGoal_noncall (fun _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)
  · exact fun _ ih => cmd_call ih
  · exact fun hv ht _ ih => cmd_vcall hrun hv ht ih
  · exact fun hfp habs hcf hss0 _ hnd hrd hrel hup hgb ih =>
      callNormal_sim hrun hm hfp habs hcf hss0 hnd hrd hrel hup hgb ih
  · exact fun hfp habs hcf hss0 _ hnd hgb hrd hrel hup ih =>
      callRaised_sim hrun hm hfp habs hcf hss0 hnd hgb hrd hrel hup ih
  · exact fun hfp habs hcf hss0 hhav hh't hwt hgr hss1 hcl hnd hrd hrel hup hgb =>
      callAbstract_sim hrun hm hfp habs hcf hss0 hhav hh't hwt hgr hss1 hcl hnd hrd hrel hup hgb
  · exact fun hb htr ih => body_returned hrun hwf hm hb htr ih
  · exact fun hb htr ih => body_raised hrun hwf hm hb htr ih
  · exact fun c => CfgGoal.refl c
  · exact fun _ _ _ _ _ _ _ ih ih' => ih.trans ih'
  · exact fun _ ih => ih
  · exact fun h hty hh ih => caught_goal hrun hwf hm h hty hh ih
  · exact fun h hty hh hth ih => throws_goal hrun hwf hm h hty hh hth ih
  · exact fun h hty hh hth ih => nothrows_goal hrun hwf hm h hty hh hth ih
  · exact close_goal
  · exact fun hl => fetch_goal hrun hl
  · exact fun h ih => normal_goal hrun hwf hm h ih
  · exact fun hc => goto_goal hrun (b := true) hc
  · exact fun hc => goto_goal hrun (b := false) hc
  · exact finish_goal hrun

end -- public section

end Cortex.HeapExplicit
