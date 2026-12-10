/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.HeapExplicitCallsRun
import Strata.Languages.Cortex.HeapProps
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
import all Strata.Languages.Cortex.HeapExplicitCallsRun

/-! # The entry frame of the simulation

The run of the body of the input's entry frame starts at a configuration related to the
output's start after the output's lowered entry block: the entry frame and its lowering satisfy
`FrameOK`, and the initial states are related. The runs of the input from an entry are simulated
by the output's runs from the lowered entry, the assertions of the entry's postconditions after
a normal return included.

## Key results

- `entry_start`, `frame_sim`.
-/

namespace Cortex.HeapExplicit

open Imperative Lambda Strata.Logic Cortex.Sem

public section

/-- A name with the prefix `$heap` has the list prefix of `$heap`. -/
theorem pfx_toList {s : String} (h : pfx.isPrefixOf s) : pfx.toList.isPrefixOf s.toList := by
  unfold String.isPrefixOf at h
  rw [String.startsWith_string_iff] at h
  exact List.isPrefixOf_iff_prefix.mpr h

/-- `$entryHeap` has no prefix `$heap`. -/
theorem entryHeapVar_off : ¬ pfx.isPrefixOf entryHeapVar.name := by
  intro h
  have hq1 := pfx_toList h
  simp [pfx, entryHeapVar, List.isPrefixOf] at hq1

/-- An identifier is determined by its name. -/
theorem ident_ext {x y : Core.Expression.Ident} (h : x.name = y.name) : x = y := by
  cases x; cases y; simp_all

/-- A variable to which the declared types of a body of `p` give a type is a parameter of `p` or
a global at a type that erases to it, or a variable the body declares. -/
theorem declAnn_cases {Γ : UnorderedProgram} {p : Procedure} {b : Body} {y : Core.Expression.Ident}
    {m : LMonoTy} (h : declAnn Γ p b y = some m) :
    (∃ xt ∈ p.inputs ++ p.outputs ++ Γ.globals, xt.1 = y ∧ (eraseTy Γ xt.2).toMonoType? = some m) ∨
      y ∈ b.declared := by
  simp only [declAnn, declTyOf, Option.bind_eq_some_iff] at h
  obtain ⟨t, ht, hm⟩ := h
  split at ht
  · rename_i xt hxt
    cases ht
    have hq2 := List.find?_some hxt
    simp only [beq_iff_eq] at hq2
    exact .inl ⟨xt, List.mem_of_find?_eq_some hxt, ident_ext hq2, hm⟩
  · refine .inr ?_
    have hmem := List.mem_of_mem_head? ht
    obtain ⟨lb, hlb, hc⟩ := List.mem_flatMap.mp hmem
    obtain ⟨c, hc, hct⟩ := List.mem_filterMap.mp hc
    split at hct
    · rename_i x t₀ _ _
      split at hct
      · rename_i hxy
        simp only [beq_iff_eq] at hxy
        refine List.mem_flatMap.mpr ⟨lb, hlb, List.mem_flatMap.mpr ⟨_, hc, ?_⟩⟩
        simp [IRCmd.declared, ident_ext hxy]
      · cases hct
    · cases hct

/-- The reference inputs of a procedure read in the context of a program are the program's. -/
theorem refInputs_ctx (Γ : UnorderedProgram) (p : Procedure) :
    refInputs (Program.unordered Γ).ctx p = refInputs Γ p := by
  simp only [refInputs, ctx_eraseTy]

/-- The initial store of a run of the input from an entry frame whose body is the body of `p`
holds values of the types the body declares. -/
theorem initial_typed {Γ : UnorderedProgram} {params : Core.Logic.InitEnvWFParams} {st : Frame}
    {ρ : Imperative.Env Core.Expression} (hwf : CortexInitEnvWF (Program.unordered Γ).ctx params st ρ)
    {p : Procedure} (hp : p ∈ Γ.procedures) (hb : p.body = some st.body) :
    TypedStore ρ.factory (declAnn Γ p st.body) ρ.store := by
  intro y v m hv hm
  rcases declAnn_cases hm with ⟨xt, hxt, rfl, hxm⟩ | hy
  · rw [← ctx_eraseTy] at hxm
    rcases List.mem_append.mp hxt with h | h
    · exact valueOfTy_mono (hwf.paramsTyped p hp hb xt h v hv) hxm
    · exact valueOfTy_mono (hwf.globalsTyped xt h v hv) hxm
  · simp [hwf.entryDeclaredUndefined y hy] at hv

/-- The run of the body of the input's entry frame starts related to the run of the body of the
lowered frame, after the output's lowered entry block: the frames satisfy `FrameOK`, and the
initial configurations are related. -/
theorem entry_start {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ')
    {params : Core.Logic.InitEnvWFParams} {st st' : Frame} (hst : lowerFrame Γ st = some st')
    (hfr : FramePre Γ st) {ρ₀ ρ₀' : Imperative.Env Core.Expression} (hρ : heapRinSafe Γ ρ₀ ρ₀')
    (hwf : CortexInitEnvWF (Program.unordered Γ).ctx (params.extend [pfx]) st ρ₀)
    (hin : HeapInputOK Γ) :
    ∃ refIns refPars ann fr' c₀' evs₀,
      FrameOK Γ Γ' refIns refPars ann
        (st.toFr (Program.unordered Γ).ctx) fr' ∧
      ReflTransTrace (StepCortex (Program.unordered Γ').ctx (EvalIRCmd (Program.unordered Γ').ctx))
        (st'.entryCfg (Program.unordered Γ').ctx ρ₀') evs₀ c₀' ∧
      HTrace [] evs₀ ∧
      CfgRel Γ Γ' ρ₀.factory refPars ann
        (st.toFr (Program.unordered Γ).ctx) fr' (st.entryCfg (Program.unordered Γ).ctx ρ₀)
        c₀' := by
  -- the lowered body
  obtain ⟨b', hlow, rfl⟩ : ∃ b', lowerBody Γ (frameRefInputs Γ st) (frameRefParams Γ st) st.body =
      .ok b' ∧ st' = { st with body := b' } := by
    simp only [lowerFrame, Option.map_eq_some_iff] at hst
    obtain ⟨b', hb', rfl⟩ := hst
    cases h : lowerBody Γ (frameRefInputs Γ st) (frameRefParams Γ st) st.body with
    | error => simp [h, Except.toOption] at hb'
    | ok b'' => simp only [h, Except.toOption, Option.some.injEq] at hb'; exact ⟨b'', rfl, hb' ▸ rfl⟩
  -- the procedure of the frame's body
  obtain ⟨p, hp, hb, hrp, hri⟩ : ∃ p ∈ Γ.procedures, p.body = some st.body ∧
      (∀ y ∈ bodyRefVars Γ (frameRefParams Γ st) st.body,
        y ∈ bodyRefVars Γ (refParams Γ p) st.body) ∧
      ∀ x ∈ frameRefInputs Γ st, (∃ v, ρ₀.store x = some v ∧ IsOfTy ρ₀.factory v refTy) ∧
        x ∈ st.inputs := by
    cases hfp : frameProc Γ st with
    | some p₀ =>
      have hd := List.find?_some hfp
      simp only [decide_eq_true_eq] at hd
      have hp₀ := List.mem_of_find?_eq_some hfp
      refine ⟨p₀, hp₀, hd.1, fun y hy => by simpa [frameRefParams, hfp] using hy, fun x hx => ?_⟩
      simp only [frameRefInputs, hfp, Option.map_some, Option.getD_some] at hx
      refine ⟨hwf.entryRefsBound p₀ hp₀ hd.1 hd.2 x (by rwa [refInputs_ctx]), ?_⟩
      rw [← hd.2]
      simp only [refInputs, List.mem_map, List.mem_filter] at hx ⊢
      obtain ⟨xt, ⟨hxt, -⟩, rfl⟩ := hx
      exact ⟨xt, hxt, rfl⟩
    | none =>
      obtain ⟨-, p, hp, hb⟩ := hfr
      refine ⟨p, hp, hb, fun y hy => ?_, fun x hx => ?_⟩
      · simp only [frameRefParams, hfp, Option.map_none, Option.getD_none, bodyRefVars,
          List.map_nil, List.nil_append] at hy
        rw [bodyRefVars, List.append_assoc]; exact List.mem_append_right _ hy
      · simp [frameRefInputs, hfp] at hx
  have hfresh₀ := hfr.1
  have hoff : ∀ x ∈ st.body.used ++ st.body.declared ++ st.body.handlers.map (·.binder),
      ¬ pfx.isPrefixOf x.name := fun x hx => hfresh₀ x (List.mem_append_left _
        (List.mem_append_left _ hx))
  have hinOff : NamesOff st.inputs := fun x hx => hfresh₀ x (List.mem_append_left _
    (List.mem_append_right _ hx))
  -- the initial environments
  obtain ⟨⟨hf', hσ'⟩, hsafe, hcl⟩ := hρ
  rcases ρ₀' with ⟨σ', f'⟩
  simp only at hf' hσ'
  subst hf' hσ'
  rcases ρ₀ with ⟨σ₀, f⟩
  have hH := entryHeap_spec hwf
  simp only at hH hsafe hcl
  generalize hHdef : entryHeap f σ₀ = H at hH hsafe hcl
  have hne : ∀ x : Core.Expression.Ident, ¬ pfx.isPrefixOf x.name → x ≠ ident heapVar :=
    fun x hx he => hx (he ▸ pfx_heapVar)
  have hOff : OffHeap σ₀ (σ₀.update (ident heapVar) H) := fun x hx => by
    simp [SemanticStore.update, hne x hx]
  have hss : StoreSafe f H σ₀ := fun x v hv => by
    by_cases hx : x = entryHeapVar
    · subst hx
      have hq3 : H = v := by simp [← hHdef, entryHeap, hv]
      exact safeRef_of_isOfTy (hq3 ▸ hH.1) (by decide) (by decide) (by decide)
    · exact hsafe x v hx hv
  have hnoHeap : ∀ y : Core.Expression.Ident, pfx.isPrefixOf y.name → σ₀ y = none := by
    intro y hy
    cases hv : σ₀ y with
    | none => rfl
    | some v =>
      have hyn : y ≠ entryHeapVar := fun he => entryHeapVar_off (he ▸ hy)
      exact absurd (pfx_toList hy) (hwf.reservedFresh y hyn (by simp [hv]) pfx (.head _))
  -- the frames
  have hok := frameOK_of hrun hp hb (refIns := frameRefInputs Γ st) (refPars := frameRefParams Γ st)
    (fr := st.toFr (Program.unordered Γ).ctx)
    (fr' := ({ st with body := b' } : Frame).toFr (Program.unordered Γ').ctx)
    rfl hlow rfl (constrainedVars_lowered hrun [] hlow) rfl nofun hoff hrp hin
  -- the entry block of the output
  have hvars : ∀ q ∈ bodyTemps Γ st.body,
      (constrainedVars (Program.unordered Γ').ctx [] (some b')).lookup q.1 = none :=
    lowered_temps_none hrun hlow nofun fun lb hlb x t e md hc => hoff x (List.mem_append_left _
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨lb, hlb, List.mem_flatMap.mpr
        ⟨_, hc, by simp [IRCmd.declared]⟩⟩)))
  obtain ⟨σ₁, evs₁, htr₁, ht₁, htemps, hkeep⟩ := entry_runs hrun hwf.toWellFormedSemanticEval
    hwf.heapApi (fr' := ({ st with body := b' } : Frame).toFr (Program.unordered Γ').ctx)
    (σ := σ₀.update (ident heapVar) H) (hp := H) hlow hvars (by simp [SemanticStore.update]) hH.1
    (fun q hq => by
      simp only [SemanticStore.update, (bodyTemps_pfx q hq).2, ↓reduceIte]
      exact hnoHeap _ (bodyTemps_pfx q hq).1)
    (fun x hx => by
      obtain ⟨⟨v, hv, hvt⟩, hxi⟩ := hri x hx
      exact ⟨v, (hOff x (hinOff x hxi)).trans hv, hvt, hss x v hv⟩)
  have hEH : entryHeap f (σ₀.update (ident heapVar) H) = H := by
    rw [← hHdef]
    simp [entryHeap, SemanticStore.update, hne _ entryHeapVar_off]
  have hnt : ∀ y : Core.Expression.Ident, (¬ pfx.isPrefixOf y.name ∨ y = ident heapVar) →
      ∀ q ∈ bodyTemps Γ st.body, y ≠ ident q.1 := by
    intro y hy q hq hyq
    rcases hy with hy | rfl
    · exact hy (hyq ▸ (bodyTemps_pfx q hq).1)
    · exact (bodyTemps_pfx q hq).2 hyq.symm
  have hs : SRel Γ f (declAnn Γ p st.body) (bodyTemps Γ st.body)
      (bodyRefVars Γ (frameRefParams Γ st) st.body) ⟨⟨σ₀, f⟩, H, none⟩ ⟨⟨σ₁, f⟩, H, none⟩ := by
    refine ⟨⟨rfl, fun y hy => (hkeep y (hnt y (.inl hy))).trans (hOff y hy),
      (hkeep _ (hnt _ (.inr rfl))).trans (by simp [SemanticStore.update]), fun q hq => ?_, rfl,
      hH, fun _ _ => Iff.rfl⟩, ⟨rfl, hss.composite, hcl⟩, hH.1,
      fun y hy v hv => TypedStore.refs hrun hp hb (initial_typed hwf hp hb) y (hrp y hy) v hv,
      initial_typed hwf hp hb, hnoHeap⟩
    obtain ⟨u, hu, hut⟩ := htemps q hq
    refine ⟨u, hu, ?_⟩
    rcases bodyTemps_cases hq with rfl | rfl
    · rw [run_eraseMono_refTy hrun]; exact hut
    · rw [run_eraseMono_heapTy hrun]; exact hut
  refine ⟨_, _, _, _, CConfig.atBlock ((({ st with body := b' } : Frame).toFr
      (Program.unordered Γ').ctx).cfg (Program.unordered Γ').ctx) st.body.cfg.entry
      ⟨⟨σ₁, f⟩, H, none⟩,
      evs₁, hok, ?_, ht₁, ?_⟩
  · show ReflTransTrace _ (CConfig.atBlock _ b'.cfg.entry
      ⟨⟨σ₀.update (ident heapVar) H, f⟩, entryHeap f (σ₀.update (ident heapVar) H), none⟩) _ _
    rw [hEH]
    exact htr₁
  · show CfgRel Γ Γ' f _ _ _ _ (CConfig.atBlock _ st.body.cfg.entry
      ⟨⟨σ₀, f⟩, entryHeap f σ₀, none⟩) _
    rw [hHdef]
    exact ⟨rfl, rfl, rfl, hs, rfl⟩

/-- The runs of the input from an entry are simulated by the output's runs from the lowered
entry: every prefix by a prefix with a related trace and a related configuration, the
assertions of the entry's postconditions after a normal return included. -/
theorem frame_sim {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ')
    {params : Core.Logic.InitEnvWFParams} {st st' : Entry} (hst : lowerEntry Γ st = some st')
    (hfr : EntryPre Γ st) {ρ₀ ρ₀' : Imperative.Env Core.Expression} (hρ : heapRinSafe Γ ρ₀ ρ₀')
    (hwf : CortexInitEnvWF (Program.unordered Γ).ctx (params.extend [pfx]) st.frame ρ₀)
    (hin : HeapInputOK Γ) {cfg : ProcConfig} {trace : Trace Core.Expression}
    (htr : (EventLang.cortex (.unordered Γ)).traceStar
      ((EventLang.cortex (.unordered Γ)).stmtCfg st ρ₀) trace cfg) :
    ∃ refPars ann fr fr' cfg' trace',
      (EventLang.cortex (.unordered Γ')).traceStar
        ((EventLang.cortex (.unordered Γ')).stmtCfg st' ρ₀') trace' cfg' ∧
      heapTraceRel trace trace' ∧ ProcRel Γ Γ' ρ₀.factory refPars ann fr fr' cfg cfg' := by
  obtain ⟨fl, hlf, rfl⟩ := lowerEntry_eq hst
  obtain ⟨refIns, refPars, ann, fr', c₀', evs₀, hok, htr₀, ht₀, hc₀⟩ :=
    entry_start hrun hlf hfr.frame hρ hwf hin
  obtain ⟨b', -, rfl⟩ : ∃ b', lowerBody Γ (frameRefInputs Γ st.frame) (frameRefParams Γ st.frame)
      st.frame.body = .ok b' ∧ fl = { st.frame with body := b' } := by
    simp only [lowerFrame, Option.map_eq_some_iff] at hlf
    obtain ⟨b', hb', rfl⟩ := hlf
    cases h : lowerBody Γ (frameRefInputs Γ st.frame) (frameRefParams Γ st.frame) st.frame.body with
    | error => simp [h, Except.toOption] at hb'
    | ok b'' => simp only [h, Except.toOption, Option.some.injEq] at hb'; exact ⟨b'', rfl, hb' ▸ rfl⟩
  rcases StepProc.run_cases htr with ⟨c, rfl, hb⟩ | ⟨s, evs₁, rfl, hb, rfl⟩
  · obtain ⟨c₂', evs₂, htr₂, ht₂, hc₂⟩ :=
      trace_sim hrun hwf.toWellFormedSemanticEval hwf.heapApi hin hb _ _ _ _ _ hok c₀' hc₀
    exact ⟨refPars, ann, _, fr', _, evs₀ ++ evs₂, StepProc.run_running (.trans _ htr₀ htr₂),
      heapTraceRel_of_HTrace (HTrace.pre ht₀ ht₂), hc₂⟩
  · obtain ⟨c₂', evs₂, htr₂, ht₂, hc₂⟩ :=
      trace_sim hrun hwf.toWellFormedSemanticEval hwf.heapApi hin hb _ _ _ _ _ hok c₀' hc₀
    cases c₂' <;> simp only [CfgRel] at hc₂
    rename_i s'
    have hins : NamesOff st.frame.inputs := fun x hx => hfr.1.1 x (List.mem_append_left _
      (List.mem_append_right _ hx))
    have hσ₀ : OffHeap ρ₀.store ρ₀'.store := fun x hx => by
      have hne : x ≠ ident heapVar := fun he => hx (he ▸ pfx_heapVar)
      simp [hρ.1.2, SemanticStore.update, hne]
    exact ⟨refPars, ann, st.frame.toFr (Program.unordered Γ).ctx, fr', _, _,
      StepProc.run_done (.trans _ htr₀ htr₂),
      heapTraceRel_of_HTrace ((HTrace.pre ht₀ ht₂).append (ensuresEvents_htrace_of hrun hins
        hfr.1.2 hσ₀ hc₂.1.rel.factory hc₂.1.rel.offHeap)), hc₂.1.agree⟩

end -- public section

end Cortex.HeapExplicit
