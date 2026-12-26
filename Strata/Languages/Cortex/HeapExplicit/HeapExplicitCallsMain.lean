/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsRun
import Strata.Languages.Cortex.HeapProps
import Strata.Util.ListUtilsProps
import all Init.Data.String.TakeDrop
import Init.Data.String.Lemmas.Pattern.TakeDrop.String
import all Strata.Languages.Cortex.Semantics
import all Strata.Languages.Cortex.SafeRefsProps
import all Strata.Languages.Cortex.Module
import all Strata.Languages.Cortex.LangDef
import Strata.Languages.Cortex.LangDefProps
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
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsRun

/-! # The entry frame of the simulation

The run of the body of the input's entry frame starts at a configuration related to the
output's start after the output's lowered entry block: the entry frame and its lowering satisfy
`FrameOK`, and the initial states are related. The runs of the input from an entry are simulated
by the output's runs from the lowered entry, the assertions of the entry's postconditions after
a normal return included.

## Key results

- `entry_start`, `frame_sim`, `entryChecks_start`.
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
  simp only [refInputs, safeMono?, ctx_eraseTy]

/-- A variable that a body of a procedure of the input assumes safe at `m` with no parameters
assumed safe is assumed safe at `m` with the procedure's parameters. -/
theorem rv_lookup_nil {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {p : Procedure}
    (hp : p ∈ Γ.procedures) {b : Body} (hb : p.body = some b) {y : String} {m : LMonoTy}
    (hy : (bodyRefVars Γ [] b).lookup y = some m) :
    (bodyRefVars Γ (refParams Γ p) b).lookup y = some m := by
  have hm := List.mem_of_lookup_eq_some hy
  simp only [bodyRefVars, List.map_nil, List.nil_append, List.mem_append] at hm
  obtain ⟨w, hw, -⟩ := List.exists_lookup_of_mem (l := bodyRefVars Γ (refParams Γ p) b) (x := y)
    (v := m) (by
      simp only [bodyRefVars, List.mem_append]
      exact hm.elim (fun h => .inl (.inr h)) .inr)
  obtain ⟨h1, h2⟩ := run_refVarsTyped hrun hp hb hw
  rw [hw]
  rcases hm with h | h
  · simp only [refLocals, List.mem_flatMap, List.mem_filterMap] at h
    obtain ⟨lb, hlb, c, hc, hcm⟩ := h
    split at hcm
    · obtain ⟨t, ht, he⟩ := Option.map_eq_some_iff.mp hcm
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact (h2 lb hlb _ _ _ _ hc rfl).symm.trans ht
    · cases hcm
  · obtain ⟨g, hg, hgm⟩ := List.mem_filterMap.mp h
    obtain ⟨t, ht, he⟩ := Option.map_eq_some_iff.mp hgm
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact (h1 g (List.mem_append_right _ hg) rfl).symm.trans ht

/-- The initial store of a run of the input from an entry frame whose procedure is `p`, with the
frame's body, holds values of the types the body declares. -/
theorem initial_typed {Γ : UnorderedProgram} {params : Core.Logic.InitEnvWFParams} {st : Frame}
    {ρ : Imperative.Env Core.Expression} (hwf : CortexInitEnvWF (Program.unordered Γ).ctx params st ρ)
    {p : Procedure} (hfp : Γ.findProcedure? st.proc = some p) :
    TypedStore ρ.factory (declAnn Γ p st.body) ρ.store := by
  intro y v m hv hm
  rcases declAnn_cases hm with ⟨xt, hxt, rfl, hxm⟩ | hy
  · rw [← ctx_eraseTy] at hxm
    rcases List.mem_append.mp hxt with h | h
    · exact valueOfTy_mono (hwf.paramsTyped p hfp xt h v hv) hxm
    · exact valueOfTy_mono (hwf.globalsTyped xt h v hv) hxm
  · simp [hwf.entryDeclaredUndefined y hy] at hv

/-- The run of the input from the entry block of an entry frame starts related to the run of the
output from the entry block of the lowered frame, after the output's lowered entry block: the
frames satisfy `FrameOK`, and the configurations are related. -/
theorem entry_start {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ')
    {params : Core.Logic.InitEnvWFParams} {st st' : Frame} (hst : lowerFrame Γ st = some st')
    (hfr : FramePre Γ st) {ρ₀ ρ₀' : Imperative.Env Core.Expression} (hρ : heapRinSafe Γ ρ₀ ρ₀')
    (hwf : CortexInitEnvWF (Program.unordered Γ).ctx (params.extend [pfx]) st ρ₀)
    (hin : HeapInputOK Γ) :
    ∃ refIns refPars ann fr' c₀' evs₀,
      FrameOK Γ Γ' refIns refPars ann
        (st.toFr (Program.unordered Γ).ctx) fr' ∧
      ReflTransTrace (StepCortex (Program.unordered Γ').ctx (EvalIRCmd (Program.unordered Γ').ctx))
        (.atBlock ((st'.toFr (Program.unordered Γ').ctx).cfg (Program.unordered Γ').ctx)
          st'.body.cfg.entry (CState.init ρ₀' (entryHeap ρ₀'.factory ρ₀'.store))) evs₀ c₀' ∧
      HTrace [] evs₀ ∧
      CfgRel Γ Γ' ρ₀.factory refPars ann
        (st.toFr (Program.unordered Γ).ctx) fr'
        (.atBlock ((st.toFr (Program.unordered Γ).ctx).cfg (Program.unordered Γ).ctx)
          st.body.cfg.entry (CState.init ρ₀ (entryHeap ρ₀.factory ρ₀.store))) c₀' := by
  -- the lowered body
  obtain ⟨b', hlow, rfl⟩ : ∃ b', lowerBody Γ (frameRefInputs Γ st) (frameRefParams Γ st) st.body =
      .ok b' ∧ st' = { st with body := b' } := by
    simp only [lowerFrame, Option.map_eq_some_iff] at hst
    obtain ⟨b', hb', rfl⟩ := hst
    cases h : lowerBody Γ (frameRefInputs Γ st) (frameRefParams Γ st) st.body with
    | error => simp [h, Except.toOption] at hb'
    | ok b'' => simp only [h, Except.toOption, Option.some.injEq] at hb'; exact ⟨b'', rfl, hb' ▸ rfl⟩
  -- the procedure of the frame
  obtain ⟨hfresh₀, p, hfp, hb⟩ := hfr
  have hp := List.mem_of_find?_eq_some hfp
  obtain ⟨hrp, hri⟩ : (∀ y m, (bodyRefVars Γ (frameRefParams Γ st) st.body).lookup y = some m →
        (bodyRefVars Γ (refParams Γ p) st.body).lookup y = some m) ∧
      ∀ x ∈ frameRefInputs Γ st, hasSafeT x.2 = true ∧
        (∃ v, ρ₀.store x.1 = some v ∧ IsOfTy ρ₀.factory v x.2) ∧ x.1 ∈ st.inputs ∧
        x.1 ∈ p.inputs.map Prod.fst := by
    cases hfq : frameProc Γ st with
    | some p₀ =>
      obtain ⟨hfp₀, hd⟩ : Γ.findProcedure? st.proc = some p₀ ∧
          p₀.inputs.map Prod.fst = st.inputs := by
        simpa [frameProc, Option.filter_eq_some_iff] using hfq
      obtain rfl := Option.some.inj (hfp₀.symm.trans hfp)
      refine ⟨fun y m hy => by simpa [frameRefParams, hfq] using hy, fun x hx => ?_⟩
      simp only [frameRefInputs, hfq, Option.map_some, Option.getD_some] at hx
      refine ⟨?_, hwf.entryRefsBound p₀ hfp hd x (by rwa [refInputs_ctx]), ?_, ?_⟩
      all_goals obtain ⟨⟨x', ty⟩, hxt, hx'⟩ := List.mem_filterMap.mp hx
      all_goals obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hx'
      · exact (safeMono?_some ht).2
      · rw [← hd]; exact List.mem_map_of_mem (f := Prod.fst) hxt
      · exact List.mem_map_of_mem (f := Prod.fst) hxt
    | none =>
      refine ⟨fun y m hy => ?_, fun x hx => ?_⟩
      · simp only [frameRefParams, hfq, Option.map_none, Option.getD_none] at hy
        exact rv_lookup_nil hrun hp hb hy
      · simp [frameRefInputs, hfq] at hx
  -- the lowered procedure
  obtain ⟨p', hfp', hl⟩ := lowered_proc hrun (n := st.proc) hfp
  have hq : st.procOf (Program.unordered Γ).ctx = p :=
    Frame.procOf_eq (Γ := (Program.unordered Γ).ctx) hfp hb
  have hq' : ({ st with body := b' } : Frame).procOf (Program.unordered Γ').ctx =
      { p' with body := some b' } :=
    Frame.procOf_some (Γ := (Program.unordered Γ').ctx) (st := { st with body := b' }) hfp'
  have hoff : ∀ x ∈ st.body.used ++ st.body.declared ++ st.body.handlers.map (·.binder),
      ¬ pfx.isPrefixOf x.name := fun x hx => hfresh₀ x (List.mem_append_left _
        (List.mem_append_left _ hx))
  have hinOff : NamesOff st.inputs := fun x hx => hfresh₀ x (List.mem_append_left _
    (List.mem_append_right _ hx))
  -- the initial environments
  obtain ⟨⟨hf', hσ'⟩, hsafe, hcl, hcon⟩ := hρ
  rcases ρ₀' with ⟨σ', f'⟩
  simp only at hf' hσ'
  subst hf' hσ'
  rcases ρ₀ with ⟨σ₀, f⟩
  have hH := entryHeap_spec hwf
  have hfin := entryHeap_finite hwf
  simp only at hH hsafe hcl hcon hfin
  generalize hHdef : entryHeap f σ₀ = H at hH hsafe hcl hcon hfin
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
    rfl hlow rfl
    (by
      simp only [Frame.toFr, hq, hq']
      exact procVars_lowered hrun (p' := { p' with body := some b' }) hl.inputs hl.outputs hb rfl
        hlow)
    (by
      simp only [Frame.toFr, hq, hq']
      exact exitChecks_lowered hrun (p' := { p' with body := some b' }) hl.inputs hl.outputs hl.md
        hb rfl hlow hp)
    (fun c hc => exitChecks_chk hrun hp c (by simpa only [Frame.toFr, hq] using hc)) hoff hrp hin
  -- the entry block of the output
  have hpo := run_paramsOff hrun hp
  have hvars : ∀ q ∈ bodyTemps Γ st.body, (procVars (Program.unordered Γ').ctx
      (({ st with body := b' } : Frame).procOf (Program.unordered Γ').ctx)).lookup q.1 = none := by
    intro q hq
    simp only [hq', procVars]
    rw [lookup_filter_key (fun x => !(p'.outputs.map (·.1.name)).contains x),
      lowered_temps_none hrun hlow (ps := p'.inputs ++ p'.outputs)
      (fun xt hxt => ?_) (fun lb hlb x t e md hc => hoff x ?_) q hq]
    · split <;> rfl
    · rw [hl.inputs, hl.outputs] at hxt
      rcases List.mem_append.mp hxt with h | h
      · exact hpo.1 _ (List.mem_map_of_mem (f := Prod.fst) (a := xt) h)
      · exact hpo.2.1 _ (List.mem_map_of_mem (f := Prod.fst) (a := xt) h)
    · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨lb, hlb, List.mem_flatMap.mpr ⟨_, hc, by simp [IRCmd.declared]⟩⟩))
  obtain ⟨σ₁, evs₁, htr₁, ht₁, htemps, hkeep⟩ := entry_runs hrun hwf.toWellFormedSemanticEval
    hwf.heapApi
    (fr' := ({ st with body := b' } : Frame).toFr (Program.unordered Γ').ctx)
    (σ := σ₀.update (ident heapVar) H) (hp := H) (T := .init (σ₀.update (ident heapVar) H) H)
    hlow hvars (by simp [SemanticStore.update]) hH.1
    (fun q hq => by
      simp only [SemanticStore.update, (bodyTemps_pfx q hq).2, ↓reduceIte]
      exact hnoHeap _ (bodyTemps_pfx q hq).1)
    (fun x hx => by
      obtain ⟨hst, ⟨v, hv, hvt⟩, hxi, -⟩ := hri x hx
      exact ⟨hst, v, (hOff x.1 (hinOff x.1 hxi)).trans hv, hvt, hss x.1 v hv⟩)
    (fun x hx => run_inputs_ne_old hrun hp (hri x hx).2.2.2)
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
      (bodyRefVars Γ (frameRefParams Γ st) st.body) (CState.init ⟨σ₀, f⟩ H)
      ⟨⟨σ₁, f⟩, H, none, .init (σ₀.update (ident heapVar) H) H⟩ := by
    refine ⟨⟨rfl, fun y hy => (hkeep y (hnt y (.inl hy))).trans (hOff y hy),
      (hkeep _ (hnt _ (.inr rfl))).trans (by simp [CState.init, SemanticStore.update]),
      fun q hq => ?_, rfl,
      hH, fun _ _ => Iff.rfl, StampsOff.init (fun x hx => by
        have hne : x ≠ ident heapVar := fun he => hx (he ▸ pfx_heapVar)
        simp [SemanticStore.update, hne]) (hnoHeap _ (heapIdent_eq ▸ pfx_heapVar))
        (by simp [SemanticStore.update, heapIdent_eq])⟩, ⟨rfl, hss, hcl⟩, hH.1,
      fun y m hy => TypedStore.refs hrun hp hb (initial_typed hwf hfp) y m (hrp y m hy),
      initial_typed hwf hfp, hnoHeap, hcon, hfin⟩
    obtain ⟨u, hu, hut⟩ := htemps q hq
    refine ⟨u, hu, ?_⟩
    rw [temp_erase hrun hq]; exact hut
  refine ⟨_, _, _, _, CConfig.atBlock ((({ st with body := b' } : Frame).toFr
      (Program.unordered Γ').ctx).cfg (Program.unordered Γ').ctx) st.body.cfg.entry
      ⟨⟨σ₁, f⟩, H, none, .init (σ₀.update (ident heapVar) H) H⟩,
      evs₁, hok, ?_, ht₁, ?_⟩
  · show ReflTransTrace _ (CConfig.atBlock _ b'.cfg.entry
      (CState.init ⟨σ₀.update (ident heapVar) H, f⟩ (entryHeap f (σ₀.update (ident heapVar) H))))
      _ _
    rw [hEH]
    exact htr₁
  · exact ⟨rfl, rfl, rfl, hs, rfl⟩

/-- The output's entry frame runs the input's entry checks, from initial environments with the
same factory, and the events of any of them in the output's initial store are related to their
events in the input's. -/
theorem entryChecks_start {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {st st' : Frame}
    (hst : lowerFrame Γ st = some st') (hfr : FramePre Γ st)
    {ρ₀ ρ₀' : Imperative.Env Core.Expression} (hρ : heapRinSafe Γ ρ₀ ρ₀')
    (hn : ρ₀.store (ident heapVar) = none) :
    entryChecks (Program.unordered Γ').ctx (st'.procOf (Program.unordered Γ').ctx) =
        entryChecks (Program.unordered Γ).ctx (st.procOf (Program.unordered Γ).ctx) ∧
      ρ₀'.factory = ρ₀.factory ∧
      ∀ cs, (∀ c ∈ cs, c ∈ entryChecks (Program.unordered Γ).ctx
          (st.procOf (Program.unordered Γ).ctx)) →
        HTrace (stateCheckEvents (Program.unordered Γ).ctx cs
            (CState.init ρ₀ (entryHeap ρ₀.factory ρ₀.store)))
          (stateCheckEvents (Program.unordered Γ').ctx cs
            (CState.init ρ₀' (entryHeap ρ₀'.factory ρ₀'.store))) := by
  obtain ⟨b', hlow, rfl⟩ : ∃ b', lowerBody Γ (frameRefInputs Γ st) (frameRefParams Γ st) st.body =
      .ok b' ∧ st' = { st with body := b' } := by
    simp only [lowerFrame, Option.map_eq_some_iff] at hst
    obtain ⟨b', hb', rfl⟩ := hst
    cases h : lowerBody Γ (frameRefInputs Γ st) (frameRefParams Γ st) st.body with
    | error => simp [h, Except.toOption] at hb'
    | ok b'' =>
      simp only [h, Except.toOption, Option.some.injEq] at hb'
      exact ⟨b'', rfl, hb' ▸ rfl⟩
  obtain ⟨-, p, hfp, hb⟩ := hfr
  have hp := List.mem_of_find?_eq_some hfp
  obtain ⟨p', hfp', hl⟩ := lowered_proc hrun (n := st.proc) hfp
  rw [Frame.procOf_eq (Γ := (Program.unordered Γ).ctx) hfp hb,
    Frame.procOf_some (Γ := (Program.unordered Γ').ctx) (st := { st with body := b' }) hfp']
  obtain ⟨⟨hf', hσ'⟩, -⟩ := hρ
  refine ⟨?_, hf', fun cs hcs => ?_⟩
  · exact entryChecks_lowered hrun (p' := { p' with body := some b' }) hl.inputs hl.outputs hl.md
      hb rfl hlow hp
  · have hoff : OffHeap ρ₀.store ρ₀'.store := fun x hx => by
      rw [hσ']
      simp [SemanticStore.update, show x ≠ ident heapVar from fun he => hx (he ▸ pfx_heapVar)]
    exact stateCheckEvents_htrace hrun (fun c hc => entryChecks_chk hrun hp c (hcs c hc)) hf'
      hoff (by simp [CState.init, hσ', SemanticStore.update]) hn
      (StampsOff.init hoff (by rw [heapIdent_eq]; exact hn)
        (by simp [hσ', SemanticStore.update, heapIdent_eq]))

/-- The runs of the input from an entry are simulated by the output's runs from the lowered
entry: every prefix by a prefix with a related trace, and every run to the end, the assertions of
the entry's postconditions after a normal return included, by a run to the end with a final
store that agrees with the input's on its names. -/
theorem frame_sim {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ')
    {params : Core.Logic.InitEnvWFParams} {st st' : Entry} (hst : lowerEntry Γ st = some st')
    (hfr : EntryPre Γ st) {ρ₀ ρ₀' : Imperative.Env Core.Expression} (hρ : heapRinSafe Γ ρ₀ ρ₀')
    (hwf : CortexInitEnvWF (Program.unordered Γ).ctx (params.extend [pfx]) st.frame ρ₀)
    (hin : HeapInputOK Γ) {cfg : ProcConfig} {trace : Trace Core.Expression}
    (htr : (EventLang.cortex (.unordered Γ)).traceStar
      ((EventLang.cortex (.unordered Γ)).stmtCfg st ρ₀) trace cfg) :
    ∃ cfg' trace', (EventLang.cortex (.unordered Γ')).traceStar
        ((EventLang.cortex (.unordered Γ')).stmtCfg st' ρ₀') trace' cfg' ∧
      heapTraceRel trace trace' ∧
      ∀ ρ', cfg = .done ρ' → ∃ ρ'', cfg' = .done ρ'' ∧ Imperative.Specification.Transform.EnvStoreAgree ρ' ρ'' := by
  obtain ⟨fl, hlf, rfl⟩ := lowerEntry_eq hst
  have hn : ρ₀.store (ident heapVar) = none := by
    cases hv : ρ₀.store (ident heapVar) with
    | none => rfl
    | some v =>
      exact absurd (pfx_toList pfx_heapVar) (hwf.reservedFresh _
        (fun he => entryHeapVar_off (he ▸ pfx_heapVar)) (by simp [hv]) pfx (.head _))
  obtain ⟨hE, -, hev⟩ := entryChecks_start hrun hlf hfr.frame hρ hn
  obtain ⟨refIns, refPars, ann, fr', c₀', evs₀, hok, htr₀, ht₀, hc₀⟩ :=
    entry_start hrun hlf hfr.frame hρ hwf hin
  obtain ⟨b', -, rfl⟩ : ∃ b', lowerBody Γ (frameRefInputs Γ st.frame) (frameRefParams Γ st.frame)
      st.frame.body = .ok b' ∧ fl = { st.frame with body := b' } := by
    simp only [lowerFrame, Option.map_eq_some_iff] at hlf
    obtain ⟨b', hb', rfl⟩ := hlf
    cases h : lowerBody Γ (frameRefInputs Γ st.frame) (frameRefParams Γ st.frame) st.frame.body with
    | error => simp [h, Except.toOption] at hb'
    | ok b'' => simp only [h, Except.toOption, Option.some.injEq] at hb'; exact ⟨b'', rfl, hb' ▸ rfl⟩
  have hall := hev _ fun _ h => h
  conv at hall => arg 2; rw [← hE]
  rcases StepProc.run_cases htr with ⟨c, rfl, hb⟩ | ⟨s, evs₁, rfl, hb, rfl⟩
  · rcases cortex_entryCfg_split hb with ⟨cs₁, cs₂, hcs, rfl, rfl⟩ | ⟨τ₂, rfl, h₂⟩
    · have hrun₁ := assumes_steps (Γ := (Program.unordered Γ').ctx) (rest := cs₂.map .cmd)
        (cfg := (({ st.frame with body := b' } : Frame).toFr (Program.unordered Γ').ctx).cfg
          (Program.unordered Γ').ctx) (t := b'.cfg.entry) (tr := .jump b'.cfg.entry)
        (s := (CState.init ρ₀' (entryHeap ρ₀'.factory ρ₀'.store))) rfl cs₁
        (fun c hc => entryChecks_assume (hE ▸ hcs ▸ List.mem_append_left _ hc))
      rw [← List.map_append, ← hcs, ← hE] at hrun₁
      exact ⟨_, _, StepProc.run_running hrun₁, heapTraceRel_of_HTrace (hev cs₁ fun c hc => hcs ▸
        List.mem_append_left _ hc), fun _ h => nomatch h⟩
    · obtain ⟨c₂', evs₂, htr₂, ht₂, -⟩ :=
        trace_sim hrun hwf.toWellFormedSemanticEval hwf.heapApi hwf.refTag hin h₂ _ _ _ _ _ hok c₀'
          hc₀
      exact ⟨_, _, StepProc.run_running (cortex_entryCfg_run (.trans _ htr₀ htr₂)),
        heapTraceRel_of_HTrace (hall.append (HTrace.pre ht₀ ht₂)), fun _ h => nomatch h⟩
  · rcases cortex_entryCfg_split hb with ⟨_, _, _, _, hc'⟩ | ⟨τ₂, rfl, h₂⟩
    · cases hc'
    obtain ⟨c₂', evs₂, htr₂, ht₂, hc₂⟩ :=
      trace_sim hrun hwf.toWellFormedSemanticEval hwf.heapApi hwf.refTag hin h₂ _ _ _ _ _ hok c₀'
        hc₀
    cases c₂' <;> simp only [CfgRel] at hc₂
    have hins : NamesOff st.frame.inputs := fun x hx => hfr.1.1 x (List.mem_append_left _
      (List.mem_append_right _ hx))
    have hσ₀ : OffHeap ρ₀.store ρ₀'.store := fun x hx => by
      have hne : x ≠ ident heapVar := fun he => hx (he ▸ pfx_heapVar)
      simp [hρ.1.2, SemanticStore.update, hne]
    exact ⟨_, _, StepProc.run_done (cortex_entryCfg_run (.trans _ htr₀ htr₂)),
      heapTraceRel_of_HTrace ((hall.append (HTrace.pre ht₀ ht₂)).append
        (ensuresEvents_htrace_of hrun hins hfr.1.2.1 hfr.1.2.2 hσ₀ hc₂.1.rel.factory
          hc₂.1.rel.offHeap
          (hc₂.1.noHeap heapIdent (heapIdent_eq ▸ pfx_heapVar)) (heapIdent_eq ▸ hc₂.1.rel.heap)
          hc₂.1.rel.times (congrArg EntryVals.store (entry_run (.trans _ htr₀ htr₂))))),
      fun _ h => ⟨_, rfl, (ProcConfig.done.inj h) ▸ hc₂.1.agree⟩⟩

end -- public section

end Cortex.HeapExplicit
