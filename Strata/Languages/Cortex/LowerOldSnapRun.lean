/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.LowerOldSnapSim
import all Strata.Languages.Cortex.LowerOld
import all Strata.Languages.Cortex.LowerOldSnapProps
import all Strata.Languages.Cortex.LowerOldSnapSim
import all Strata.Languages.Cortex.LowerOldSnapSteps
import all Strata.Languages.Cortex.Semantics
import all Strata.Languages.Cortex.Module
import all Strata.Languages.Cortex.AST
import all Strata.Languages.Cortex.LangDef
import all Strata.Languages.Cortex.Location
import all Strata.Languages.Cortex.TypedRunProps
import all Strata.Languages.Cortex.CopyAssignedInputsSim
import Strata.Languages.Cortex.SemanticsProps
import Strata.Languages.Cortex.SafeRefsProps
import Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsCall
import Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsCmd
import Strata.Util.RelationsProps
import Strata.DL.Lambda.LExprWFProps
import all Strata.DL.Lambda.LExpr

/-! # The runs of a program simulated by its lowering of snapshots

`runs_snap`: a run of a body without snapshots is a run of the same body in the lowered program,
and a run of a body with snapshots is simulated by a run of its lowering (`SnapCfg`), by mutual
induction over commands, calls, bodies and steps.
-/

namespace Cortex.LowerOld

open Imperative Lambda Cortex.Sem
open CopyAssignedInputs (SameCond EvRel)
open Cortex.HeapExplicit (TypedStore declAnn GlobalsAnn CallArgsTyped)

public section

/-! ## Helpers -/

section Helpers

variable {Γ : UnorderedProgram}

theorem rtt_single {A : Type _} {E : Type _} {r : A → List E → A → Prop} {x y : A} {e : List E}
    (h : r x e y) : ReflTransTrace r x e y := by
  have h' := ReflTransTrace.step _ _ _ _ _ h (.refl y)
  rwa [List.append_nil] at h'

theorem cstate_eq {s t : CState} (hs : t.env.store = s.env.store)
    (hf : t.env.factory = s.env.factory) (hh : t.heap = s.heap) (he : t.exn = s.exn)
    (ht : t.times = s.times) : t = s := by
  obtain ⟨⟨σ, f₀⟩, h₀, e₀, T₀⟩ := s
  obtain ⟨⟨σ', f₁⟩, h₁, e₁, T₁⟩ := t
  dsimp only at hs hf hh he ht
  subst hs hf hh he ht
  rfl

theorem SnapAg.withExn {ls : List String} {s t : CState} (h : SnapAg ls s t)
    (e : Option SemValue) : SnapAg ls { s with exn := e } { t with exn := e } :=
  ⟨h.factory, h.heap, rfl, h.store, h.entry, h.tsnap, h.ssnap, h.sfree⟩

theorem evRel_uncaught (Γ' : UnorderedProgram) (f : Fac) (σ σ' : Store) (c : IRCmd) :
    EvRel (uncaughtEvents Γ' f σ c) (uncaughtEvents Γ' f σ' c) := by
  have he : Core.Expression.eval f σ' (.const Core.valueLoc (.boolConst false)) =
      Core.Expression.eval f σ (.const Core.valueLoc (.boolConst false)) :=
    eval_off (G := fun _ => True) (fun _ h => absurd trivial h) (fun _ hy => by simp [HasFvars.getFvars] at hy)
  exact .cons ⟨rfl, rfl, rfl, he⟩ (.cons ⟨rfl, rfl, rfl, he⟩ .nil)

theorem callGlobals_sub {Γ' : UnorderedProgram} {q : Procedure} {y : Core.CoreIdent}
    (h : y ∈ callGlobals Γ' q) : y ∈ Γ'.globals.map (·.1) := by
  unfold callGlobals at h
  split at h
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 h
    exact List.mem_map_of_mem (List.mem_filter.1 hg).1
  · exact h

theorem glob_entry {q : Procedure} {y : Core.CoreIdent} (h : y ∈ Γ.globals.map (·.1)) :
    y ∈ entryVars Γ q := by
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 h
  exact List.mem_map_of_mem (List.mem_append_left _ (List.mem_append_left _ hg))

theorem out_entry {q : Procedure} {y : Core.CoreIdent} (h : y ∈ q.outputs.map Prod.fst) :
    y ∈ entryVars Γ q := by
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 h
  exact List.mem_map_of_mem (List.mem_append_right _ hg)

theorem SnapOK.globals {p : Procedure} {b : Body} (hok : SnapOK Γ p b) :
    ∀ y ∈ Γ.globals.map (·.1), ¬ GH y :=
  fun y hy => not_GH.2 (hok.ent y (glob_entry hy))

theorem snapProc_plain {q : Procedure} {b : Body} (hb : q.body = some b)
    (hn : (snapLabels b).isEmpty = true) : (snapProc Γ q).body = some b := by
  simp [snapProc, hb, List.isEmpty_iff.1 hn]

theorem snapProc_snap {q : Procedure} {b : Body} (hb : q.body = some b)
    (hn : (snapLabels b).isEmpty = false) : (snapProc Γ q).body = some (snapBody Γ q b) := by
  have hne : snapLabels b ≠ [] := fun h => by simp [h] at hn
  simp [snapProc, hb, hne]

theorem procFrame_S (hH : SnapHyps Γ) {q : Procedure} (hq : q ∈ Γ.procedures) (b : Body) :
    (procFrame (withS Γ) (snapProc Γ q) b).cfg (withS Γ) = (procFrame Γ q b).cfg Γ := by
  simp only [procFrame, frCfg_S, procVars_S (hH.snapOK hq) (Γ' := withS Γ) rfl,
    exitChecks_S (hH.snapOK hq) (Γ' := withS Γ) rfl]
  rfl

theorem assume_eq {Γ' : UnorderedProgram} {s s₁ : CState} {l : String} {e : Expr} {md : MD}
    {evs : Trace Core.Expression} (h : EvalIRCmd Γ' s (.cmd (.assume l e md)) s₁ evs) :
    s₁ = s := by
  cases h with
  | baseState hb =>
    obtain ⟨σ', hb', rfl⟩ := evalCState_iff.1 hb
    cases hb'
    rfl
  | check => rfl
  | baseHeap _ _ hb =>
    cases hb
    have hu : s.unview s.view = s.env.store := funext fun x => by
      by_cases hx : x = heapIdent
      · simp [CState.unview, hx]
      · simp [CState.unview, CState.view, hx]
    rw [hu]

theorem snapshot_eq {Γ' : UnorderedProgram} {s s₁ : CState} {l : String} {md : MD}
    {evs : Trace Core.Expression} (h : EvalIRCmd Γ' s (.snapshot l md) s₁ evs) :
    s₁ = { s with times := s.times.record l s.env.store s.heap } ∧ evs = [] := by
  cases h; exact ⟨rfl, rfl⟩

theorem exn_keep {Γ' : UnorderedProgram} {s s₁ : CState} {c : IRCmd}
    {evs : Trace Core.Expression} (h : EvalIRCmd Γ' s c s₁ evs)
    (hc : (∃ l md, c = .snapshot l md) ∨ ∃ k, c = .cmd k) : s₁.exn = s.exn := by
  rcases hc with ⟨l, md, rfl⟩ | ⟨k, rfl⟩
  · rw [(snapshot_eq h).1]
  · exact evalIRCmd_exn_cmd h

theorem checkCond_cmd {c : IRCmd} {e : Expr} (h : checkCond? c = some e) : ∃ k, c = .cmd k := by
  cases c with
  | cmd k => exact ⟨k, rfl⟩
  | _ => simp [checkCond?] at h

theorem mem_snapLabels {b : Body} {lb : Label × LBlock} (hlb : lb ∈ b.cfg.blocks) {l : String}
    {md : MD} (hc : IRCmd.snapshot l md ∈ lb.2.cmds) : l ∈ snapLabels b := by
  obtain ⟨t, blk⟩ := lb
  simp only [snapLabels, List.mem_flatMap, List.mem_filterMap]
  exact ⟨(t, blk), hlb, _, hc, rfl⟩

theorem resR_returned {b : Body} {sE : CState} {r' : RunResult} (h : ResR b (.returned sE) r') :
    ∃ sE', r' = .returned sE' ∧ ((snapLabels b).isEmpty = true → sE' = sE) ∧
      ((snapLabels b).isEmpty = false → SnapAg (snapLabels b) sE sE') := by
  unfold ResR at h
  split at h
  · rename_i hn
    subst h
    exact ⟨sE, rfl, fun _ => rfl, fun h' => by rw [hn] at h'; cases h'⟩
  · rename_i hn
    cases r' with
    | returned sE' => exact ⟨sE', rfl, fun h' => absurd h' hn, fun _ => h⟩
    | raised _ _ => exact False.elim h

theorem resR_raised {b : Body} {sE : CState} {v : SemValue} {r' : RunResult}
    (h : ResR b (.raised sE v) r') :
    ∃ sE', r' = .raised sE' v ∧ ((snapLabels b).isEmpty = true → sE' = sE) ∧
      ((snapLabels b).isEmpty = false → SnapAg (snapLabels b) sE sE') := by
  unfold ResR at h
  split at h
  · rename_i hn
    subst h
    exact ⟨sE, rfl, fun _ => rfl, fun h' => by rw [hn] at h'; cases h'⟩
  · rename_i hn
    cases r' with
    | returned _ => exact False.elim h
    | raised sE' v' =>
      obtain ⟨rfl, h⟩ := h
      exact ⟨sE', rfl, fun h' => absurd h' hn, fun _ => h⟩

/-- The final states of runs of a body related by `ResR` agree on the entry variables and the
heap, and give related postcondition events. -/
theorem agree_entry {q : Procedure} {b : Body}
    (hok : (snapLabels b).isEmpty = false → SnapOK Γ q b) {sE sE' : CState}
    (hpl : (snapLabels b).isEmpty = true → sE' = sE)
    (hsn : (snapLabels b).isEmpty = false → SnapAg (snapLabels b) sE sE') :
    sE'.heap = sE.heap ∧ (∀ y ∈ entryVars Γ q, sE'.env.store y = sE.env.store y) ∧
      ∀ ins outs σ₀, EvRel (ensuresEvents Γ q.ensures ins outs σ₀ sE)
        (ensuresEvents (withS Γ) q.ensures ins outs σ₀ sE') := by
  cases hn : (snapLabels b).isEmpty
  · have hag := hsn hn
    exact ⟨hag.heap, fun y hy => hag.store y (not_GH.2 ((hok hn).ent y hy)),
      fun ins outs σ₀ => ensuresEvents_rel hag (hok hn).ensures ins outs σ₀⟩
  · obtain rfl := hpl hn
    exact ⟨rfl, fun _ _ => rfl, fun ins outs σ₀ => by
      rw [show ensuresEvents (withS Γ) = ensuresEvents Γ from ensuresEvents_procs]
      exact EvRel.refl _⟩

theorem plainOK_call {ls : List String} {ent : List Core.CoreIdent}
    {rs : List (String × Core.CoreIdent)} {lhs : List Core.Expression.Ident} {n : ProcName}
    {args : List Expr} {md : MD} (h : plainOK Γ ls ent rs (.call lhs n args md) = true) :
    (∀ y ∈ lhs, ¬ GH y) ∧ ∀ e ∈ args, ∀ y ∈ cfvs Γ e, nameOK ls y = true := by
  simp only [plainOK, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨-, hex⟩, has⟩ := h
  exact ⟨fun y hy => not_GH.2 (by simpa using has _ (List.mem_map_of_mem hy)),
    fun e he y hy => hex e he y hy⟩

theorem update_isSome {σ : Store} {y : Core.CoreIdent} (w : SemValue) (hy : (σ y).isSome)
    (z : Core.CoreIdent) : ((σ.update y w) z).isSome = (σ z).isSome := by
  by_cases hz : z = y
  · subst hz; simp [SemanticStore.update, hy]
  · simp [SemanticStore.update, hz]

theorem cfgR_snap {p : Procedure} {b : Body} {fr : Fr} {c c' : CConfig}
    (hn : (snapLabels b).isEmpty = false) : CfgR Γ p b fr c c' ↔ SnapCfg Γ p b fr c c' := by
  unfold CfgR; simp only [hn, Bool.false_eq_true, ↓reduceIte]

theorem cfgR_plain {p : Procedure} {b : Body} {fr : Fr} {c c' : CConfig}
    (hn : (snapLabels b).isEmpty = true) : CfgR Γ p b fr c c' ↔ c' = c := by
  unfold CfgR; simp only [hn, ↓reduceIte]

theorem resR_plain {b : Body} (hn : (snapLabels b).isEmpty = true) (r : RunResult) :
    ResR b r r := by
  unfold ResR; simp only [hn, ↓reduceIte]

theorem resR_ret {b : Body} (hn : (snapLabels b).isEmpty = false) {s t : CState}
    (h : SnapAg (snapLabels b) s t) : ResR b (.returned s) (.returned t) := by
  unfold ResR; simp only [hn, Bool.false_eq_true, ↓reduceIte]; exact h

theorem resR_rai {b : Body} (hn : (snapLabels b).isEmpty = false) {s t : CState} {v : SemValue}
    (h : SnapAg (snapLabels b) s t) : ResR b (.raised s v) (.raised t v) := by
  unfold ResR; simp only [hn, Bool.false_eq_true, ↓reduceIte]; exact ⟨by trivial, h⟩

theorem snapCfg_in {p : Procedure} {b : Body} {fr : Fr} {t t' : Label} {cs ds : List IRCmd}
    {tr tr' : TransferCmd Label CortexExpression} {s st : CState}
    (h : t' = t ∧ tr' = tr ∧ SnapSt Γ p b s st ∧ InB Γ p b t cs ds tr s) :
    SnapCfg Γ p b fr (.inBlock (fr.cfg Γ) t cs tr s) (.inBlock ((frS Γ p b fr).cfg Γ) t' ds tr' st) :=
  ⟨rfl, rfl, .inr h⟩

theorem snapCfg_pre {p : Procedure} {b : Body} {fr : Fr} {t t' : Label} {cs ds : List IRCmd}
    {tr tr' : TransferCmd Label CortexExpression} {s st : CState}
    (h : t = b.cfg.entry ∧ t' = snapEntry ∧ tr = .jump b.cfg.entry ∧ tr' = .jump snapEntry ∧
      ds = cs ∧ st = s ∧ EntryOK Γ p b s ∧ ∀ c ∈ cs, ∃ l e md, c = .cmd (.assume l e md)) :
    SnapCfg Γ p b fr (.inBlock (fr.cfg Γ) t cs tr s) (.inBlock ((frS Γ p b fr).cfg Γ) t' ds tr' st) :=
  ⟨rfl, rfl, .inl h⟩

end Helpers

/-! ## The simulation -/

section Sim

variable {Γ : UnorderedProgram} {f : Fac}

/-- **The runs of the input are simulated by the output's**, by mutual induction over commands,
calls, bodies and steps. -/
theorem runs_snap (hH : SnapHyps Γ) (hvar : WellFormedSemanticEvalVar (P := Core.Expression) f)
    {c c₁ : CConfig} {evs : Trace Core.Expression}
    (h : ReflTransTrace (StepCortex Γ (EvalIRCmd Γ)) c evs c₁) :
    ∀ p b fr c', p ∈ Γ.procedures → p.body = some b → FrOK Γ p b fr → CfgR Γ p b fr c c' →
      c.NoExn → c.Typed Γ f (declAnn Γ p b) → ∃ c₁' evs',
        ReflTransTrace (StepCortex (withS Γ) (EvalIRCmd (withS Γ))) c' evs' c₁' ∧
        EvRel evs evs' ∧ CfgR Γ p b fr c₁ c₁' := by
  have hctx := hH.ctx
  have harr := arrayTysKept_S hH
  have hiso : ∀ n, ((withS Γ).findProcedure? n).isSome = (Γ.findProcedure? n).isSome :=
    fun n => by simp only [findProcedure_S, Option.isSome_map]
  have hfp : ∀ {n q}, Γ.findProcedure? n = some q →
      (withS Γ).findProcedure? n = some (snapProc Γ q) := fun h => by
    simp only [findProcedure_S, h, Option.map_some]
  have hmem : ∀ {n q}, Γ.findProcedure? n = some q → q ∈ Γ.procedures :=
    fun h => List.mem_of_find?_eq_some h
  have hce := checkEvents_procs (Γ := Γ) (ps := Γ.procedures.map (snapProc Γ))
  have hsf : (withS Γ).sfReads = Γ.sfReads :=
    UnorderedProgram.sfReads_congr rfl (binderTags_congr eraseMono_procs rfl)
      (quantRange_congr eraseMono_procs rfl rfl rfl)
  have hpre : callPreChecks (withS Γ) = callPreChecks Γ := by
    funext q args md; simp only [callPreChecks]; rw [procConstrained_S]; rfl
  have htrace : ∀ {c evs c'}, ReflTransTrace (StepCortex Γ (EvalIRCmd Γ)) c evs c' →
      ∀ ann, c.NoExn → c.Typed Γ f ann → c'.Typed Γ f ann := fun h ann hn hc => by
    have h' := trace_typed (prog := .unordered Γ) (f := f) (ann := ann)
      (by rw [hctx]; exact hH.typed) (by rw [hctx]; exact h) hn (by rw [hctx]; exact hc)
    rwa [hctx] at h'
  have hcmdty : ∀ {s c s₁ evs ann}, EvalIRCmd Γ s c s₁ evs → CmdTyped Γ ann c →
      GlobalsAnn Γ ann → s.env.factory = f → TypedStore f ann s.env.store →
      TypedStore f ann s₁.env.store := fun h hc hg hf ht =>
    (evalIRCmd_typed (prog := .unordered Γ) (f := f) (by rw [hctx]; exact hH.typed)
      (by rw [hctx]; exact h) (by rw [hctx]; exact hc) (by rw [hctx]; exact hg) hf ht).2
  have hσ₀ : ∀ {n q b σ σ₀ args lhs ann}, Γ.findProcedure? n = some q → q.body = some b →
      CallFrame Γ f σ q args lhs σ₀ → TypedStore f ann σ → GlobalsAnn Γ ann →
      CallArgsTyped Γ ann lhs n args → TypedStore f (declAnn Γ q b) σ₀ :=
    fun hfq hb hcf ht hg hca =>
      callFrame_typed' hH.typed (by rw [hctx]; exact hfq) hb (by rw [hctx]; exact hcf) ht hg hca
  have hfrty : ∀ {q b}, q ∈ Γ.procedures → q.body = some b → ∀ Γ',
      CfgTyped Γ (declAnn Γ q b) ((procFrame Γ q b).cfg Γ') := fun hq hb Γ' => by
    have h := procFrame_typed (prog := .unordered Γ) (by rw [hctx]; exact hH.typed)
      (by rw [hctx]; exact hq) hb
    rw [hctx] at h
    exact frTyped_cfg h
  refine EvalIRCmd.rec_1
    (motive_1 := fun s c s₁ evs _ => ∀ ann, CmdTyped Γ ann c → GlobalsAnn Γ ann →
      s.env.factory = f → TypedStore f ann s.env.store →
      (∃ evs', EvalIRCmd (withS Γ) s c s₁ evs' ∧ EvRel evs evs') ∧
      ∀ ls ent rs t, (∀ y ∈ Γ.globals.map (·.1), ¬ GH y) → plainOK Γ ls ent rs c = true →
        SnapAg ls s t → ∃ t₁ evs',
        EvalIRCmd (withS Γ) t c t₁ evs' ∧ EvRel evs evs' ∧ SnapAg ls s₁ t₁ ∧
        (∀ y, GH y → t₁.env.store y = t.env.store y) ∧ s₁.times = s.times ∧ t₁.times = t.times)
    (motive_2 := fun s lhs n args md s₁ evs _ => ∀ ann, CallArgsTyped Γ ann lhs n args →
      GlobalsAnn Γ ann → s.env.factory = f → TypedStore f ann s.env.store →
      ∀ (G : Core.CoreIdent → Prop) t, t.env.factory = s.env.factory → t.heap = s.heap →
        t.exn = s.exn → Off G s.env.store t.env.store → (∀ y ∈ lhs, ¬ G y) →
        (∀ e ∈ args, ∀ y ∈ cfvs Γ e, ¬ G y) →
        (∀ q, Γ.findProcedure? n = some q → ∀ y ∈ callGlobals Γ q, ¬ G y) →
        ∃ t₁ evs', CallProc (withS Γ) t lhs n args md t₁ evs' ∧ EvRel evs evs' ∧
          t₁.env.factory = s₁.env.factory ∧ t₁.heap = s₁.heap ∧ t₁.exn = s₁.exn ∧
          Off G s₁.env.store t₁.env.store ∧ (∀ y, G y → t₁.env.store y = t.env.store y) ∧
          (∀ y, G y → s₁.env.store y = s.env.store y) ∧
          s₁.times = s.times ∧ t₁.times = t.times)
    (motive_3 := fun q s₀ evs r _ => ∀ b, q.body = some b → q ∈ Γ.procedures →
      s₀.env.factory = f → TypedStore f (declAnn Γ q b) s₀.env.store →
      ((snapLabels b).isEmpty = false → EntryOK Γ q b s₀) →
      ∃ evs' r', RunBody (withS Γ) (snapProc Γ q) s₀ evs' r' ∧ EvRel evs evs' ∧ ResR b r r')
    (motive_4 := fun c evs c₁ _ => ∀ p b fr c', p ∈ Γ.procedures → p.body = some b →
      FrOK Γ p b fr → CfgR Γ p b fr c c' → c.NoExn → c.Typed Γ f (declAnn Γ p b) → ∃ c₁' evs',
        ReflTransTrace (StepCortex (withS Γ) (EvalIRCmd (withS Γ))) c' evs' c₁' ∧
        EvRel evs evs' ∧ CfgR Γ p b fr c₁ c₁')
    (motive_5 := fun c evs c₁ _ => ∀ p b fr c', p ∈ Γ.procedures → p.body = some b →
      FrOK Γ p b fr → CfgR Γ p b fr c c' → c.NoExn → c.Typed Γ f (declAnn Γ p b) → ∃ c₁' evs',
        ReflTransTrace (StepCortex (withS Γ) (EvalIRCmd (withS Γ))) c' evs' c₁' ∧
        EvRel evs evs' ∧ CfgR Γ p b fr c₁ c₁')
    (motive_6 := fun c evs c₁ _ => ∀ p b fr c', p ∈ Γ.procedures → p.body = some b →
      FrOK Γ p b fr → CfgR Γ p b fr c c' → c.NoExn → c.Typed Γ f (declAnn Γ p b) → ∃ c₁' evs',
        ReflTransTrace (StepCortex (withS Γ) (EvalIRCmd (withS Γ))) c' evs' c₁' ∧
        EvRel evs evs' ∧ CfgR Γ p b fr c₁ c₁')
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ h
  -- EvalIRCmd
  · intro s c s₁ evs hev hw hr hn hh ann _ _ _ _
    refine ⟨⟨evs, .baseState (by rw [eraseCmd_procs]; exact hev) hw
      (by rw [eraseCmd_procs]; exact hr) hn (hsf ▸ hh), EvRel.refl _⟩,
      fun ls ent rs t _ hp hag => ?_⟩
    exact plain_cmd hag hp (.baseState hev hw hr hn hh)
  · intro s c σ evs hr hev ann _ _ _ _
    refine ⟨⟨evs, .check (by rw [eraseCmd_procs]; exact hr) (by rw [eraseCmd_procs]; exact hev),
      EvRel.refl _⟩, fun ls ent rs t _ hp hag => ?_⟩
    exact plain_cmd hag hp (.check hr hev)
  · intro s c σ' evs hc hn hev hw hl hr ann _ _ _ _
    refine ⟨⟨evs, .baseHeap (hsf ▸ hc) hn (by rw [eraseCmd_procs]; exact hev) hw hl
      (by rw [eraseCmd_procs]; exact hr), EvRel.refl _⟩, fun ls ent rs t _ hp hag => ?_⟩
    exact plain_cmd hag hp (.baseHeap hc hn hev hw hl hr)
  · intro s loc rhs md s' hn hl ann _ _ _ _
    exact ⟨⟨[], .setLoc hn (EvalCLoc.congr ceval_procs.symm rfl fieldMonoTy_procs.symm
      checkedConstraint_procs.symm hn hl), .nil⟩, fun _ _ _ _ _ hp => by
        have hn' : Location.toIdent? loc = none := hn
        simp [plainOK, hn'] at hp⟩
  · intro s x ty inits md cd v h₁ h' σ' hc hn hw hv hu hov ann _ _ _ _
    exact ⟨⟨[], .new hc hn (by rw [newWrites_procs, listedFields_procs]; exact hw) hv hu
      (by rw [objConstrained_procs]; exact hov), .nil⟩,
      fun _ _ _ _ _ hp => absurd hp (by simp [plainOK])⟩
  · intro s x obj ty md v mty b σ' hm ho htt hv hu ann _ _ _ _
    exact ⟨⟨[], .instanceOf hm (by rw [ceval_procs]; exact ho) (by rw [typeTest_procs]; exact htt)
      hv hu, .nil⟩, fun _ _ _ _ _ hp => absurd hp (by simp [plainOK])⟩
  · intro s x ety len md t n v h' σ' hty hat hinh hl hint hnew hv hu ann _ _ _ _
    refine ⟨⟨_, ?_, EvRel.refl _⟩, fun _ _ _ _ _ hp => absurd hp (by simp [plainOK])⟩
    rw [← negLenEvents_procs (Γ := Γ) (ps := Γ.procedures.map (snapProc Γ))]
    exact .newArray hty ((harr _).2 hat) (by rw [elemInhabited_procs]; exact hinh)
      (by rw [ceval_procs]; exact hl) hint (by rw [newArr_procs harr]; exact hnew) hv hu
  · intro s x arr idx ety md a i t w σ' ha hal hi hint hty hat hw hv hu ann _ _ _ _
    refine ⟨⟨_, ?_, EvRel.refl _⟩, fun _ _ _ _ _ hp => absurd hp (by simp [plainOK])⟩
    rw [← boundsEvents_procs (Γ := Γ) (ps := Γ.procedures.map (snapProc Γ))]
    exact .readElem (by rw [ceval_procs]; exact ha) hal (by rw [ceval_procs]; exact hi) hint hty
      ((harr _).2 hat) (by rw [eraseMono_procs]; exact hw) hv hu
  · intro s arr idx rhs ety md a i w t h' ha hal hi hint hw hs hty hat hwt hwr ann _ _ _ _
    refine ⟨⟨_, ?_, EvRel.refl _⟩, fun _ _ _ _ _ hp => absurd hp (by simp [plainOK])⟩
    rw [← boundsEvents_procs (Γ := Γ) (ps := Γ.procedures.map (snapProc Γ)), ← hce,
      ← checkOf_procs (Γ := Γ) (ps := Γ.procedures.map (snapProc Γ))]
    exact .writeElem (by rw [ceval_procs]; exact ha) hal (by rw [ceval_procs]; exact hi) hint
      (by rw [ceval_procs]; exact hw) hs hty ((harr _).2 hat) (by rw [eraseMono_procs]; exact hwt)
      (by rw [eraseMono_procs]; exact hwr)
  · intro s x arr md a n σ' ha hal hn hv hu ann _ _ _ _
    exact ⟨⟨[], .arrayLength (by rw [ceval_procs]; exact ha) hal hn hv hu, .nil⟩,
      fun _ _ _ _ _ hp => absurd hp (by simp [plainOK])⟩
  · intro s x obj arr md v a b σ' ho ha hct hv hu ann _ _ _ _
    exact ⟨⟨[], .instanceOfComponent (by rw [ceval_procs]; exact ho) (by rw [ceval_procs]; exact ha)
      (by rw [componentTest_procs]; exact hct) hv hu, .nil⟩,
      fun _ _ _ _ _ hp => absurd hp (by simp [plainOK])⟩
  · intro s e md v ho hs ann _ _ _ _
    refine ⟨⟨[], .throw (by rw [ceval_procs]; exact ho) hs, .nil⟩,
      fun ls ent rs t _ hp hag => ?_⟩
    simp only [plainOK, Bool.and_eq_true, List.all_eq_true] at hp
    obtain ⟨h₁, h₂⟩ := plain_throw (md := md) hag ho hs (hp.1.2 e (.head _))
    exact ⟨_, [], h₁, .nil, h₂, fun _ _ => rfl, rfl, rfl⟩
  · intro s l md ann _ _ _ _
    exact ⟨⟨[], .snapshot, .nil⟩, fun _ _ _ _ _ hp => absurd hp (by simp [plainOK])⟩
  · intro s lhs n args md s₁ evs _ ih ann hc hg hf ht
    refine ⟨?_, fun ls ent rs t hgl hp hag => ?_⟩
    · obtain ⟨t₁, evs', hcp, hev, hf', hh', he', hoff, -, -, hts, htt⟩ :=
        ih ann hc.2.1 hg hf ht (fun _ => False) s rfl rfl rfl (fun _ _ => rfl) (fun _ _ h => h)
          (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
      obtain rfl := cstate_eq (funext fun y => hoff y id) hf' hh' he' (htt.trans hts.symm)
      exact ⟨evs', .call hcp, hev⟩
    · obtain ⟨hl, ha⟩ := plainOK_call hp
      obtain ⟨t₁, evs', hcp, hev, hf', hh', he', hoff, hgk, hsk, hts, htt⟩ :=
        ih ann hc.2.1 hg hf ht GH t hag.factory hag.heap hag.exn hag.store hl
          (fun e he y hy => nameOK_notGH (ha e he y hy))
          (fun _ _ y hy => hgl y (callGlobals_sub hy))
      refine ⟨t₁, evs', .call hcp, hev, ⟨hf', hh', he', hoff, ?_, fun l => ?_, fun l hl => ?_,
        fun y hy => (hsk y hy).trans (hag.sfree y hy)⟩, hgk, hts, htt⟩
      · rw [htt, hts]; exact hag.entry
      · rw [htt]; exact hag.tsnap l
      · rw [hts]; exact hag.ssnap l hl
  · intro s lhs owner meth r rs md v ty s₁ evs ho hd _ ih ann hc hg hf ht
    refine ⟨?_, fun _ _ _ _ _ hp => absurd hp (by simp [plainOK])⟩
    obtain ⟨t₁, evs', hcp, hev, hf', hh', he', hoff, -, -, hts, htt⟩ :=
      ih ann (hc.2.1 _ (by rw [hctx]; exact HeapExplicit.dispatch_mem _ _ _ _)) hg hf ht
        (fun _ => False) s rfl rfl rfl (fun _ _ => rfl) (fun _ _ h => h) (fun _ _ _ _ h => h)
        (fun _ _ _ _ h => h)
    obtain rfl := cstate_eq (funext fun y => hoff y id) hf' hh' he' (htt.trans hts.symm)
    have h' := EvalIRCmd.virtualCall (Γ := withS Γ) (by rw [ceval_procs]; exact ho) hd
      (by rw [dispatch_procs hiso]; exact hcp)
    rw [stateCheckEvents_procs, hpre] at h'
    exact ⟨_, h', EvRel.append (EvRel.refl _) hev⟩
  -- CallProc
  · intro s lhs n args md q σ₀ evs sE outs σG σ' hfq habs hcf hs₀ hnu hrb hnd hrd hgb hrel hup ih
      ann hca hg hf ht G t htf hth hte hoff hl ha hcg
    obtain ⟨b, hb⟩ := body_of_concrete habs
    have hq := hmem hfq
    have hgq := hcg q hfq
    have hcg' : callGlobals (withS Γ) (snapProc Γ q) = callGlobals Γ q := callGlobals_S _ _
    obtain ⟨evs', r', hrb', hev, hres⟩ := ih b hb hq hf (hσ₀ hfq hb (hf ▸ hcf) ht hg hca)
      (fun hn => entryOK_callFrame (hH.snapOK hq b hb hn) hb hcf s.heap)
    obtain ⟨sE', rfl, hpl, hsn⟩ := resR_returned hres
    obtain ⟨hEh, hE, hEe⟩ := agree_entry (hH.snapOK hq b hb) hpl hsn
    obtain ⟨⟨σt, ft⟩, ht₀, et, Tt⟩ := t
    dsimp only at htf hth hte hoff ⊢
    subst htf hth hte
    have hcf' := callFrame_off (p' := snapProc Γ q) eraseExpr_procs hoff hcf rfl rfl hcg' hgq hl ha
    obtain ⟨σG', hgb', hoffG, hkG⟩ := globalsBack_on hcg' hgq hoff
      (fun y hy => hE y (glob_entry (callGlobals_sub hy))) hgb
    obtain ⟨σ'', hup', hoff', hk''⟩ := updateStates_off hoffG hup hl
    have h' := CallProc.normal (Γ := withS Γ) (md := md)
      (s := ⟨⟨σt, s.env.factory⟩, s.heap, s.exn, Tt⟩) (hfp hfq) (by rw [isAbstract_S]; exact habs)
      hcf' hs₀ (fun hn' pre hpre hfr => by rw [eraseExpr_procs]; exact hnu hn' pre hpre hfr) hrb'
      hnd (readValues_off (G := fun y => y ∉ entryVars Γ q)
        (fun y hy => hE y (Classical.not_not.1 hy)) hrd fun y hy hn => hn (out_entry hy))
      hgb' (storedTys_off hoffG hrel hl) hup'
    rw [requiresEvents_S, entryChecks_S (hH.snapOK hq) (Γ' := withS Γ) rfl, hce] at h'
    refine ⟨_, _, h', EvRel.append (EvRel.append (EvRel.refl _) hev) (hEe _ _ _), rfl, hEh, rfl,
      hoff', fun y hy => ?_, fun y hy => ?_, rfl, rfl⟩
    · exact (hk'' y fun hm => hl y hm hy).trans (hkG y fun hm => hgq y hm hy)
    · exact (updateStates_keep hup y fun hm => hl y hm hy).trans
        (globalsBack_keep hgb y fun hm => hgq y hm hy)
  · intro s lhs n args md q σ₀ evs sE v σG hfq habs hcf hs₀ hnu hrb hnd hgb ih
      ann hca hg hf ht G t htf hth hte hoff hl ha hcg
    obtain ⟨b, hb⟩ := body_of_concrete habs
    have hq := hmem hfq
    have hgq := hcg q hfq
    have hcg' : callGlobals (withS Γ) (snapProc Γ q) = callGlobals Γ q := callGlobals_S _ _
    obtain ⟨evs', r', hrb', hev, hres⟩ := ih b hb hq hf (hσ₀ hfq hb (hf ▸ hcf) ht hg hca)
      (fun hn => entryOK_callFrame (hH.snapOK hq b hb hn) hb hcf s.heap)
    obtain ⟨sE', rfl, hpl, hsn⟩ := resR_raised hres
    obtain ⟨hEh, hE, -⟩ := agree_entry (hH.snapOK hq b hb) hpl hsn
    obtain ⟨⟨σt, ft⟩, ht₀, et, Tt⟩ := t
    dsimp only at htf hth hte hoff ⊢
    subst htf hth hte
    have hcf' := callFrame_off (p' := snapProc Γ q) eraseExpr_procs hoff hcf rfl rfl hcg' hgq hl ha
    obtain ⟨σG', hgb', hoffG, hkG⟩ := globalsBack_on hcg' hgq hoff
      (fun y hy => hE y (glob_entry (callGlobals_sub hy))) hgb
    have h' := CallProc.raised (Γ := withS Γ) (md := md)
      (s := ⟨⟨σt, s.env.factory⟩, s.heap, s.exn, Tt⟩) (hfp hfq) (by rw [isAbstract_S]; exact habs)
      hcf' hs₀ (fun hn' pre hpre hfr => by rw [eraseExpr_procs]; exact hnu hn' pre hpre hfr) hrb'
      hnd hgb'
    rw [requiresEvents_S, entryChecks_S (hH.snapOK hq) (Γ' := withS Γ) rfl, hce] at h'
    exact ⟨_, _, h', EvRel.append (EvRel.refl _) hev, rfl, hEh, rfl, hoffG,
      fun y hy => hkG y fun hm => hgq y hm hy,
      fun y hy => globalsBack_keep hgb y fun hm => hgq y hm hy, rfl, rfl⟩
  · intro s lhs n args md q σ₀ σ₁ outs σG σ' h' hfq habs hcf hs₀ hhav hh hgr hs₁ hnd hrd hgb hrel
      hup ann hca hg hf ht G t htf hth hte hoff hl ha hcg
    have hgq := hcg q hfq
    have hcg' : callGlobals (withS Γ) (snapProc Γ q) = callGlobals Γ q := callGlobals_S _ _
    obtain ⟨⟨σt, ft⟩, ht₀, et, Tt⟩ := t
    dsimp only at htf hth hte hoff ⊢
    subst htf hth hte
    have hcf' := callFrame_off (p' := snapProc Γ q) eraseExpr_procs hoff hcf rfl rfl hcg' hgq hl ha
    obtain ⟨σG', hgb', hoffG, hkG⟩ := globalsBack_off hcg' hgq hoff (fun _ _ => rfl) hgb
    obtain ⟨σ'', hup', hoff', hk''⟩ := updateStates_off hoffG hup hl
    have h'' := CallProc.abstract (Γ := withS Γ) (md := md)
      (s := ⟨⟨σt, s.env.factory⟩, s.heap, s.exn, Tt⟩) (hfp hfq) (by rw [isAbstract_S]; exact habs)
      hcf' hs₀ hhav hh (by rw [cortexGrows_procs harr]; exact hgr) hs₁ hnd hrd hgb'
      (storedTys_off hoffG hrel hl) hup'
    rw [requiresEvents_S, entryChecks_S (hH.snapOK (hmem hfq)) (Γ' := withS Γ) rfl, hce,
      assumeEnsuresEvents_S] at h''
    refine ⟨_, _, h'', EvRel.refl _, rfl, rfl, rfl, hoff', fun y hy => ?_, fun y hy => ?_, rfl,
      rfl⟩
    · exact (hk'' y fun hm => hl y hm hy).trans (hkG y fun hm => hgq y hm hy)
    · exact (updateStates_keep hup y fun hm => hl y hm hy).trans
        (globalsBack_keep hgb y fun hm => hgq y hm hy)
  -- RunBody
  · intro q b s₀ evs sE hb htr ih b' hb' hq hf ht hent
    cases hb.symm.trans hb'
    have hn₀ := atBlock_run_noExn htr (.inl rfl)
    have hc₀ : CConfig.Typed Γ f (declAnn Γ q b)
        (.atBlock ((procFrame Γ q b).cfg Γ) b.cfg.entry s₀) := ⟨hfrty hq hb Γ, hf, ht⟩
    have hfr : FrOK Γ q b (procFrame Γ q b) := ⟨rfl, rfl, rfl⟩
    cases hn : (snapLabels b).isEmpty
    · have hok := hH.snapOK hq b hb hn
      obtain ⟨t₀, hd, hst⟩ := decls_run hvar hok hb hfr (hent hn) hf ht
      obtain ⟨c₁', evs', htr', hev, hc⟩ := ih q b _ (.atBlock ((frS Γ q b (procFrame Γ q b)).cfg Γ)
        b.cfg.entry t₀) hq hb hfr
        ((cfgR_snap hn).2 ⟨rfl, rfl, rfl, hst⟩)
        hn₀ hc₀
      rw [cfgR_snap hn] at hc
      rcases c₁' with _ | _ | sE' | _ <;> simp only [SnapCfg] at hc
      refine ⟨[] ++ evs', _, .returned (snapProc_snap hb hn) ?_, by rw [List.nil_append]; exact hev,
        resR_ret hn hc⟩
      rw [procFrame_S hH hq]
      exact ReflTransTrace.trans _ hd htr'
    · obtain ⟨c₁', evs', htr', hev, hc⟩ := ih q b _ (.atBlock ((procFrame Γ q b).cfg Γ)
        b.cfg.entry s₀) hq hb hfr ((cfgR_plain hn).2 rfl) hn₀ hc₀
      rw [cfgR_plain hn] at hc
      subst hc
      refine ⟨evs', _, .returned (snapProc_plain hb hn) ?_, hev, resR_plain hn _⟩
      rw [procFrame_S hH hq]
      exact htr'
  · intro q b s₀ evs sE v hb htr ih b' hb' hq hf ht hent
    cases hb.symm.trans hb'
    have hn₀ := atBlock_run_noExn htr (.inr ⟨_, rfl⟩)
    have hc₀ : CConfig.Typed Γ f (declAnn Γ q b)
        (.atBlock ((procFrame Γ q b).cfg Γ) b.cfg.entry s₀) := ⟨hfrty hq hb Γ, hf, ht⟩
    have hfr : FrOK Γ q b (procFrame Γ q b) := ⟨rfl, rfl, rfl⟩
    cases hn : (snapLabels b).isEmpty
    · have hok := hH.snapOK hq b hb hn
      obtain ⟨t₀, hd, hst⟩ := decls_run hvar hok hb hfr (hent hn) hf ht
      obtain ⟨c₁', evs', htr', hev, hc⟩ := ih q b _ (.atBlock ((frS Γ q b (procFrame Γ q b)).cfg Γ)
        b.cfg.entry t₀) hq hb hfr
        ((cfgR_snap hn).2 ⟨rfl, rfl, rfl, hst⟩)
        hn₀ hc₀
      rw [cfgR_snap hn] at hc
      rcases c₁' with _ | _ | _ | ⟨sE', v'⟩ <;> simp only [SnapCfg] at hc
      obtain ⟨rfl, hc⟩ := hc
      refine ⟨[] ++ evs', _, .raised (snapProc_snap hb hn) ?_, by rw [List.nil_append]; exact hev,
        resR_rai hn hc⟩
      rw [procFrame_S hH hq]
      exact ReflTransTrace.trans _ hd htr'
    · obtain ⟨c₁', evs', htr', hev, hc⟩ := ih q b _ (.atBlock ((procFrame Γ q b).cfg Γ)
        b.cfg.entry s₀) hq hb hfr ((cfgR_plain hn).2 rfl) hn₀ hc₀
      rw [cfgR_plain hn] at hc
      subst hc
      refine ⟨evs', _, .raised (snapProc_plain hb hn) ?_, hev, resR_plain hn _⟩
      rw [procFrame_S hH hq]
      exact htr'
  -- ReflTransTrace
  · exact fun c p b fr c' _ _ _ hc _ _ => ⟨c', [], .refl _, .nil, hc⟩
  · intro x e y r z hs _ ih ih' p b fr c' hp hb hfr hc hn hty
    obtain ⟨d₁, evs₁, h₁, hev₁, hc₁⟩ := ih p b fr c' hp hb hfr hc hn hty
    obtain ⟨d₂, evs₂, h₂, hev₂, hc₂⟩ := ih' p b fr d₁ hp hb hfr hc₁ hs.noExn
      (htrace (rtt_single hs) _ hn hty)
    exact ⟨d₂, evs₁ ++ evs₂, ReflTransTrace.trans _ h₁ h₂, hev₁.append hev₂, hc₂⟩
  -- StepCortex
  · exact fun _ ih => ih
  · intro cfg lab c cs tr s s₁ v evs ty hh blk _ hx hty' hl hhf hvs ih p b fr c' hp hb hfr hc _ hty
    obtain ⟨hcf, hcs, hf, ht⟩ := hty
    cases hsn : (snapLabels b).isEmpty
    · have hok := hH.snapOK hp b hb hsn
      simp only [cfgR_snap hsn] at hc
      rcases c' with _ | ⟨g', lab', ds, tr', st⟩ | _ | _ <;> simp only [SnapCfg] at hc
      obtain ⟨rfl, -, -⟩ := hc
      obtain ⟨B', -, -, hB, -⟩ := fetch_snap hok hfr hl s
      simp [IBlock.handlerFor?, hB] at hhf
    · simp only [cfgR_plain hsn] at hc ⊢
      subst hc
      obtain ⟨evs', hev', hrel⟩ := (ih _ (hcs c (.head _)) hcf.globals hf ht).1
      exact ⟨_, _, rtt_single (.cmd_caught hev' hx hty' hl
        (by rw [handlerFor_procs]; exact hhf) hvs),
        hrel, rfl⟩
  · intro cfg lab c cs tr s s₁ v evs ty th blk hev hx hty' hl hhf hth ih p b fr c' hp hb hfr hc hn
      hty
    obtain ⟨hcf, hcs, hf, ht⟩ := hty
    have hA := ih _ (hcs c (.head _)) hcf.globals hf ht
    cases hsn : (snapLabels b).isEmpty
    · have hok := hH.snapOK hp b hb hsn
      simp only [cfgR_snap hsn] at hc ⊢
      rcases c' with _ | ⟨g', lab', ds, tr', st⟩ | _ | _ <;> simp only [SnapCfg] at hc
      obtain ⟨rfl, rfl, hc⟩ := hc
      have hs0 : s.exn = none := hn
      rcases hc with ⟨-, -, -, -, -, -, -, has⟩ | ⟨rfl, rfl, hst, hib⟩
      · obtain ⟨l, e, md, rfl⟩ := has c (.head _)
        rw [exn_keep hev (.inr ⟨_, rfl⟩), hs0] at hx; cases hx
      · obtain ⟨B', hB', -, -, hB'h, hB'th, -⟩ := fetch_snap hok hfr hl s
        rcases inB_head hok hib with ⟨hpl, ds', rfl, -⟩ | ⟨-, -, -, -, -, -, -, hcls, -⟩
        · obtain ⟨t₁, evs', hev', hrel, hag₁, -⟩ := hA.2 _ _ _ st hok.globals hpl hst.toSnapAg
          exact ⟨_, _, rtt_single (.cmd_uncaught_throws hev' (hag₁.exn.trans hx)
            (by rw [hst.factory]; exact hty') hB' (by simp [IBlock.handlerFor?, hB'h])
            (hB'th.trans hth)), hrel, rfl, hag₁⟩
        · exfalso
          rcases hcls with ⟨l, md, rfl⟩ | ⟨e, he⟩ | ⟨x, t', e, md, rfl, -⟩
          · rw [exn_keep hev (.inl ⟨_, _, rfl⟩), hs0] at hx; cases hx
          · rw [exn_keep hev (.inr (checkCond_cmd he)), hs0] at hx; cases hx
          · rw [exn_keep hev (.inr ⟨_, rfl⟩), hs0] at hx; cases hx
    · simp only [cfgR_plain hsn] at hc ⊢
      subst hc
      obtain ⟨evs', hev', hrel⟩ := hA.1
      exact ⟨_, _, rtt_single (.cmd_uncaught_throws hev' hx hty' hl
        (by rw [handlerFor_procs]; exact hhf) hth), hrel, rfl⟩
  · intro cfg lab c cs tr s s₁ v evs ty blk hev hx hty' hl hhf hth ih p b fr c' hp hb hfr hc hn hty
    obtain ⟨hcf, hcs, hf, ht⟩ := hty
    have hA := ih _ (hcs c (.head _)) hcf.globals hf ht
    cases hsn : (snapLabels b).isEmpty
    · have hok := hH.snapOK hp b hb hsn
      simp only [cfgR_snap hsn] at hc ⊢
      rcases c' with _ | ⟨g', lab', ds, tr', st⟩ | _ | _ <;> simp only [SnapCfg] at hc
      obtain ⟨rfl, rfl, hc⟩ := hc
      have hs0 : s.exn = none := hn
      rcases hc with ⟨-, -, -, -, -, -, -, has⟩ | ⟨rfl, rfl, hst, hib⟩
      · obtain ⟨l, e, md, rfl⟩ := has c (.head _)
        rw [exn_keep hev (.inr ⟨_, rfl⟩), hs0] at hx; cases hx
      · obtain ⟨B', hB', -, -, hB'h, hB'th, -⟩ := fetch_snap hok hfr hl s
        rcases inB_head hok hib with ⟨hpl, ds', rfl, -⟩ | ⟨-, -, -, -, -, -, -, hcls, -⟩
        · obtain ⟨t₁, evs', hev', hrel, hag₁, -⟩ := hA.2 _ _ _ st hok.globals hpl hst.toSnapAg
          refine ⟨_, _, rtt_single (.cmd_uncaught_nothrows hev' (hag₁.exn.trans hx)
            (by rw [hst.factory]; exact hty') hB' (by simp [IBlock.handlerFor?, hB'h])
            (hB'th.trans hth)), hrel.append ?_, hag₁.withExn none⟩
          rw [uncaughtEvents_S, hag₁.factory]; exact evRel_uncaught _ _ _ _ _
        · exfalso
          rcases hcls with ⟨l, md, rfl⟩ | ⟨e, he⟩ | ⟨x, t', e, md, rfl, -⟩
          · rw [exn_keep hev (.inl ⟨_, _, rfl⟩), hs0] at hx; cases hx
          · rw [exn_keep hev (.inr (checkCond_cmd he)), hs0] at hx; cases hx
          · rw [exn_keep hev (.inr ⟨_, rfl⟩), hs0] at hx; cases hx
    · simp only [cfgR_plain hsn] at hc ⊢
      subst hc
      obtain ⟨evs', hev', hrel⟩ := hA.1
      exact ⟨_, _, rtt_single (.cmd_uncaught_nothrows hev' hx hty' hl
        (by rw [handlerFor_procs]; exact hhf) hth),
        hrel.append (by rw [uncaughtEvents_S]; exact EvRel.refl _), rfl⟩
  · intro cfg lab lhs args md cs tr s q a n x ty pre y w σ' hfq hin ha hna hpre hun hl hst' hsafe hu
      p b fr c' hp hb hfr hc _ _
    have hev : unwrapEvent (withS Γ) = unwrapEvent Γ := by
      funext; simp only [unwrapEvent, eraseExpr_procs]
    have hun' : ∀ f', UnwrapFails Γ f' x n pre → UnwrapFails (withS Γ) f' x n pre := fun _ h => by
      simp only [UnwrapFails, eraseExpr_procs] at h ⊢; exact h
    cases hsn : (snapLabels b).isEmpty
    · have hok := hH.snapOK hp b hb hsn
      simp only [cfgR_snap hsn] at hc ⊢
      rcases c' with _ | ⟨g', lab', ds, tr', st⟩ | _ | _ <;> simp only [SnapCfg] at hc
      obtain ⟨rfl, rfl, hc⟩ := hc
      rcases hc with ⟨-, -, -, -, -, -, -, has⟩ | ⟨rfl, rfl, hst, hib⟩
      · obtain ⟨_, _, _, h'⟩ := has _ (.head _); cases h'
      · rcases inB_head hok hib with ⟨hpl, ds', rfl, hcont⟩ | ⟨-, -, -, -, -, -, -, hcls, -⟩
        · obtain ⟨hlg, han⟩ := plainOK_call hpl
          subst hl ha
          have hy : ¬ GH y := hlg y (.head _)
          have hca : ceval (withS Γ) st.env.factory st.env.store a = some n := by
            rw [ceval_procs, hst.factory]
            exact (eval_off hst.store fun z hz => nameOK_notGH (han a (.head _) z hz)).trans hna
          obtain ⟨hys, rfl⟩ := CopyAssignedInputs.updateState_eq hu
          have hyt : st.env.store y = s.env.store y := hst.store y hy
          obtain ⟨w₀, hw₀⟩ := Option.isSome_iff_exists.1 hys
          have hag₁ : SnapAg (snapLabels b)
              ⟨{ s.env with store := s.env.store.update y w }, s.heap, none, s.times⟩
              ⟨{ st.env with store := st.env.store.update y w }, st.heap, none, st.times⟩ :=
            ⟨hst.factory, hst.heap, rfl, Off.update hst.store y w, hst.entry, hst.tsnap, hst.ssnap,
              fun z hz => by
                have hzy : z ≠ y := fun h => hy (h ▸ hz)
                simp [SemanticStore.update, hzy, hst.sfree z hz]⟩
          refine ⟨_, _, rtt_single (.unwrapNull (hfp hfq) hin rfl hca hpre
            (hun' st.env.factory (by rw [hst.factory]; exact hun)) rfl
            (by rw [hst.factory]; exact CopyAssignedInputs.storedTy_at hst' hyt)
            (by rw [hst.factory, hst.heap]; exact hsafe)
            (CopyAssignedInputs.updateState_update w (hyt.trans hw₀))),
            by rw [hev, hst.factory]; exact EvRel.refl _, snapCfg_in ⟨rfl, rfl, ?_, ?_⟩⟩
          · exact snapSt_plain hst hag₁ rfl (fun z hz => by
              have hzy : z ≠ y := fun h => hy (h ▸ hz)
              simp [SemanticStore.update, hzy]) rfl (fun r _ => update_isSome w hys r.2)
          · exact hcont _ (fun z _ hz => (update_isSome w hys z).trans hz) (fun _ _ _ _ h => nomatch h)
        · exfalso
          rcases hcls with ⟨_, _, ⟨⟩⟩ | ⟨_, ⟨⟩⟩ | ⟨_, _, _, _, ⟨⟩, -⟩
    · simp only [cfgR_plain hsn] at hc ⊢
      subst hc
      refine ⟨_, _, rtt_single (.unwrapNull (hfp hfq) hin ha (by rw [ceval_procs]; exact hna) hpre
        (hun' _ hun) hl hst' hsafe hu), ?_, rfl⟩
      rw [hev]; exact EvRel.refl _
  -- StepCFGGeneric
  · intro cfg lab f₀ m B hl p b fr c' hp hb hfr hc _ _
    cases hsn : (snapLabels b).isEmpty
    · have hok := hH.snapOK hp b hb hsn
      simp only [cfgR_snap hsn] at hc ⊢
      rcases c' with ⟨g', lab', st⟩ | _ | _ | _ <;> simp only [SnapCfg] at hc
      obtain ⟨rfl, rfl, rfl, hst⟩ := hc
      obtain ⟨B', hB', htr', -, -, -, hinb⟩ := fetch_snap hok hfr hl ⟨⟨m.1, f₀⟩, m.2.1, none, m.2.2⟩
      exact ⟨_, _, rtt_single (stepFetch hB' hst.exn), .nil, snapCfg_in ⟨rfl, htr', hst, hinb⟩⟩
    · simp only [cfgR_plain hsn] at hc ⊢
      subst hc
      exact ⟨_, _, rtt_single (.base (.fetch hl)), .nil, rfl⟩
  · intro cfg lab c cs tr f₀ m m' evs hev ih p b fr c' hp hb hfr hc _ hty
    have hev : EvalIRCmd Γ ⟨⟨m.1, f₀⟩, m.2.1, none, m.2.2⟩ c ⟨⟨m'.1, f₀⟩, m'.2.1, none, m'.2.2⟩
      evs := hev
    obtain ⟨hcf, hcs, hf, ht⟩ := hty
    have hA := ih _ (hcs c (.head _)) hcf.globals hf ht
    cases hsn : (snapLabels b).isEmpty
    · have hok := hH.snapOK hp b hb hsn
      simp only [cfgR_snap hsn] at hc ⊢
      rcases c' with _ | ⟨g', lab', ds, tr', st⟩ | _ | _ <;> simp only [SnapCfg] at hc
      obtain ⟨rfl, rfl, hc⟩ := hc
      rcases hc with ⟨rfl, rfl, rfl, rfl, rfl, rfl, he, has⟩ | ⟨rfl, rfl, hst, hib⟩
      · obtain ⟨l, e, md, rfl⟩ := has c (.head _)
        have h₁ := assume_eq hev
        obtain ⟨evs', hev', hrel⟩ := hA.1
        exact ⟨_, _, rtt_single (stepCmd hev' rfl rfl), hrel,
          snapCfg_pre ⟨rfl, rfl, rfl, rfl, rfl, rfl, by rw [h₁]; exact he, fun c hc => has c (.tail _ hc)⟩⟩
      · rcases inB_head hok hib with ⟨hpl, ds', rfl, hcont⟩ |
          ⟨lb, hlb, hcm, hck, ds', rfl, hloc, hcls, hcont⟩
        · obtain ⟨t₁, evs', hev', hrel, hag₁, hgk, hts, -⟩ :=
            hA.2 _ _ _ st hok.globals hpl hst.toSnapAg
          exact ⟨_, _, rtt_single (stepCmd hev' (hag₁.exn.trans hst.exn.symm) hst.exn), hrel,
            snapCfg_in ⟨rfl, rfl, snapSt_plain hst hag₁ hts hgk rfl (plain_isSome hok hst hpl hev),
              hcont _ (fun y hy hs => evalIRCmd_isSome_mono hev hy hs)
                (fun y t e md hc => by subst hc; exact (init_facts hpl hev).2)⟩⟩
        · rcases hcls with ⟨l, md, rfl⟩ | ⟨e, he⟩ | ⟨x, ty, e, md, rfl, hxe, -, -, hpl'⟩
          · obtain ⟨hs₁, rfl⟩ := snapshot_eq hev
            obtain ⟨t₁, htr, hst₁⟩ := snap_step hvar hok hb hst ht hf rfl (mem_snapLabels hlb hcm)
              md fun r hr hrl => by
                by_cases hre : r.2 ∈ entryVars Γ p
                · exact hst.entb r hr hre
                · exact hloc l md rfl r hr hrl hre
            exact ⟨_, _, htr, .nil, snapCfg_in ⟨rfl, rfl, by rw [hs₁]; exact hst₁,
              hcont _ (fun y hy hs => evalIRCmd_isSome_mono hev hy hs) (fun _ _ _ _ h => nomatch h)⟩⟩
          · obtain ⟨hs₁, c'', evs', hK, hev', hrel⟩ := check_step hok hst ht hf hlb hcm he hev
            rw [hK]
            exact ⟨_, _, rtt_single (stepCmd hev' rfl hst.exn), hrel, snapCfg_in ⟨rfl, rfl,
              by rw [hs₁]; exact hst, hcont _ (fun y hy hs => evalIRCmd_isSome_mono hev hy hs)
                (fun y t e' md h => by subst h; simp [checkCond?] at he)⟩⟩
          · have ht₁ := hcmdty hev (hcs _ (.head _)) hcf.globals hf ht
            obtain ⟨t₁, evs', htr, hrel, hst₁⟩ :=
              rinit_step hvar hok hb hst hf rfl hxe hck hpl' hev ht₁
            exact ⟨_, _, htr, hrel, snapCfg_in ⟨rfl, rfl, hst₁,
              hcont _ (fun y hy hs => evalIRCmd_isSome_mono hev hy hs)
                (fun y t e' md' h => by cases h; exact (init_facts hpl' hev).2)⟩⟩
    · simp only [cfgR_plain hsn] at hc ⊢
      subst hc
      obtain ⟨evs', hev', hrel⟩ := hA.1
      exact ⟨_, _, rtt_single (stepCmd hev' rfl rfl), hrel, rfl⟩
  · intro cfg lab e lt lf md f₀ m hcond p b fr c' hp hb hfr hc _ hty
    obtain ⟨-, -, hf, ht⟩ := hty
    cases hsn : (snapLabels b).isEmpty
    · have hok := hH.snapOK hp b hb hsn
      simp only [cfgR_snap hsn] at hc ⊢
      rcases c' with _ | ⟨g', lab', ds, tr', st⟩ | _ | _ <;> simp only [SnapCfg] at hc
      obtain ⟨rfl, rfl, hc⟩ := hc
      rcases hc with ⟨rfl, rfl, htr, rfl, rfl, rfl, he, -⟩ | ⟨rfl, rfl, hst, hib⟩
      · simp only [TransferCmd.jump_eq_condGoto, TransferCmd.condGoto.injEq] at htr
        obtain ⟨rfl, rfl, -, rfl⟩ := htr
        obtain ⟨t₀, hd, hst⟩ := decls_run hvar hok hb hfr he hf ht
        have hj : StepCortex (withS Γ) (EvalIRCmd (withS Γ)) (.inBlock ((frS Γ p b fr).cfg Γ)
            snapEntry [] (.jump snapEntry) ⟨⟨m.1, f₀⟩, m.2.1, none, m.2.2⟩) []
            (.atBlock ((frS Γ p b fr).cfg Γ) snapEntry ⟨⟨m.1, f₀⟩, m.2.1, none, m.2.2⟩) :=
          stepGoto (b := true) ((Core.coreEvaluator_WellFormedSemanticEvalVal _).eval_tt _) rfl
        exact ⟨_, _, .step _ _ _ _ _ hj hd, .nil, ⟨rfl, rfl, rfl, hst⟩⟩
      · obtain ⟨rfl, blk, hlk, htb⟩ := inB_nil hib
        have hg := hok.guards _ (List.mem_of_lookup_eq_some hlk) e
          (by rw [htb]; simp [TransferCmd.guards, ExprOrNondet.toList])
        have hce' : ceval (withS Γ) st.env.factory st.env.store e = ceval Γ f₀ m.1 e := by
          rw [ceval_procs, hst.factory]
          exact eval_off hst.store fun y hy => nameOK_notGH (hg y hy)
        exact ⟨_, _, rtt_single (stepGoto (b := true) (by rw [hce', hst.factory]; exact hcond)
          hst.exn), .nil, ⟨rfl, rfl, rfl, hst⟩⟩
    · simp only [cfgR_plain hsn] at hc ⊢
      subst hc
      exact ⟨_, _, rtt_single (.base (.goto_true (by
        simp only [cortexGuard, ceval_procs]; exact hcond))), .nil, rfl⟩
  · intro cfg lab e lt lf md f₀ m hcond p b fr c' hp hb hfr hc _ hty
    obtain ⟨-, -, hf, ht⟩ := hty
    cases hsn : (snapLabels b).isEmpty
    · have hok := hH.snapOK hp b hb hsn
      simp only [cfgR_snap hsn] at hc ⊢
      rcases c' with _ | ⟨g', lab', ds, tr', st⟩ | _ | _ <;> simp only [SnapCfg] at hc
      obtain ⟨rfl, rfl, hc⟩ := hc
      rcases hc with ⟨rfl, rfl, htr, rfl, rfl, rfl, he, -⟩ | ⟨rfl, rfl, hst, hib⟩
      · simp only [TransferCmd.jump_eq_condGoto, TransferCmd.condGoto.injEq] at htr
        obtain ⟨rfl, -, rfl, rfl⟩ := htr
        obtain ⟨t₀, hd, hst⟩ := decls_run hvar hok hb hfr he hf ht
        have hj : StepCortex (withS Γ) (EvalIRCmd (withS Γ)) (.inBlock ((frS Γ p b fr).cfg Γ)
            snapEntry [] (.jump snapEntry) ⟨⟨m.1, f₀⟩, m.2.1, none, m.2.2⟩) []
            (.atBlock ((frS Γ p b fr).cfg Γ) snapEntry ⟨⟨m.1, f₀⟩, m.2.1, none, m.2.2⟩) :=
          stepGoto (b := true) ((Core.coreEvaluator_WellFormedSemanticEvalVal _).eval_tt _) rfl
        exact ⟨_, _, .step _ _ _ _ _ hj hd, .nil, ⟨rfl, rfl, rfl, hst⟩⟩
      · obtain ⟨rfl, blk, hlk, htb⟩ := inB_nil hib
        have hg := hok.guards _ (List.mem_of_lookup_eq_some hlk) e
          (by rw [htb]; simp [TransferCmd.guards, ExprOrNondet.toList])
        have hce' : ceval (withS Γ) st.env.factory st.env.store e = ceval Γ f₀ m.1 e := by
          rw [ceval_procs, hst.factory]
          exact eval_off hst.store fun y hy => nameOK_notGH (hg y hy)
        exact ⟨_, _, rtt_single (stepGoto (b := false) (by rw [hce', hst.factory]; exact hcond)
          hst.exn), .nil, ⟨rfl, rfl, rfl, hst⟩⟩
    · simp only [cfgR_plain hsn] at hc ⊢
      subst hc
      exact ⟨_, _, rtt_single (.base (.goto_false (by
        simp only [cortexGuard, ceval_procs]; exact hcond))), .nil, rfl⟩
  · intro cfg lab lt lf md f₀ m p b fr c' hp hb hfr hc _ _
    cases hsn : (snapLabels b).isEmpty
    · simp only [cfgR_snap hsn] at hc ⊢
      rcases c' with _ | ⟨g', lab', ds, tr', st⟩ | _ | _ <;> simp only [SnapCfg] at hc
      obtain ⟨rfl, rfl, hc⟩ := hc
      rcases hc with ⟨-, -, htr, -⟩ | ⟨rfl, rfl, hst, hib⟩
      · simp [TransferCmd.jump_eq_condGoto, TransferCmd.nondetGoto, TransferCmd.condGoto] at htr
      · obtain ⟨rfl, -⟩ := inB_nil hib
        exact ⟨_, _, rtt_single (stepNondet true hst.exn), .nil, ⟨rfl, rfl, rfl, hst⟩⟩
    · simp only [cfgR_plain hsn] at hc ⊢
      subst hc
      exact ⟨_, _, rtt_single (.base .nondet_true), .nil, rfl⟩
  · intro cfg lab lt lf md f₀ m p b fr c' hp hb hfr hc _ _
    cases hsn : (snapLabels b).isEmpty
    · simp only [cfgR_snap hsn] at hc ⊢
      rcases c' with _ | ⟨g', lab', ds, tr', st⟩ | _ | _ <;> simp only [SnapCfg] at hc
      obtain ⟨rfl, rfl, hc⟩ := hc
      rcases hc with ⟨-, -, htr, -⟩ | ⟨rfl, rfl, hst, hib⟩
      · simp [TransferCmd.jump_eq_condGoto, TransferCmd.nondetGoto, TransferCmd.condGoto] at htr
      · obtain ⟨rfl, -⟩ := inB_nil hib
        exact ⟨_, _, rtt_single (stepNondet false hst.exn), .nil, ⟨rfl, rfl, rfl, hst⟩⟩
    · simp only [cfgR_plain hsn] at hc ⊢
      subst hc
      exact ⟨_, _, rtt_single (.base .nondet_false), .nil, rfl⟩
  · intro cfg lab md f₀ m p b fr c' hp hb hfr hc _ _
    cases hsn : (snapLabels b).isEmpty
    · simp only [cfgR_snap hsn] at hc ⊢
      rcases c' with _ | ⟨g', lab', ds, tr', st⟩ | _ | _ <;> simp only [SnapCfg] at hc
      obtain ⟨rfl, rfl, hc⟩ := hc
      rcases hc with ⟨-, -, htr, -⟩ | ⟨rfl, rfl, hst, hib⟩
      · simp [TransferCmd.jump_eq_condGoto, TransferCmd.condGoto] at htr
      · obtain ⟨rfl, -⟩ := inB_nil hib
        exact ⟨_, _, rtt_single (stepFinish hst.exn), .nil, hst.toSnapAg⟩
    · simp only [cfgR_plain hsn] at hc ⊢
      subst hc
      exact ⟨_, _, rtt_single (.base .finish), .nil, rfl⟩

end Sim

end -- public section

end Cortex.LowerOld
