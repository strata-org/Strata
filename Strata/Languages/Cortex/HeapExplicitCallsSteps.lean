/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.HeapExplicitCallsFrame
import all Strata.Languages.Cortex.Semantics
import all Strata.Languages.Cortex.SafeRefsProps
import all Strata.Languages.Cortex.Module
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

/-! # The steps of the input simulated by the output's

Each step of a configuration of the input in a running frame is simulated by steps of the
related configuration of the output, in the frame's lowering, to a related configuration.

## Key results

- `CfgGoal`, `cmd_sim`, and a simulation per rule of `StepCortex`.
-/

namespace Cortex.HeapExplicit

open Imperative Lambda Cortex.Sem

public section

/-! ## Helpers -/

/-- The value of an expression whose erasure names no variable with the prefix `$heap` is the
same in the output, from a store that agrees off those names. -/
theorem ceval_lowered {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {f : Fac} {σ σ' : Store}
    {e : Expr} (he : ExprOffHeap (eraseExpr Γ e)) (hσ : OffHeap σ σ') :
    ceval (Program.unordered Γ').ctx f σ' e = ceval (Program.unordered Γ).ctx f σ e := by
  obtain ⟨-, -, hee⟩ := ctx_erase hrun
  simp only [ceval, hee]
  rw [show eraseExpr (Program.unordered Γ).ctx = eraseExpr Γ by
    funext e; unfold eraseExpr; rw [ctx_eraseMono]]
  exact eval_offHeap he hσ

/-- A command checked by the relation is never empty. -/
theorem checkedCmd_ne_nil (Γ : UnorderedProgram) (vars : List (String × String)) (c : IRCmd) :
    checkedCmd Γ vars c ≠ [] := by
  cases c with
  | cmd b =>
    cases b with
    | init x t e md => cases e <;> simp [checkedCmd, checkedBaseCmd]
    | set x e md => cases e <;> simp [checkedCmd, checkedBaseCmd]
    | _ => simp [checkedCmd, checkedBaseCmd]
  | instanceOf => simp only [checkedCmd]; split <;> simp
  | readField => simp only [checkedCmd]; split <;> simp
  | _ => simp [checkedCmd]

/-- No command of the output is related to no command of the input. -/
theorem Rest.nil_inv {Γ Γ' : UnorderedProgram} {vars vars' : List (String × String)}
    {ts : List (String × LMonoTy)} {rv : List String} {K : IRCmd → Prop} {rest' : List IRCmd}
    (h : Rest Γ Γ' vars vars' ts rv K [] rest') : rest' = [] := by
  generalize hn : ([] : List IRCmd) = l at h
  cases h with
  | nil => rfl
  | @lowered c₀ _ _ _ _ _ _ _ _ _ =>
    exact absurd (List.append_eq_nil_iff.mp hn.symm).1 (checkedCmd_ne_nil _ _ c₀)
  | _ => simp at hn

/-- A value with a dynamic class is a reference. -/
theorem semDynType_ref {Γ : UnorderedProgram} {f : Fac} {v : SemValue} {ty : TypeName}
    (h : semDynType Γ f v = some ty) : IsOfTy f v refTy := by
  simp only [semDynType, Option.map_eq_some_iff] at h
  obtain ⟨c, hc, -⟩ := h
  have hc := (List.find?_some hc)
  simp only [decide_eq_true_eq] at hc
  have hr := (apiCall_inv hc.1 (by simp only [List.forall_mem_cons]; exact ⟨rfl, nofun⟩) rfl).1
  cases hr with
  | cons h1 _ =>
    obtain ⟨w, hw, tw⟩ := h1
    exact var_val rfl hw ▸ tw

/-- Binding a variable without the prefix `$heap` to a safe reference, the only value of its
declared type, in both stores keeps related states. -/
theorem SRel.update {Γ : UnorderedProgram} {f : Fac} {ann : Core.Expression.Ident → Option LMonoTy}
    {ts : List (String × LMonoTy)} {rv : List String} {s s' : CState} (hs : SRel Γ f ann ts rv s s')
    (hts : ∀ p ∈ ts, pfx.isPrefixOf p.1) {x : Core.Expression.Ident} (hx : ¬ pfx.isPrefixOf x.name)
    {v : SemValue} (hv : IsOfTy f v refTy) (hsv : SafeRef f s.heap v)
    (hann : ∀ m, ann x = some m → m = refTy) :
    SRel Γ f ann ts rv ⟨{ s.env with store := s.env.store.update x v }, s.heap⟩
      ⟨{ s'.env with store := s'.env.store.update x v }, s'.heap⟩ := by
  obtain ⟨hf, hss, hcl⟩ := hs.safe
  have hne : ∀ y : Core.Expression.Ident, pfx.isPrefixOf y.name → y ≠ x := fun y hy he =>
    hx (he ▸ hy)
  refine ⟨⟨hs.rel.factory, fun y hy => ?_, ?_, fun p hp => ?_, hs.rel.outHeap, hs.rel.outAlloc⟩,
    ⟨hf, hss.update (hf ▸ hsv), hcl⟩, hs.heapTy, fun y hy u hu => ?_, fun y u m hu hm => ?_,
    fun y hy => ?_⟩
  · simp only [SemanticStore.update]; split
    · rfl
    · exact hs.rel.offHeap y hy
  · simp only [SemanticStore.update, hne _ pfx_heapVar, ↓reduceIte]; exact hs.rel.heap
  · simp only [SemanticStore.update, hne (ident p.1) (hts p hp), ↓reduceIte]; exact hs.rel.temps p hp
  · simp only [SemanticStore.update] at hu
    split at hu
    · cases hu; exact hv
    · exact hs.refs y hy u hu
  · simp only [SemanticStore.update] at hu
    split at hu
    · cases hu; subst y; rw [hann m hm]; exact hv
    · exact hs.typed y u m hu hm
  · simp only [SemanticStore.update, hne y hy, ↓reduceIte]; exact hs.noHeap y hy

/-- Related states have final stores that agree on the input's names. -/
theorem SRel.agree {Γ : UnorderedProgram} {f : Fac} {ann : Core.Expression.Ident → Option LMonoTy}
    {ts : List (String × LMonoTy)} {rv : List String} {s s' : CState} (hs : SRel Γ f ann ts rv s s') :
    Imperative.Specification.Transform.EnvStoreAgree s.env s'.env := by
  intro x hx
  have hd : (s.env.store x).isSome := hx x (List.mem_singleton_self x)
  by_cases hp : pfx.isPrefixOf x.name
  · simp [hs.noHeap x hp] at hd
  · exact (hs.rel.offHeap x hp).symm

/-- Events with no counterpart in the input, followed by events related to the input's, are
related to the input's. -/
theorem HTrace.pre {t t' u : List CEvent} (hu : HTrace [] (u.flatMap CEvent.erase))
    (h : HTrace (t.flatMap CEvent.erase) (t'.flatMap CEvent.erase)) :
    HTrace (t.flatMap CEvent.erase) ((u ++ t').flatMap CEvent.erase) := by
  simpa [List.flatMap_append] using hu.append h

/-! ## Commands -/

/-- One step is a run. -/
theorem step_one {A : Type _} {E : Type _} {r : A → List E → A → Prop} {x y : A} {e : List E} (h : r x e y) :
    ReflTransTrace r x e y := by
  simpa using ReflTransTrace.step _ _ _ _ _ h (.refl _)

/-- A command step of the input in a block, from a state related to the output's, after checks
`tl` it shares with the output and before the output's commands `post`: a command that ends
normally is simulated by steps of the output to a related block; a command that raises is
reached by the output, after steps without events but true assumptions and assertions, with
the same command raising the same exception to a related state. -/
theorem cmd_sim {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {f : Fac}
    (hwf : WellFormedSemanticEval (P := Core.Expression) f)
    (hm : HeapApiModel (Program.unordered Γ).ctx f) {refIns refPars : List Core.Expression.Ident}
    {ann : Core.Expression.Ident → Option LMonoTy} {fr fr' : Fr}
    (hok : FrameOK Γ Γ' refIns refPars ann fr fr') {t : Label}
    {tr : DetTransferCmd Label Core.Expression} {s s' s₁ : CState}
    {tl post rest rest' cs : List IRCmd} {c : IRCmd} {o : COutcome} {evs : List CEvent}
    (hs : SRel Γ f ann (bodyTemps Γ fr.body) (bodyRefVars Γ refPars fr.body) s s')
    (hcs : c :: cs = tl ++ rest) (htl : ∀ c ∈ tl, ChkCmd Γ c) (hpost : PostOK Γ' post s')
    (hr : Rest Γ Γ' fr.vars fr'.vars (bodyTemps Γ fr.body) (bodyRefVars Γ refPars fr.body)
      (· ∈ bodyCmds fr.body) rest rest')
    (h : EvalIRCmd (Program.unordered Γ).ctx s c s₁ o evs) (ih : CmdGoal Γ Γ' f s c s₁ o evs) :
    (o = .normal → ∃ s₁' evs' tl₁ post₁ rest₁ rest₁',
      ReflTransTrace (StepCortex (Program.unordered Γ').ctx (EvalIRCmd (Program.unordered Γ').ctx))
        (.inBlock fr' t (tl ++ post ++ rest') tr s') evs'
        (.inBlock fr' t (tl₁ ++ post₁ ++ rest₁') tr s₁') ∧
      HTrace (evs.flatMap CEvent.erase) (evs'.flatMap CEvent.erase) ∧ cs = tl₁ ++ rest₁ ∧
      (∀ c ∈ tl₁, ChkCmd Γ c) ∧ PostOK Γ' post₁ s₁' ∧
      Rest Γ Γ' fr.vars fr'.vars (bodyTemps Γ fr.body) (bodyRefVars Γ refPars fr.body)
        (· ∈ bodyCmds fr.body) rest₁ rest₁' ∧
      SRel Γ f ann (bodyTemps Γ fr.body) (bodyRefVars Γ refPars fr.body) s₁ s₁') ∧
    (∀ v, o = .exn v → ∃ s₀' evs₀ cs₀' s₁' evs',
      ReflTransTrace (StepCortex (Program.unordered Γ').ctx (EvalIRCmd (Program.unordered Γ').ctx))
        (.inBlock fr' t (tl ++ post ++ rest') tr s') evs₀ (.inBlock fr' t (c :: cs₀') tr s₀') ∧
      HTrace [] (evs₀.flatMap CEvent.erase) ∧
      EvalIRCmd (Program.unordered Γ').ctx s₀' c s₁' (.exn v) evs' ∧
      HTrace (evs.flatMap CEvent.erase) (evs'.flatMap CEvent.erase) ∧
      SRel Γ f ann (bodyTemps Γ fr.body) (bodyRefVars Γ refPars fr.body) s₁ s₁' ∧
      SafeRef f s₁.heap v ∧ s₀'.env.factory = f) := by
  have hp := run_predOff hrun
  have hf : s'.env.factory = s.env.factory := hs.rel.factory
  have hsf : s.env.factory = f := hs.safe.1
  have hpfx : ∀ p ∈ bodyTemps Γ fr.body, pfx.isPrefixOf p.1 := fun p hp => (hok.temps p hp).1
  cases tl with
  | cons c₁ tl' =>
    simp only [List.cons_append, List.cons.injEq] at hcs
    obtain ⟨rfl, rfl⟩ := hcs
    obtain ⟨rfl, rfl, evs', he, hev⟩ := check_step hrun (htl c (.head _)) h hf hs.rel.offHeap
    refine ⟨fun _ => ⟨s', evs', tl', post, rest, rest', ?_, hev, rfl,
      fun c hc => htl c (.tail _ hc), hpost, hr, hs⟩, fun _ h => nomatch h⟩
    exact step_one (StepCortex.base (.step_cmd he))
  | nil =>
    simp only [List.nil_append] at hcs ⊢
    obtain ⟨evp, hrp, hhp⟩ := hpost
    have hfl := hrp.steps fr' t rest' tr
    cases hr with
    | nil => cases hcs
    | check hc hr' =>
      simp only [List.cons.injEq] at hcs
      obtain ⟨rfl, rfl⟩ := hcs
      obtain ⟨rfl, rfl, evs', he, hev⟩ := check_step hrun hc h hf hs.rel.offHeap
      refine ⟨fun _ => ⟨s', evp ++ evs', [], [], _, _, ?_, HTrace.pre hhp hev, rfl, nofun,
        ⟨[], .nil, .nil⟩, hr', hs⟩, fun _ h => nomatch h⟩
      exact ReflTransTrace.trans _ hfl (by simpa using step_one (StepCortex.base (.step_cmd he)))
    | @lowered c₀ cs₀ rest₁ rest₁' hK hk hoff htc hlow hr' =>
      obtain ⟨c', tail, hck⟩ : ∃ c' tail, checkedCmd (Program.unordered Γ).ctx fr.vars c₀ =
          c' :: tail := by
        cases hc : checkedCmd (Program.unordered Γ).ctx fr.vars c₀ with
        | nil => exact absurd hc (checkedCmd_ne_nil _ _ _)
        | cons c' tail => exact ⟨c', tail, rfl⟩
      rw [hck, List.cons_append, List.cons.injEq] at hcs
      obtain ⟨rfl, rfl⟩ := hcs
      obtain ⟨lb, hlb, hc₀⟩ := List.mem_flatMap.mp hK
      obtain ⟨rfl, htail, pre, post₂, s₁', evs', heq, hrun', hev, hs₁, hpost₂⟩ :=
        local_step hrun hp hwf hm fr' t tr hok.rel.vars hpfx hk hoff hlow htc hck
          (fun x t e md he hx => hok.rel.initsTyped lb hlb x t e md (he ▸ hc₀) hx)
          (fun x t e md he => hok.inits c₀ hK x t e md he) h hs
      refine ⟨fun _ => ⟨s₁', evp ++ evs', tail, post₂, rest₁, rest₁', ?_, HTrace.pre hhp hev, rfl,
        htail, hpost₂, hr', hs₁⟩, fun _ h => nomatch h⟩
      refine ReflTransTrace.trans _ hfl ?_
      rw [heq, List.append_assoc, List.append_assoc]
      simpa [List.append_assoc] using hrun'.steps fr' t (tail ++ post₂ ++ rest₁') tr
    | @new x k md rest₁ rest₁' hx hnt hr' =>
      simp only [List.cons.injEq] at hcs
      obtain ⟨rfl, rfl⟩ := hcs
      obtain ⟨rfl, s₁', evs', hrun', hev, hs₁⟩ :=
        new_step hrun hwf hm fr' t tr fr'.vars hpfx hnt hx h hs
      refine ⟨fun _ => ⟨s₁', evp ++ evs', [], [], _, _, ?_, HTrace.pre hhp hev, rfl,
        nofun, ⟨[], .nil, .nil⟩, hr', hs₁⟩, fun _ h => nomatch h⟩
      exact ReflTransTrace.trans _ hfl (by simpa using hrun'.steps fr' t _ tr)
    | @call c₂ post₁ post₁' rest₁ rest₁' hK hcc hoff hpc hpeq hr' =>
      simp only [List.cons.injEq, List.cons_append] at hcs
      obtain ⟨rfl, rfl⟩ := hcs
      obtain ⟨s₁', evs', he, hev, hs₁, hexn⟩ := ih hcc ann _ _ s' hs hok.temps hoff hok.gref
        hok.gann (hok.typed c hK)
      have hpe := hpeq _ _ _ _ h
      subst post₁'
      refine ⟨fun ho => ⟨s₁', evp ++ evs', post₁, [], rest₁, rest₁', ?_, HTrace.pre hhp hev, rfl,
        hpc, ⟨[], .nil, .nil⟩, hr', hs₁⟩, fun v ho => ⟨s', evp, post₁ ++ rest₁', s₁', evs',
        by simpa using hfl, hhp, ho ▸ he, hev, hs₁, hexn v ho, hf.trans hsf⟩⟩
      subst ho
      exact ReflTransTrace.trans _ hfl (by simpa using step_one (StepCortex.base (.step_cmd he)))
    | @throw e md rest₁ rest₁' hoff hr' =>
      simp only [List.cons.injEq] at hcs
      obtain ⟨rfl, rfl⟩ := hcs
      cases h with
      | @throw _ _ _ v hv hsv =>
        refine ⟨nofun, fun v' ho => ?_⟩
        cases ho
        have hv' : ceval (Program.unordered Γ').ctx s'.env.factory s'.env.store e = some v := by
          rw [ceval_lowered hrun (hoff.1 e (by simp [IRCmd.exprs])) hs.rel.offHeap, hf]; exact hv
        have hsv' : SafeRef s'.env.factory s'.heap v := fun hr =>
          (hsv (hf ▸ hr)).imp (hf ▸ ·) fun ha => hf ▸ (hs.rel.outAlloc v (hf ▸ hr)).mpr ha
        exact ⟨s', evp, rest₁', s', [], by simpa using hfl, hhp, .throw hv' hsv', .nil, hs,
          hsf ▸ hsv, hf.trans hsf⟩

/-! ## Configurations -/

/-- A run of the input from `c` to `c₂` with the events `evs` is simulated, in every running
frame `fr` whose lowering is `fr'` (`FrameOK`), by a run of the output from a related
configuration to a related one. -/
@[expose] def CfgGoal (Γ Γ' : UnorderedProgram) (f : Fac) (c : CConfig) (evs : List CEvent)
    (c₂ : CConfig) : Prop :=
  ∀ refIns refPars ann fr fr', FrameOK Γ Γ' refIns refPars ann fr fr' → ∀ c',
    CfgRel Γ Γ' f refPars ann fr fr' c c' → ∃ c₂' evs',
      ReflTransTrace (StepCortex (Program.unordered Γ').ctx (EvalIRCmd (Program.unordered Γ').ctx))
        c' evs' c₂' ∧
      HTrace (evs.flatMap CEvent.erase) (evs'.flatMap CEvent.erase) ∧
      CfgRel Γ Γ' f refPars ann fr fr' c₂ c₂'

/-- The empty run is simulated by the empty run. -/
theorem CfgGoal.refl {Γ Γ' : UnorderedProgram} {f : Fac} (c : CConfig) : CfgGoal Γ Γ' f c [] c :=
  fun _ _ _ _ _ _ c' h => ⟨c', [], .refl _, .nil, h⟩

/-- Simulated runs compose. -/
theorem CfgGoal.trans {Γ Γ' : UnorderedProgram} {f : Fac} {c c₁ c₂ : CConfig}
    {evs evs' : List CEvent} (h : CfgGoal Γ Γ' f c evs c₁) (h' : CfgGoal Γ Γ' f c₁ evs' c₂) :
    CfgGoal Γ Γ' f c (evs ++ evs') c₂ := by
  intro refIns refPars ann fr fr' hok c' hc
  obtain ⟨c₁', e₁, hr₁, ht₁, hc₁⟩ := h refIns refPars ann fr fr' hok c' hc
  obtain ⟨c₂', e₂, hr₂, ht₂, hc₂⟩ := h' refIns refPars ann fr fr' hok c₁' hc₁
  exact ⟨c₂', e₁ ++ e₂, .trans _ hr₁ hr₂, by simpa [List.flatMap_append] using ht₁.append ht₂, hc₂⟩

/-- The output's configuration related to a configuration in a block. -/
theorem cfgRel_inBlock {Γ Γ' : UnorderedProgram} {f : Fac} {refPars : List Core.Expression.Ident}
    {ann : Core.Expression.Ident → Option LMonoTy} {fr fr' fr₁ : Fr} {t : Label}
    {cs : List IRCmd} {tr : DetTransferCmd Label Core.Expression} {s : CState} {c' : CConfig}
    (h : CfgRel Γ Γ' f refPars ann fr fr' (.inBlock fr₁ t cs tr s) c') :
    fr₁ = fr ∧ TrOff Γ tr ∧ ∃ s' tl post rest rest', c' = .inBlock fr' t (tl ++ post ++ rest') tr s' ∧
      SRel Γ f ann (bodyTemps Γ fr.body) (bodyRefVars Γ refPars fr.body) s s' ∧
      cs = tl ++ rest ∧ (∀ c ∈ tl, ChkCmd Γ c) ∧ PostOK Γ' post s' ∧
      Rest Γ Γ' fr.vars fr'.vars (bodyTemps Γ fr.body) (bodyRefVars Γ refPars fr.body)
        (· ∈ bodyCmds fr.body) rest rest' := by
  cases c' <;> simp only [CfgRel] at h
  obtain ⟨rfl, rfl, rfl, rfl, htr, hs, tl, post, rest, rest', h1, h2, h3, h4, h5⟩ := h
  exact ⟨rfl, htr, _, tl, post, rest, rest', h2 ▸ rfl, hs, h1, h3, h4, h5⟩

/-- The output's configuration related to a configuration before a block. -/
theorem cfgRel_atBlock {Γ Γ' : UnorderedProgram} {f : Fac} {refPars : List Core.Expression.Ident}
    {ann : Core.Expression.Ident → Option LMonoTy} {fr fr' fr₁ : Fr} {t : Label} {s : CState}
    {c' : CConfig} (h : CfgRel Γ Γ' f refPars ann fr fr' (.atBlock fr₁ t s) c') :
    fr₁ = fr ∧ ∃ s', c' = .atBlock fr' t s' ∧
      SRel Γ f ann (bodyTemps Γ fr.body) (bodyRefVars Γ refPars fr.body) s s' := by
  cases c' <;> simp only [CfgRel] at h
  obtain ⟨rfl, rfl, rfl, hs⟩ := h
  exact ⟨rfl, _, rfl, hs⟩

/-- A block is fetched in the output too, with related commands. -/
theorem fetch_goal {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {f : Fac} {fr : Fr}
    {t : Label} {s : CState} {blk : LBlock} (hl : List.lookup t fr.body.cfg.blocks = some blk) :
    CfgGoal Γ Γ' f (.atBlock fr t s) []
      (.inBlock fr t (fr.blockCmds (Program.unordered Γ).ctx blk) blk.transfer s) := by
  intro refIns refPars ann fr₀ fr' hok c' hc
  obtain ⟨rfl, s', rfl, hs⟩ := cfgRel_atBlock hc
  obtain ⟨blk', hl', hbl⟩ := lowered_lookup hok.rel.lower hl
  refine ⟨_, [], step_one (StepCortex.base (.fetch hl')), .nil, ?_⟩
  dsimp only [CfgRel]
  refine ⟨rfl, rfl, rfl, hbl.1, ?_, hs, [], [], _, _, rfl, rfl, nofun, ⟨[], .nil, .nil⟩,
    fetch_rest hrun hok hl hbl⟩
  exact hok.rel.gotoOff _ (List.mem_of_lookup_eq_some hl)

/-- A command of a block that ends normally is simulated. -/
theorem normal_goal {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {f : Fac}
    (hwf : WellFormedSemanticEval (P := Core.Expression) f)
    (hm : HeapApiModel (Program.unordered Γ).ctx f) {fr : Fr} {t : Label} {c : IRCmd}
    {cs : List IRCmd} {tr : DetTransferCmd Label Core.Expression} {s s₁ : CState}
    {evs : List CEvent} (h : EvalIRCmd (Program.unordered Γ).ctx s c s₁ .normal evs)
    (ih : CmdGoal Γ Γ' f s c s₁ .normal evs) :
    CfgGoal Γ Γ' f (.inBlock fr t (c :: cs) tr s) evs (.inBlock fr t cs tr s₁) := by
  intro refIns refPars ann fr₀ fr' hok c' hc
  obtain ⟨rfl, htr, s', tl, post, rest, rest', rfl, hs, hcs, htl, hpost, hr⟩ := cfgRel_inBlock hc
  obtain ⟨s₁', evs', tl₁, post₁, rest₁, rest₁', hrn, hev, hcs₁, htl₁, hpost₁, hr₁, hs₁⟩ :=
    (cmd_sim hrun hwf hm hok hs hcs htl hpost hr h ih).1 rfl
  refine ⟨_, evs', hrn, hev, ?_⟩
  dsimp only [CfgRel]
  exact ⟨rfl, rfl, rfl, rfl, htr, hs₁, tl₁, post₁, rest₁, rest₁', hcs₁, rfl, htl₁, hpost₁, hr₁⟩

/-! ## Exceptions -/

/-- The output's lowered body covers a block with the handler the input's covers it with. -/
theorem handlerFor_lowered {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ')
    {refIns refPars : List Core.Expression.Ident} {b b' : Body}
    (hl : lowerBody Γ refIns refPars b = .ok b') (t : Label) (ty : LMonoTy) :
    b'.handlerFor? (Program.unordered Γ').ctx t ty = b.handlerFor? (Program.unordered Γ).ctx t ty := by
  obtain ⟨hc, hk⟩ := run_keeps hrun
  have hst : (Program.unordered Γ').ctx.isSubtypeTy = (Program.unordered Γ).ctx.isSubtypeTy := by
    funext a b
    exact isSubtypeTy_congr (p := (Program.unordered Γ').ctx) (q := (Program.unordered Γ).ctx) hc
      hk rfl rfl a b
  simp only [Body.handlerFor?, Handler.catches, hst, (lowered_entry hl).2.1]

/-- The summary of a property of the escape of an exception from a command is the same in the
output. -/
theorem raiseSummary_lowered {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {s s₁ : CState}
    {c : IRCmd} {v : SemValue} {evs : List CEvent}
    (h : EvalIRCmd (Program.unordered Γ).ctx s c s₁ (.exn v) evs) :
    raiseSummary (Program.unordered Γ').ctx c = raiseSummary (Program.unordered Γ).ctx c := by
  have hsum : ∀ n, (n ≠ heapNewName ∨ ((Program.unordered Γ).ctx.findProcedure? n).isSome) →
      raiseSummary.callSummary (Program.unordered Γ').ctx n =
        raiseSummary.callSummary (Program.unordered Γ).ctx n := by
    intro n hn
    cases hfp : (Program.unordered Γ).ctx.findProcedure? n with
    | some p =>
      obtain ⟨p', hfp', hlp⟩ := lowered_proc hrun hfp
      simp only [raiseSummary.callSummary, hfp, hfp', Option.bind_some, hlp.throws]
    | none =>
      have hn : n ≠ heapNewName := hn.resolve_right (by simp [hfp])
      have h' := findProcedure_isSome_lowered hrun hn
      rw [hfp] at h'
      simp only [Option.isSome_none, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at h'
      simp only [raiseSummary.callSummary, hfp, h', Option.bind_none]
  cases c with
  | call lhs q args md =>
    obtain ⟨p, hfp⟩ := evalCall_found h
    exact hsum q (.inr (by simp [hfp]))
  | virtualCall lhs o m args md => exact hsum _ (.inl (implName_ne_heapNew o m))
  | _ => rfl

/-- The events of an exception escaping in related states are related. -/
theorem uncaught_htrace {f : Fac} {σ σ' : Store} (hσ : OffHeap σ σ') (md : MD) (sum : String) :
    HTrace (CEvent.erase (.uncaught f σ md sum)) (CEvent.erase (.uncaught f σ' md sum)) := by
  have hv : Core.Expression.eval f σ' ff = Core.Expression.eval f σ ff :=
    eval_offHeap (fun x ty hx => by simp [ff, LExpr.freeVars] at hx) hσ
  exact .keep ⟨rfl, rfl, trivial, rfl, rfl, hv⟩ (.keep ⟨rfl, rfl, trivial, rfl, rfl, hv⟩ .nil)

/-- An exception of a command of a block that a handler of the frame catches is simulated. -/
theorem caught_goal {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {f : Fac}
    (hwf : WellFormedSemanticEval (P := Core.Expression) f)
    (hm : HeapApiModel (Program.unordered Γ).ctx f) {fr : Fr} {t : Label} {c : IRCmd}
    {cs : List IRCmd} {tr : DetTransferCmd Label Core.Expression} {s s₁ : CState} {v : SemValue}
    {evs : List CEvent} {ty : TypeName} {hd : Handler}
    (h : EvalIRCmd (Program.unordered Γ).ctx s c s₁ (.exn v) evs)
    (hty : semDynType (Program.unordered Γ).ctx s.env.factory v = some ty)
    (hh : fr.body.handlerFor? (Program.unordered Γ).ctx t (tcon ty) = some hd)
    (ih : CmdGoal Γ Γ' f s c s₁ (.exn v) evs) :
    CfgGoal Γ Γ' f (.inBlock fr t (c :: cs) tr s) evs
      (.atBlock fr hd.target ⟨{ s₁.env with store := s₁.env.store.update hd.binder v }, s₁.heap⟩) := by
  intro refIns refPars ann fr₀ fr' hok c' hc
  obtain ⟨rfl, -, s', tl, post, rest, rest', rfl, hs, hcs, htl, hpost, hr⟩ := cfgRel_inBlock hc
  obtain ⟨s₀', evs₀, cs₀', s₁', evs', hrn, hev₀, he, hev, hs₁, hsv, hf₀⟩ :=
    (cmd_sim hrun hwf hm hok hs hcs htl hpost hr h ih).2 v rfl
  have hfs : s.env.factory = f := hs.safe.1
  have hty' : semDynType (Program.unordered Γ').ctx s₀'.env.factory v = some ty := by
    rw [semDynType_lowered hrun, hf₀, ← hfs]; exact hty
  have hh' : fr'.body.handlerFor? (Program.unordered Γ').ctx t (tcon ty) = some hd := by
    rw [handlerFor_lowered hrun hok.rel.lower]; exact hh
  have hmem : hd ∈ fr.body.handlers := List.mem_of_find?_eq_some hh
  refine ⟨_, evs₀ ++ evs', .trans _ hrn (step_one (StepCortex.cmd_caught he hty' hh')),
    by simpa [List.flatMap_append] using hev₀.append hev, ?_⟩
  dsimp only [CfgRel]
  refine ⟨rfl, rfl, rfl, hs₁.update (fun p hp => (hok.temps p hp).1) (hok.rel.bindersOff hd hmem)
    ?_ hsv (hok.binders hd hmem)⟩
  exact hfs ▸ semDynType_ref hty

/-- An exception of a command of a block that escapes a frame with a `throws` clause is
simulated. -/
theorem throws_goal {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {f : Fac}
    (hwf : WellFormedSemanticEval (P := Core.Expression) f)
    (hm : HeapApiModel (Program.unordered Γ).ctx f) {fr : Fr} {t : Label} {c : IRCmd}
    {cs : List IRCmd} {tr : DetTransferCmd Label Core.Expression} {s s₁ : CState} {v : SemValue}
    {evs : List CEvent} {ty th : TypeName}
    (h : EvalIRCmd (Program.unordered Γ).ctx s c s₁ (.exn v) evs)
    (hty : semDynType (Program.unordered Γ).ctx s.env.factory v = some ty)
    (hh : fr.body.handlerFor? (Program.unordered Γ).ctx t (tcon ty) = none)
    (hth : fr.throws = some th) (ih : CmdGoal Γ Γ' f s c s₁ (.exn v) evs) :
    CfgGoal Γ Γ' f (.inBlock fr t (c :: cs) tr s) evs (.raised s₁ v) := by
  intro refIns refPars ann fr₀ fr' hok c' hc
  obtain ⟨rfl, -, s', tl, post, rest, rest', rfl, hs, hcs, htl, hpost, hr⟩ := cfgRel_inBlock hc
  obtain ⟨s₀', evs₀, cs₀', s₁', evs', hrn, hev₀, he, hev, hs₁, hsv, hf₀⟩ :=
    (cmd_sim hrun hwf hm hok hs hcs htl hpost hr h ih).2 v rfl
  have hty' : semDynType (Program.unordered Γ').ctx s₀'.env.factory v = some ty := by
    rw [semDynType_lowered hrun, hf₀, ← hs.safe.1]; exact hty
  have hh' : fr'.body.handlerFor? (Program.unordered Γ').ctx t (tcon ty) = none := by
    rw [handlerFor_lowered hrun hok.rel.lower]; exact hh
  refine ⟨_, evs₀ ++ evs', .trans _ hrn
    (step_one (StepCortex.cmd_uncaught_throws he hty' hh' (hok.rel.throws.trans hth))),
    by simpa [List.flatMap_append] using hev₀.append hev, ?_⟩
  exact ⟨rfl, hs₁, hsv⟩

/-- An exception of a command of a block that escapes a frame without a `throws` clause is
simulated. -/
theorem nothrows_goal {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {f : Fac}
    (hwf : WellFormedSemanticEval (P := Core.Expression) f)
    (hm : HeapApiModel (Program.unordered Γ).ctx f) {fr : Fr} {t : Label} {c : IRCmd}
    {cs : List IRCmd} {tr : DetTransferCmd Label Core.Expression} {s s₁ : CState} {v : SemValue}
    {evs : List CEvent} {ty : TypeName}
    (h : EvalIRCmd (Program.unordered Γ).ctx s c s₁ (.exn v) evs)
    (hty : semDynType (Program.unordered Γ).ctx s.env.factory v = some ty)
    (hh : fr.body.handlerFor? (Program.unordered Γ).ctx t (tcon ty) = none)
    (hth : fr.throws = none) (ih : CmdGoal Γ Γ' f s c s₁ (.exn v) evs) :
    CfgGoal Γ Γ' f (.inBlock fr t (c :: cs) tr s)
      (evs ++ [.uncaught s₁.env.factory s₁.env.store (Sem.IRCmd.md c)
        (raiseSummary (Program.unordered Γ).ctx c)]) (.returned s₁) := by
  intro refIns refPars ann fr₀ fr' hok c' hc
  obtain ⟨rfl, -, s', tl, post, rest, rest', rfl, hs, hcs, htl, hpost, hr⟩ := cfgRel_inBlock hc
  obtain ⟨s₀', evs₀, cs₀', s₁', evs', hrn, hev₀, he, hev, hs₁, hsv, hf₀⟩ :=
    (cmd_sim hrun hwf hm hok hs hcs htl hpost hr h ih).2 v rfl
  have hty' : semDynType (Program.unordered Γ').ctx s₀'.env.factory v = some ty := by
    rw [semDynType_lowered hrun, hf₀, ← hs.safe.1]; exact hty
  have hh' : fr'.body.handlerFor? (Program.unordered Γ').ctx t (tcon ty) = none := by
    rw [handlerFor_lowered hrun hok.rel.lower]; exact hh
  refine ⟨_, evs₀ ++ _, .trans _ hrn
    (step_one (StepCortex.cmd_uncaught_nothrows he hty' hh' (hok.rel.throws.trans hth))),
    ?_, hs₁⟩
  rw [raiseSummary_lowered hrun h, hs₁.rel.factory]
  simpa [List.flatMap_append] using hev₀.append (hev.append
    (uncaught_htrace hs₁.rel.offHeap (Sem.IRCmd.md c) (raiseSummary (Program.unordered Γ).ctx c)))

/-! ## Transfers -/

/-- The output's configuration related to a configuration at the end of a block: the end of the
lowered block, after commands that run back to the same state with true assumptions and
assertions. -/
theorem cfgRel_end {Γ Γ' : UnorderedProgram} {f : Fac} {refPars : List Core.Expression.Ident}
    {ann : Core.Expression.Ident → Option LMonoTy} {fr fr' fr₁ : Fr} {t : Label}
    {tr : DetTransferCmd Label Core.Expression} {s : CState} {c' : CConfig}
    (h : CfgRel Γ Γ' f refPars ann fr fr' (.inBlock fr₁ t [] tr s) c') :
    fr₁ = fr ∧ TrOff Γ tr ∧ ∃ s' evp,
      ReflTransTrace (StepCortex (Program.unordered Γ').ctx (EvalIRCmd (Program.unordered Γ').ctx))
        c' evp (.inBlock fr' t [] tr s') ∧ HTrace [] (evp.flatMap CEvent.erase) ∧
      SRel Γ f ann (bodyTemps Γ fr.body) (bodyRefVars Γ refPars fr.body) s s' := by
  obtain ⟨rfl, htr, s', tl, post, rest, rest', rfl, hs, hcs, -, ⟨evp, hrp, hhp⟩, hr⟩ :=
    cfgRel_inBlock h
  obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hcs.symm
  obtain rfl := Rest.nil_inv hr
  exact ⟨rfl, htr, s', evp, by simpa using hrp.steps fr' t [] tr, hhp, hs⟩

/-- A conditional jump is simulated. -/
theorem goto_goal {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {f : Fac} {fr : Fr}
    {t lt lf : Label} {e : Expr} {md : MD} {s : CState} {b : Bool}
    (hb : ceval (Program.unordered Γ).ctx s.env.factory s.env.store e =
      some (SemValue.ofBool s.env.factory.model.tcInterp b)) :
    CfgGoal Γ Γ' f (.inBlock fr t [] (.condGoto e lt lf md) s) []
      (.atBlock fr (if b then lt else lf) s) := by
  intro refIns refPars ann fr₀ fr' hok c' hc
  obtain ⟨rfl, htr, s', evp, hrp, hhp, hs⟩ := cfgRel_end hc
  have hb' : ceval (Program.unordered Γ').ctx s'.env.factory s'.env.store e =
      some (SemValue.ofBool s'.env.factory.model.tcInterp b) := by
    rw [ceval_lowered hrun (htr e lt lf md rfl) hs.rel.offHeap, hs.rel.factory]; exact hb
  have hst : StepCortex (Program.unordered Γ').ctx (EvalIRCmd (Program.unordered Γ').ctx)
      (.inBlock fr' t [] (.condGoto e lt lf md) s') [] (.atBlock fr' (if b then lt else lf) s') := by
    cases b
    · exact StepCortex.base (.goto_false hb')
    · exact StepCortex.base (.goto_true hb')
  refine ⟨.atBlock fr' (if b then lt else lf) s', evp,
    by simpa using ReflTransTrace.trans _ hrp (step_one hst), by simpa using hhp, ?_⟩
  exact ⟨rfl, rfl, rfl, hs⟩

/-- The assertions of the postconditions `L` at factory `f` and store `σ`, their conditions
erased in `Γ`. -/
@[expose] def postEvents (Γ : UnorderedProgram) (f : Fac) (σ : Store) (L : List Postcondition) :
    List CEvent :=
  L.map fun post => .std (.assert
    { factory := f, store := σ, label := post.label, expr := eraseExpr Γ post.cond,
      metadata := post.md })

/-- The postcondition assertions of related states are related. -/
theorem posts_htrace {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {f : Fac} {σ σ' : Store}
    (hσ : ∀ x : Core.Expression.Ident, ¬ pfx.isPrefixOf x.name → x ≠ Core.CoreIdent.mkOld heapVar →
      σ' x = σ x) :
    ∀ L : List Postcondition, (∀ post ∈ L, ∀ x ∈ HasFvars.getFvars (P := Core.Expression) post.cond,
      ¬ pfx.isPrefixOf x.name ∧ x ≠ Core.CoreIdent.mkOld heapVar) →
    HTrace ((postEvents (Program.unordered Γ).ctx f σ L).flatMap CEvent.erase)
      ((postEvents (Program.unordered Γ').ctx f σ' L).flatMap CEvent.erase)
  | [], _ => .nil
  | post :: L, hL => by
    obtain ⟨-, -, hee⟩ := ctx_erase hrun
    have hv := eval_offOld (f := f) (e := post.cond) (fun x hx => by
        obtain ⟨h1, h2⟩ := hL post (.head _) x hx
        simp only [reservedName, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
        exact ⟨by simpa using h1, fun he => h2 (by cases x; simp_all [Core.CoreIdent.mkOld])⟩)
      hσ (Program.unordered Γ).ctx
    simp only [postEvents, List.map_cons, List.flatMap_cons, CEvent.erase, List.singleton_append,
      hee] at ⊢
    have ih := posts_htrace hrun (f := f) hσ L fun p hp => hL p (.tail _ hp)
    simp only [postEvents, hee] at ih
    exact .keep ⟨rfl, rfl, trivial, rfl, rfl, hv⟩ ih

/-- A normal return is simulated. -/
theorem finish_goal {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {f : Fac} {fr : Fr}
    {t : Label} {md : MD} {s : CState} :
    CfgGoal Γ Γ' f (.inBlock fr t [] (.finish md) s) (ensuresEvents (Program.unordered Γ).ctx fr s)
      (.returned s) := by
  intro refIns refPars ann fr₀ fr' hok c' hc
  obtain ⟨rfl, -, s', evp, hrp, hhp, hs⟩ := cfgRel_end hc
  refine ⟨.returned s', evp ++ _, .trans _ hrp (step_one (StepCortex.base .finish)), ?_, hs⟩
  have hσ : ∀ x : Core.Expression.Ident, ¬ pfx.isPrefixOf x.name →
      x ≠ Core.CoreIdent.mkOld heapVar →
      postStore fr'.old s'.env.store x = postStore fr.old s.env.store x := fun x hx hxo => by
    simp only [postStore, hok.rel.old x hx hxo, hs.rel.offHeap x hx]
  have h := posts_htrace hrun (f := s.env.factory) hσ (fr.ensures.filter (!·.free))
    fun post hp => hok.rel.ensuresOff post (List.mem_filter.mp hp).1
  rw [show ensuresEvents (Program.unordered Γ).ctx fr s = postEvents (Program.unordered Γ).ctx
      s.env.factory (postStore fr.old s.env.store) (fr.ensures.filter (!·.free)) from rfl,
    show ensuresEvents (Program.unordered Γ').ctx fr' s' = postEvents (Program.unordered Γ').ctx
      s'.env.factory (postStore fr'.old s'.env.store) (fr'.ensures.filter (!·.free)) from rfl,
    hok.rel.ensures, hs.rel.factory]
  simpa [List.flatMap_append] using hhp.append h

/-- The end of a run that returned normally is simulated. -/
theorem close_goal {Γ Γ' : UnorderedProgram} {f : Fac} {s : CState} :
    CfgGoal Γ Γ' f (.returned s) [] (.terminal s.env) := by
  intro refIns refPars ann fr fr' hok c' hc
  cases c' <;> simp only [CfgRel] at hc
  exact ⟨_, [], step_one StepCortex.close, .nil, hc.agree⟩

end -- public section

end Cortex.HeapExplicit
