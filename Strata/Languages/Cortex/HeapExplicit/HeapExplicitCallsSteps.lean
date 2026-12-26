/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsFrame
import Strata.Util.ListUtilsProps
import all Strata.Languages.Cortex.Semantics
import all Strata.Languages.Cortex.SafeRefsProps
import all Strata.Languages.Cortex.Module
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
    exact ctx_eraseExpr _]
  exact eval_offHeap he hσ

/-- A command checked by the relation is never empty. -/
theorem checkedCmd_ne_nil (Γ : UnorderedProgram) (vars : List (String × String)) (c : IRCmd) :
    checkedCmd Γ vars c ≠ [] := by
  unfold checkedCmd
  split <;> (try split) <;> simp [checkedBaseCmd]
  split <;> simp

/-- No command of the output is related to no command of the input. -/
theorem Rest.nil_inv {Γ Γ' : UnorderedProgram} {vars vars' : List (String × String)}
    {ts : List (String × LMonoTy)} {rv : List (String × LMonoTy)} {K : IRCmd → Prop}
    {rest' : List IRCmd}
    (h : Rest Γ Γ' vars vars' ts rv K [] rest') : rest' = [] := by
  generalize hn : ([] : List IRCmd) = l at h
  cases h with
  | nil => rfl
  | @lowered c₀ _ _ _ _ _ _ _ _ _ =>
    exact absurd (List.append_eq_nil_iff.mp hn.symm).1 (checkedCmd_ne_nil _ _ c₀)
  | _ => simp at hn

/-- Recording the same exception in both states keeps related states. -/
theorem SRel.setExn {Γ : UnorderedProgram} {f : Fac} {ann : Core.Expression.Ident → Option LMonoTy}
    {ts : List (String × LMonoTy)} {rv : List (String × LMonoTy)} {s s' : CState}
    (hs : SRel Γ f ann ts rv s s')
    (e : Option SemValue) : SRel Γ f ann ts rv { s with exn := e } { s' with exn := e } :=
  ⟨⟨hs.rel.factory, hs.rel.offHeap, hs.rel.heap, hs.rel.temps, rfl, hs.rel.outHeap,
    hs.rel.outAlloc, hs.rel.times⟩, hs.safe, hs.heapTy, hs.refs, hs.typed, hs.noHeap,
      hs.constrained, hs.finite⟩

/-- Binding a variable without the prefix `$heap`, declared and assumed safe only at
`$Composite`, to a safe object in both stores keeps related states, which then record no
exception. -/
theorem SRel.update {Γ : UnorderedProgram} {f : Fac} {ann : Core.Expression.Ident → Option LMonoTy}
    {ts : List (String × LMonoTy)} {rv : List (String × LMonoTy)} {s s' : CState}
    (hs : SRel Γ f ann ts rv s s')
    (hts : ∀ p ∈ ts, pfx.isPrefixOf p.1) {x : Core.Expression.Ident} (hx : ¬ pfx.isPrefixOf x.name)
    {v : SemValue} (hv : IsOfTy f v compositeTy) (hsv : SafeRef f s.heap v)
    (hann : ∀ m, ann x = some m → m = compositeTy)
    (hrv : ∀ m, rv.lookup x.name = some m → m = compositeTy) :
    SRel Γ f ann ts rv ⟨{ s.env with store := s.env.store.update x v }, s.heap, none, s.times⟩
      ⟨{ s'.env with store := s'.env.store.update x v }, s'.heap, none, s'.times⟩ := by
  obtain ⟨hf, hss, hcl⟩ := hs.safe
  have hne : ∀ y : Core.Expression.Ident, pfx.isPrefixOf y.name → y ≠ x := fun y hy he =>
    hx (he ▸ hy)
  refine ⟨⟨hs.rel.factory, fun y hy => ?_, ?_, fun p hp => ?_, rfl, hs.rel.outHeap,
    hs.rel.outAlloc, hs.rel.times⟩,
    ⟨hf, hss.update hsv, hcl⟩, hs.heapTy, fun y m hy => ⟨(hs.refs y m hy).1, fun u hu => ?_⟩,
    fun y u m hu hm => ?_, fun y hy => ?_, hs.constrained, hs.finite⟩
  · simp only [SemanticStore.update]; split
    · rfl
    · exact hs.rel.offHeap y hy
  · simp only [SemanticStore.update, hne _ pfx_heapVar, ↓reduceIte]; exact hs.rel.heap
  · simp only [SemanticStore.update, hne (ident p.1) (hts p hp), ↓reduceIte]; exact hs.rel.temps p hp
  · simp only [SemanticStore.update] at hu
    split at hu
    · rename_i hxy
      cases hu
      rw [hrv m (by subst hxy; exact hy)]
      exact hv
    · exact (hs.refs y m hy).2 u hu
  · simp only [SemanticStore.update] at hu
    split at hu
    · cases hu; subst y; rw [hann m hm]; exact hv
    · exact hs.typed y u m hu hm
  · simp only [SemanticStore.update, hne y hy, ↓reduceIte]; exact hs.noHeap y hy

/-- Writing to a variable without the prefix `$heap` a value of the type of the value it holds,
safe, keeps related states, when the output's store gets the same value there and keeps its
heap's names. -/
theorem SRel.write {Γ : UnorderedProgram} {f : Fac} {ann : Core.Expression.Ident → Option LMonoTy}
    {ts : List (String × LMonoTy)} {rv : List (String × LMonoTy)} {s s' : CState}
    (hs : SRel Γ f ann ts rv s s')
    (hts : ∀ p ∈ ts, pfx.isPrefixOf p.1) {σ₁ σ₁' : Store}
    (hk : ∀ y : Core.Expression.Ident, pfx.isPrefixOf y.name → σ₁' y = s'.env.store y)
    (hσ : OffHeap σ₁ σ₁') {x : Core.Expression.Ident} {v : SemValue}
    (hu : UpdateState Core.Expression s.env.store x v σ₁)
    (hst : HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory s.env.store x v)
    (hv : SafeRef s.env.factory s.heap v)
    (hx : ¬ pfx.isPrefixOf x.name) :
    SRel Γ f ann ts rv ⟨{ s.env with store := σ₁ }, s.heap, s.exn, s.times⟩
      ⟨{ s'.env with store := σ₁' }, s'.heap, s'.exn, s'.times⟩ := by
  obtain ⟨hf, hss, hcl⟩ := hs.safe
  have hkt := updateState_keepsTy hu hst
  obtain ⟨hsx, hrest⟩ := written_only (.inr hu)
  have hnew : ∀ y, s.env.store y = none → σ₁ y = s.env.store y := fun y hy =>
    hrest y fun he => by cases hu with | update hold _ _ => rw [← he, hy] at hold; cases hold
  refine ⟨⟨hs.rel.factory, hσ, (hk _ pfx_heapVar).trans hs.rel.heap,
    fun p hp => (hs.rel.temps p hp).imp fun _ h => ⟨(hk _ (hts p hp)).trans h.1, h.2⟩,
    hs.rel.exn, hs.rel.outHeap, hs.rel.outAlloc, hs.rel.times⟩, ⟨hf, hss.updateState hu (hf ▸ hv),
      hcl⟩,
    hs.heapTy, hf ▸ RefsHold.keeps (hf ▸ hs.refs) hkt fun y _ _ hy u hu => by
      simp [hnew _ hy, hy] at hu,
    hf ▸ TypedStore.keeps (hf ▸ hs.typed) hkt fun y u _ hy hu => by simp [hnew _ hy, hy] at hu,
    fun y hy => (hrest y fun he => hx (he ▸ hy)).trans (hs.noHeap y hy), hs.constrained,
    hs.finite⟩

/-- Related states have final stores that agree on the input's names. -/
theorem SRel.agree {Γ : UnorderedProgram} {f : Fac} {ann : Core.Expression.Ident → Option LMonoTy}
    {ts : List (String × LMonoTy)} {rv : List (String × LMonoTy)} {s s' : CState}
    (hs : SRel Γ f ann ts rv s s') :
    Imperative.Specification.Transform.EnvStoreAgree s.env s'.env := by
  intro x hx
  have hd : (s.env.store x).isSome := hx x (List.mem_singleton_self x)
  by_cases hp : pfx.isPrefixOf x.name
  · simp [hs.noHeap x hp] at hd
  · exact (hs.rel.offHeap x hp).symm

/-- Events with no counterpart in the input, followed by events related to the input's, are
related to the input's. -/
theorem HTrace.pre {t t' u : Trace Core.Expression} (hu : HTrace [] u)
    (h : HTrace t t') :
    HTrace t (u ++ t') := by
  simpa using hu.append h

/-! ## Commands -/

/-- One step is a run. -/
theorem step_one {A : Type _} {E : Type _} {r : A → List E → A → Prop} {x y : A} {e : List E} (h : r x e y) :
    ReflTransTrace r x e y := by
  simpa using ReflTransTrace.step _ _ _ _ _ h (.refl _)

/-- A command step of the input in a block, from a state related to the output's that records no
exception, after checks `tl` it shares with the output and before the output's commands `post`:
a command that ends normally is simulated by steps of the output to a related block; a command
that raises is reached by the output, after steps without events but true assumptions and
assertions, with the same command raising the same exception to a related state. -/
theorem cmd_sim {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {f : Fac}
    (hwf : WellFormedSemanticEval (P := Core.Expression) f)
    (hm : HeapApiModel (Program.unordered Γ).ctx f)
    (hrt : RefTagModel (Program.unordered Γ).ctx f)
    {refIns refPars : List (Core.Expression.Ident × LMonoTy)}
    {ann : Core.Expression.Ident → Option LMonoTy} {fr fr' : Fr}
    (hok : FrameOK Γ Γ' refIns refPars ann fr fr') {t : Label}
    {tr : TransferCmd Label CortexExpression} {s s' s₁ : CState}
    {tl post rest rest' cs : List IRCmd} {c : IRCmd} {evs : Trace Core.Expression}
    (hs : SRel Γ f ann (bodyTemps Γ fr.body) (bodyRefVars Γ refPars fr.body) s s')
    (hse : s.exn = none)
    (hcs : c :: cs = tl ++ rest) (htl : ∀ c ∈ tl, ChkCmd Γ c) (hpost : PostOK Γ' post s')
    (hr : Rest Γ Γ' fr.vars fr'.vars (bodyTemps Γ fr.body) (bodyRefVars Γ refPars fr.body)
      (· ∈ bodyCmds fr.body) rest rest')
    (h : EvalIRCmd (Program.unordered Γ).ctx s c s₁ evs) (ih : CmdGoal Γ Γ' f s c s₁ evs) :
    (s₁.exn = none → ∃ s₁' evs' tl₁ post₁ rest₁ rest₁',
      ReflTransTrace (StepCortex (Program.unordered Γ').ctx (EvalIRCmd (Program.unordered Γ').ctx))
        (.inBlock (fr'.cfg (Program.unordered Γ').ctx) t (tl ++ post ++ rest') tr s') evs'
        (.inBlock (fr'.cfg (Program.unordered Γ').ctx) t (tl₁ ++ post₁ ++ rest₁') tr s₁') ∧
      HTrace evs evs' ∧ cs = tl₁ ++ rest₁ ∧
      (∀ c ∈ tl₁, ChkCmd Γ c) ∧ PostOK Γ' post₁ s₁' ∧
      Rest Γ Γ' fr.vars fr'.vars (bodyTemps Γ fr.body) (bodyRefVars Γ refPars fr.body)
        (· ∈ bodyCmds fr.body) rest₁ rest₁' ∧
      SRel Γ f ann (bodyTemps Γ fr.body) (bodyRefVars Γ refPars fr.body) s₁ s₁') ∧
    (∀ v, s₁.exn = some v → ∃ s₀' evs₀ cs₀' s₁' evs',
      ReflTransTrace (StepCortex (Program.unordered Γ').ctx (EvalIRCmd (Program.unordered Γ').ctx))
        (.inBlock (fr'.cfg (Program.unordered Γ').ctx) t (tl ++ post ++ rest') tr s') evs₀
        (.inBlock (fr'.cfg (Program.unordered Γ').ctx) t (c :: cs₀') tr s₀') ∧
      HTrace [] evs₀ ∧
      EvalIRCmd (Program.unordered Γ').ctx s₀' c s₁' evs' ∧
      HTrace evs evs' ∧
      SRel Γ f ann (bodyTemps Γ fr.body) (bodyRefVars Γ refPars fr.body) s₁ s₁' ∧
      (SafeRef f s₁.heap v ∧ IsOfTy f v compositeTy) ∧ s₀'.env.factory = f) := by
  have hp := run_predOff hrun
  have hf : s'.env.factory = s.env.factory := hs.rel.factory
  have hsf : s.env.factory = f := hs.safe.1
  have hpfx : ∀ p ∈ bodyTemps Γ fr.body, pfx.isPrefixOf p.1 := fun p hp => (hok.temps p hp).1
  have hse' : s'.exn = none := hs.rel.exn.trans hse
  cases tl with
  | cons c₁ tl' =>
    simp only [List.cons_append, List.cons.injEq] at hcs
    obtain ⟨rfl, rfl⟩ := hcs
    obtain ⟨-, rfl, evs', he, hev⟩ := check_step hrun (htl c (.head _)) h hf hs.rel.offHeap
      (hs.noHeap _ pfx_heapVar) hs.rel.heap hs.rel.times
    refine ⟨fun _ => ⟨s', evs', tl', post, rest, rest', ?_, hev, rfl,
      fun c hc => htl c (.tail _ hc), hpost, hr, hs⟩, fun _ h => nomatch h.symm.trans hse⟩
    exact step_one (stepCmd he rfl hse')
  | nil =>
    simp only [List.nil_append] at hcs ⊢
    obtain ⟨evp, hrp, hhp⟩ := hpost
    have hfl := hrp.steps hse' (fr'.cfg (Program.unordered Γ').ctx) t rest' tr
    cases hr with
    | nil => cases hcs
    | check hc hr' =>
      simp only [List.cons.injEq] at hcs
      obtain ⟨rfl, rfl⟩ := hcs
      obtain ⟨-, rfl, evs', he, hev⟩ := check_step hrun hc h hf hs.rel.offHeap
        (hs.noHeap _ pfx_heapVar) hs.rel.heap hs.rel.times
      refine ⟨fun _ => ⟨s', evp ++ evs', [], [], _, _, ?_, HTrace.pre hhp hev, rfl, nofun,
        ⟨[], .nil, .nil⟩, hr', hs⟩, fun _ h => nomatch h.symm.trans hse⟩
      exact ReflTransTrace.trans _ hfl (by simpa using step_one (stepCmd he rfl hse'))
    | @lowered c₀ cs₀ rest₁ rest₁' hK hk hoff htc hlow hr' =>
      obtain ⟨c', tail, hck⟩ : ∃ c' tail, checkedCmd (Program.unordered Γ).ctx fr.vars c₀ =
          c' :: tail := by
        cases hc : checkedCmd (Program.unordered Γ).ctx fr.vars c₀ with
        | nil => exact absurd hc (checkedCmd_ne_nil _ _ _)
        | cons c' tail => exact ⟨c', tail, rfl⟩
      rw [hck, List.cons_append, List.cons.injEq] at hcs
      obtain ⟨rfl, rfl⟩ := hcs
      obtain ⟨lb, hlb, hc₀⟩ := List.mem_flatMap.mp hK
      obtain ⟨ho, htail, pre, post₂, s₁', evs', heq, hrun', hev, hs₁, hpost₂⟩ :=
        local_step hrun hp hwf hm hrt (fr'.cfg (Program.unordered Γ').ctx) t tr hok.rel.vars hpfx
          hk hoff hlow htc hck
          (fun x t e md he hx => hok.rel.initsTyped lb hlb x t e md (he ▸ hc₀) hx)
          (fun x t e md he => hok.inits c₀ hK x t e md he) h hse hs
      refine ⟨fun _ => ⟨s₁', evp ++ evs', tail, post₂, rest₁, rest₁', ?_, HTrace.pre hhp hev, rfl,
        htail, hpost₂, hr', hs₁⟩, fun _ h => nomatch (h.symm.trans ho).trans hse⟩
      refine ReflTransTrace.trans _ hfl ?_
      rw [heq, List.append_assoc, List.append_assoc]
      simpa [List.append_assoc] using
        hrun'.steps hse' (fr'.cfg (Program.unordered Γ').ctx) t (tail ++ post₂ ++ rest₁') tr
    | @write o r e md d rest₁ rest₁' hK hoff hd hr' =>
      simp only [List.cons.injEq] at hcs
      obtain ⟨rfl, rfl⟩ := hcs
      obtain ⟨ho, s₁', evs', hrun', hev, hs₁⟩ :=
        write_step hrun hwf hm (fr'.cfg (Program.unordered Γ').ctx) t tr fr'.vars hoff hd h hse hs
      refine ⟨fun _ => ⟨s₁', evp ++ evs', [], [], _, _, ?_, HTrace.pre hhp hev, rfl,
        nofun, ⟨[], .nil, .nil⟩, hr', hs₁⟩, fun _ h => nomatch (h.symm.trans ho).trans hse⟩
      exact ReflTransTrace.trans _ hfl (by simpa using hrun'.steps hse' _ t _ tr)
    | @new x k inits md cs₀ rest₁ rest₁' hK hx hoff hlow hinit hr' =>
      simp only [List.cons.injEq] at hcs
      obtain ⟨rfl, rfl⟩ := hcs
      obtain ⟨ho, s₁', evs', hrun', hev, hs₁⟩ :=
        new_step hrun hwf hm (fr'.cfg (Program.unordered Γ').ctx) t tr fr'.vars hpfx
          hlow hx hinit h hse hs
      refine ⟨fun _ => ⟨s₁', evp ++ evs', [], [], _, _, ?_, HTrace.pre hhp hev, rfl,
        nofun, ⟨[], .nil, .nil⟩, hr', hs₁⟩, fun _ h => nomatch (h.symm.trans ho).trans hse⟩
      exact ReflTransTrace.trans _ hfl (by simpa using hrun'.steps hse' _ t _ tr)
    | @newArray x ety n md cs₀ rest₁ rest₁' hK hx hlt hoff hlow hr' =>
      simp only [List.cons.injEq] at hcs
      obtain ⟨rfl, rfl⟩ := hcs
      obtain ⟨ho, s₁', evs', hrun', hev, hs₁⟩ :=
        newArray_step hrun hwf hm hrt (fr'.cfg (Program.unordered Γ').ctx) t tr fr'.vars hpfx hlt
          hlow hx (hoff.oldAssigned _ (by simp [assignedNames]))
          (hoff.exprOff (by simp [ReadsOK]) (by simp [IRCmd.exprs])) h hse hs
      refine ⟨fun _ => ⟨s₁', evp ++ evs', [], [], _, _, ?_, HTrace.pre hhp hev, rfl,
        nofun, ⟨[], .nil, .nil⟩, hr', hs₁⟩, fun _ h => nomatch (h.symm.trans ho).trans hse⟩
      exact ReflTransTrace.trans _ hfl (by simpa using hrun'.steps hse' _ t _ tr)
    | @call c₂ post₁ post₁' rest₁ rest₁' hK hcc hoff hpc hpeq _ hr' =>
      simp only [List.cons.injEq, List.cons_append] at hcs
      obtain ⟨rfl, rfl⟩ := hcs
      obtain ⟨s₁', evs', he, hev, hs₁, hexn⟩ := ih hcc ann _ _ s' hs hse hok.temps hoff hok.gref
        hok.gann (hok.typed c hK)
      have hpe := hpeq _ _ _ h
      subst post₁'
      refine ⟨fun ho => ⟨s₁', evp ++ evs', post₁, [], rest₁, rest₁', ?_, HTrace.pre hhp hev, rfl,
        hpc, ⟨[], .nil, .nil⟩, hr', hs₁⟩, fun v ho => ⟨s', evp, post₁ ++ rest₁', s₁', evs',
        by simpa using hfl, hhp, he, hev, hs₁, hexn v ho, hf.trans hsf⟩⟩
      exact ReflTransTrace.trans _ hfl
        (by simpa using step_one (stepCmd he (hs₁.rel.exn.trans (ho.trans hse'.symm)) hse'))
    | @throw e md rest₁ rest₁' hK hoff hr' =>
      simp only [List.cons.injEq] at hcs
      obtain ⟨rfl, rfl⟩ := hcs
      cases h with
      | @throw _ _ _ v hv hsv =>
        refine ⟨nofun, fun v' ho => ?_⟩
        cases ho
        have hv' : ceval (Program.unordered Γ').ctx s'.env.factory s'.env.store e = some v := by
          rw [ceval_lowered hrun (hoff.exprOff (by simp [ReadsOK]) (by simp [IRCmd.exprs]))
            hs.rel.offHeap, hf]
          exact hv
        have hsv' : SafeRef s'.env.factory s'.heap v :=
          hf ▸ hsv.mono fun o ho ha => (hs.rel.outAlloc o ho).mpr ha
        have hty := hok.heapTyped _ hK
        have hv₀ : Core.Expression.eval s.env.factory s.env.store (eraseExpr Γ e) = some v := by
          rw [← ctx_eraseExpr Γ]
          exact hv
        exact ⟨s', evp, rest₁', _, [], by simpa using hfl, hhp, .throw hv' hsv', .nil,
          hs.setExn (some v), ⟨hsf ▸ hsv, eval_annTyped hty.1 hty.2 hs.typed (hsf ▸ hv₀)⟩,
          hf.trans hsf⟩

/-! ## Configurations -/

/-- A run of the input from `c` to `c₂` with the events `evs` is simulated, in every running
frame `fr` whose lowering is `fr'` (`FrameOK`), by a run of the output from a related
configuration to a related one. -/
@[expose] def CfgGoal (Γ Γ' : UnorderedProgram) (f : Fac) (c : CConfig)
    (evs : Trace Core.Expression)
    (c₂ : CConfig) : Prop :=
  ∀ refIns refPars ann fr fr', FrameOK Γ Γ' refIns refPars ann fr fr' → ∀ c',
    CfgRel Γ Γ' f refPars ann fr fr' c c' → ∃ c₂' evs',
      ReflTransTrace (StepCortex (Program.unordered Γ').ctx (EvalIRCmd (Program.unordered Γ').ctx))
        c' evs' c₂' ∧
      HTrace evs evs' ∧
      CfgRel Γ Γ' f refPars ann fr fr' c₂ c₂'

/-- The empty run is simulated by the empty run. -/
theorem CfgGoal.refl {Γ Γ' : UnorderedProgram} {f : Fac} (c : CConfig) : CfgGoal Γ Γ' f c [] c :=
  fun _ _ _ _ _ _ c' h => ⟨c', [], .refl _, .nil, h⟩

/-- Simulated runs compose. -/
theorem CfgGoal.trans {Γ Γ' : UnorderedProgram} {f : Fac} {c c₁ c₂ : CConfig}
    {evs evs' : Trace Core.Expression} (h : CfgGoal Γ Γ' f c evs c₁)
    (h' : CfgGoal Γ Γ' f c₁ evs' c₂) :
    CfgGoal Γ Γ' f c (evs ++ evs') c₂ := by
  intro refIns refPars ann fr fr' hok c' hc
  obtain ⟨c₁', e₁, hr₁, ht₁, hc₁⟩ := h refIns refPars ann fr fr' hok c' hc
  obtain ⟨c₂', e₂, hr₂, ht₂, hc₂⟩ := h' refIns refPars ann fr fr' hok c₁' hc₁
  exact ⟨c₂', e₁ ++ e₂, .trans _ hr₁ hr₂, by simpa using ht₁.append ht₂, hc₂⟩

/-- The output's configuration related to a configuration in a block. -/
theorem cfgRel_inBlock {Γ Γ' : UnorderedProgram} {f : Fac}
    {refPars : List (Core.Expression.Ident × LMonoTy)}
    {ann : Core.Expression.Ident → Option LMonoTy} {fr fr' : Fr} {cfg : CFG Label IBlock}
    {t : Label} {cs : List IRCmd} {tr : TransferCmd Label CortexExpression} {s : CState}
    {c' : CConfig} (h : CfgRel Γ Γ' f refPars ann fr fr' (.inBlock cfg t cs tr s) c') :
    cfg = fr.cfg (Program.unordered Γ).ctx ∧ TrOff Γ tr ∧ ∃ s' tl post rest rest',
      c' = .inBlock (fr'.cfg (Program.unordered Γ').ctx) t (tl ++ post ++ rest') tr s' ∧
      SRel Γ f ann (bodyTemps Γ fr.body) (bodyRefVars Γ refPars fr.body) s s' ∧ s.exn = none ∧
      cs = tl ++ rest ∧ (∀ c ∈ tl, ChkCmd Γ c) ∧ PostOK Γ' post s' ∧
      Rest Γ Γ' fr.vars fr'.vars (bodyTemps Γ fr.body) (bodyRefVars Γ refPars fr.body)
        (· ∈ bodyCmds fr.body) rest rest' := by
  cases c' <;> simp only [CfgRel] at h
  obtain ⟨rfl, rfl, rfl, rfl, htr, hs, hse, tl, post, rest, rest', h1, h2, h3, h4, h5⟩ := h
  exact ⟨rfl, htr, _, tl, post, rest, rest', h2 ▸ rfl, hs, hse, h1, h3, h4, h5⟩

/-- The output's configuration related to a configuration before a block. -/
theorem cfgRel_atBlock {Γ Γ' : UnorderedProgram} {f : Fac}
    {refPars : List (Core.Expression.Ident × LMonoTy)}
    {ann : Core.Expression.Ident → Option LMonoTy} {fr fr' : Fr} {cfg : CFG Label IBlock}
    {t : Label} {s : CState} {c' : CConfig}
    (h : CfgRel Γ Γ' f refPars ann fr fr' (.atBlock cfg t s) c') :
    cfg = fr.cfg (Program.unordered Γ).ctx ∧
      ∃ s', c' = .atBlock (fr'.cfg (Program.unordered Γ').ctx) t s' ∧
      SRel Γ f ann (bodyTemps Γ fr.body) (bodyRefVars Γ refPars fr.body) s s' ∧ s.exn = none := by
  cases c' <;> simp only [CfgRel] at h
  obtain ⟨rfl, rfl, rfl, hs, hse⟩ := h
  exact ⟨rfl, _, rfl, hs, hse⟩

/-- A block is fetched in the output too, with related commands. -/
theorem fetch_goal {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {f : Fac}
    {cfg : CFG Label IBlock} {t : Label} {s : CState} {blk : IBlock}
    (hl : List.lookup t cfg.blocks = some blk) :
    CfgGoal Γ Γ' f (.atBlock cfg t s) [] (.inBlock cfg t blk.cmds blk.transfer s) := by
  intro refIns refPars ann fr fr' hok c' hc
  obtain ⟨rfl, s', rfl, hs, hse⟩ := cfgRel_atBlock hc
  obtain ⟨b, hb, rfl⟩ := lookup_frCfg.1 hl
  obtain ⟨b', hl', hbl⟩ := lowered_lookup hok.rel.lower hb
  refine ⟨_, [], step_one (stepFetch (lookup_frCfg.2 ⟨b', hl', rfl⟩) (hs.rel.exn.trans hse)), .nil,
    ?_⟩
  dsimp only [CfgRel]
  refine ⟨rfl, rfl, rfl, hbl.1, ?_, hs, hse, [], [], _, _, rfl, rfl, nofun, ⟨[], .nil, .nil⟩,
    fetch_rest hrun hok hb hbl⟩
  exact hok.rel.gotoOff _ (List.mem_of_lookup_eq_some hb)

/-- A command of a block that ends normally, recording no exception, is simulated. -/
theorem normal_goal {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {f : Fac}
    (hwf : WellFormedSemanticEval (P := Core.Expression) f)
    (hm : HeapApiModel (Program.unordered Γ).ctx f)
    (hrt : RefTagModel (Program.unordered Γ).ctx f) {cfg : CFG Label IBlock} {t : Label}
    {c : IRCmd} {cs : List IRCmd} {tr : TransferCmd Label CortexExpression} {s s₁ : CState}
    {evs : Trace Core.Expression} (h : EvalIRCmd (Program.unordered Γ).ctx s c s₁ evs)
    (hn : s₁.exn = none) (ih : CmdGoal Γ Γ' f s c s₁ evs) :
    CfgGoal Γ Γ' f (.inBlock cfg t (c :: cs) tr s) evs (.inBlock cfg t cs tr s₁) := by
  intro refIns refPars ann fr fr' hok c' hc
  obtain ⟨rfl, htr, s', tl, post, rest, rest', rfl, hs, hse, hcs, htl, hpost, hr⟩ :=
    cfgRel_inBlock hc
  obtain ⟨s₁', evs', tl₁, post₁, rest₁, rest₁', hrn, hev, hcs₁, htl₁, hpost₁, hr₁, hs₁⟩ :=
    (cmd_sim hrun hwf hm hrt hok hs hse hcs htl hpost hr h ih).1 hn
  refine ⟨_, evs', hrn, hev, ?_⟩
  dsimp only [CfgRel]
  exact ⟨rfl, rfl, rfl, rfl, htr, hs₁, hn, tl₁, post₁, rest₁, rest₁', hcs₁, rfl, htl₁, hpost₁,
    hr₁⟩

/-! ## Exceptions -/

/-- The output's lowered body covers a block with the handler the input's covers it with. -/
theorem handlerFor_lowered {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ')
    {refIns refPars : List (Core.Expression.Ident × LMonoTy)} {b b' : Body}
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
    {c : IRCmd} {evs : Trace Core.Expression}
    (h : EvalIRCmd (Program.unordered Γ).ctx s c s₁ evs) :
    raiseSummary (Program.unordered Γ').ctx c = raiseSummary (Program.unordered Γ).ctx c := by
  have hsum : ∀ n, ((n ≠ heapNewName ∧ ∀ a ∈ arrayProcs Γ, a.name ≠ n) ∨
      ((Program.unordered Γ).ctx.findProcedure? n).isSome) →
      raiseSummary.callSummary (Program.unordered Γ').ctx n =
        raiseSummary.callSummary (Program.unordered Γ).ctx n := by
    intro n hn
    cases hfp : (Program.unordered Γ).ctx.findProcedure? n with
    | some p =>
      obtain ⟨p', hfp', hlp⟩ := lowered_proc hrun hfp
      simp only [raiseSummary.callSummary, hfp, hfp', Option.bind_some, hlp.throws]
    | none =>
      have hn := hn.resolve_right (by simp [hfp])
      have h' := findProcedure_isSome_lowered hrun hn.1 hn.2
      rw [hfp] at h'
      simp only [Option.isSome_none, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at h'
      simp only [raiseSummary.callSummary, hfp, h', Option.bind_none]
  cases c with
  | call lhs q args md =>
    obtain ⟨p, hfp⟩ := evalCall_found h
    exact hsum q (.inr (by simp [hfp]))
  | virtualCall lhs o m args md =>
    exact hsum _ (.inl ⟨implName_ne_heapNew o m, implName_not_arrayProc o m⟩)
  | _ => rfl

/-- The events of an exception escaping in related states are related, when the escape has
the same summary in both programs. -/
theorem uncaught_htrace {Γ Γ' : UnorderedProgram} {f : Fac} {σ σ' : Store} (hσ : OffHeap σ σ')
    {c : IRCmd} (hsum : raiseSummary Γ' c = raiseSummary Γ c) :
    HTrace (uncaughtEvents Γ f σ c) (uncaughtEvents Γ' f σ' c) := by
  rw [uncaughtEvents, uncaughtEvents, hsum]
  have hv : Core.Expression.eval f σ'
        (.const Core.valueLoc (.boolConst false) : Core.Expression.Expr) =
      Core.Expression.eval f σ (.const Core.valueLoc (.boolConst false) : Core.Expression.Expr) :=
    eval_offHeap (e := .const Core.valueLoc (.boolConst false)) (fun x ty hx => by simp at hx) hσ
  exact .keep ⟨rfl, rfl, trivial, rfl, rfl, hv⟩ (.keep ⟨rfl, rfl, trivial, rfl, rfl, hv⟩ .nil)

/-- An exception of a command of a block that a handler of the frame catches is simulated. -/
theorem caught_goal {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {f : Fac}
    (hwf : WellFormedSemanticEval (P := Core.Expression) f)
    (hm : HeapApiModel (Program.unordered Γ).ctx f)
    (hrt : RefTagModel (Program.unordered Γ).ctx f) {cfg : CFG Label IBlock} {t : Label}
    {c : IRCmd} {cs : List IRCmd} {tr : TransferCmd Label CortexExpression} {s s₁ : CState}
    {v : SemValue} {evs : Trace Core.Expression} {ty : LMonoTy} {hd : Handler} {blk : IBlock}
    (h : EvalIRCmd (Program.unordered Γ).ctx s c s₁ evs) (hx : s₁.exn = some v)
    (hty : semDynTy (Program.unordered Γ).ctx s.env.factory v = some ty)
    (hl : List.lookup t cfg.blocks = some blk)
    (hh : blk.handlerFor? (Program.unordered Γ).ctx ty = some hd)
    (hst : HasVal.valueOfStoredTy (P := Core.Expression) s₁.env.factory s₁.env.store hd.binder v)
    (ih : CmdGoal Γ Γ' f s c s₁ evs) :
    CfgGoal Γ Γ' f (.inBlock cfg t (c :: cs) tr s) evs
      (.atBlock cfg hd.target
        ⟨{ s₁.env with store := s₁.env.store.update hd.binder v }, s₁.heap, none, s₁.times⟩) := by
  intro refIns refPars ann fr fr' hok c' hc
  obtain ⟨rfl, -, s', tl, post, rest, rest', rfl, hs, hse, hcs, htl, hpost, hr⟩ :=
    cfgRel_inBlock hc
  obtain ⟨b, hb, rfl⟩ := lookup_frCfg.1 hl
  rw [frCfg_handlerFor] at hh
  obtain ⟨b', hl', -⟩ := lowered_lookup hok.rel.lower hb
  obtain ⟨s₀', evs₀, cs₀', s₁', evs', hrn, hev₀, he, hev, hs₁, hsv, hf₀⟩ :=
    (cmd_sim hrun hwf hm hrt hok hs hse hcs htl hpost hr h ih).2 v hx
  have hfs : s.env.factory = f := hs.safe.1
  have hty' : semDynTy (Program.unordered Γ').ctx s₀'.env.factory v = some ty := by
    rw [semDynTy_lowered hrun, hf₀, ← hfs]; exact hty
  have hh' : fr'.body.handlerFor? (Program.unordered Γ').ctx t ty = some hd := by
    rw [handlerFor_lowered hrun hok.rel.lower]; exact hh
  have hmem : hd ∈ fr.body.handlers := List.mem_of_find?_eq_some hh
  have hst' : HasVal.valueOfStoredTy (P := Core.Expression) s₁'.env.factory s₁'.env.store
      hd.binder v := by
    rw [hs₁.rel.factory]; exact storedTy_agree hst (hs₁.rel.offHeap _ (hok.rel.bindersOff hd hmem))
  refine ⟨_, evs₀ ++ evs', .trans _ hrn (step_one (StepCortex.cmd_caught he
      (hs₁.rel.exn.trans hx) hty' (lookup_frCfg.2 ⟨b', hl', rfl⟩)
      (by rw [frCfg_handlerFor]; exact hh') hst')),
    by simpa using hev₀.append hev, ?_⟩
  dsimp only [CfgRel]
  refine ⟨rfl, rfl, rfl, hs₁.update (fun p hp => (hok.temps p hp).1) (hok.rel.bindersOff hd hmem)
    hsv.2 hsv.1 (hok.binders hd hmem) fun m hm => hok.binders hd hmem m (hok.rvAnn _ m hm), rfl⟩

/-- An exception of a command of a block that escapes a frame with a `throws` clause is
simulated. -/
theorem throws_goal {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {f : Fac}
    (hwf : WellFormedSemanticEval (P := Core.Expression) f)
    (hm : HeapApiModel (Program.unordered Γ).ctx f)
    (hrt : RefTagModel (Program.unordered Γ).ctx f) {cfg : CFG Label IBlock} {t : Label}
    {c : IRCmd} {cs : List IRCmd} {tr : TransferCmd Label CortexExpression} {s s₁ : CState}
    {v : SemValue} {evs : Trace Core.Expression} {ty : LMonoTy} {th : TypeName} {blk : IBlock}
    (h : EvalIRCmd (Program.unordered Γ).ctx s c s₁ evs) (hx : s₁.exn = some v)
    (hty : semDynTy (Program.unordered Γ).ctx s.env.factory v = some ty)
    (hl : List.lookup t cfg.blocks = some blk)
    (hh : blk.handlerFor? (Program.unordered Γ).ctx ty = none)
    (hth : blk.throws = some th) (ih : CmdGoal Γ Γ' f s c s₁ evs) :
    CfgGoal Γ Γ' f (.inBlock cfg t (c :: cs) tr s) evs (.raised s₁ v) := by
  intro refIns refPars ann fr fr' hok c' hc
  obtain ⟨rfl, -, s', tl, post, rest, rest', rfl, hs, hse, hcs, htl, hpost, hr⟩ :=
    cfgRel_inBlock hc
  obtain ⟨b, hb, rfl⟩ := lookup_frCfg.1 hl
  rw [frCfg_handlerFor] at hh
  obtain ⟨b', hl', -⟩ := lowered_lookup hok.rel.lower hb
  obtain ⟨s₀', evs₀, cs₀', s₁', evs', hrn, hev₀, he, hev, hs₁, hsv, hf₀⟩ :=
    (cmd_sim hrun hwf hm hrt hok hs hse hcs htl hpost hr h ih).2 v hx
  have hty' : semDynTy (Program.unordered Γ').ctx s₀'.env.factory v = some ty := by
    rw [semDynTy_lowered hrun, hf₀, ← hs.safe.1]; exact hty
  have hh' : fr'.body.handlerFor? (Program.unordered Γ').ctx t ty = none := by
    rw [handlerFor_lowered hrun hok.rel.lower]; exact hh
  refine ⟨_, evs₀ ++ evs', .trans _ hrn
    (step_one (StepCortex.cmd_uncaught_throws he (hs₁.rel.exn.trans hx) hty'
      (lookup_frCfg.2 ⟨b', hl', rfl⟩)
      (by rw [frCfg_handlerFor]; exact hh') (hok.rel.throws.trans hth))),
    by simpa using hev₀.append hev, ?_⟩
  exact ⟨rfl, hs₁, hsv⟩

/-- An exception of a command of a block that escapes a frame without a `throws` clause is
simulated. -/
theorem nothrows_goal {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {f : Fac}
    (hwf : WellFormedSemanticEval (P := Core.Expression) f)
    (hm : HeapApiModel (Program.unordered Γ).ctx f)
    (hrt : RefTagModel (Program.unordered Γ).ctx f) {cfg : CFG Label IBlock} {t : Label}
    {c : IRCmd} {cs : List IRCmd} {tr : TransferCmd Label CortexExpression} {s s₁ : CState}
    {v : SemValue} {evs : Trace Core.Expression} {ty : LMonoTy} {blk : IBlock}
    (h : EvalIRCmd (Program.unordered Γ).ctx s c s₁ evs) (hx : s₁.exn = some v)
    (hty : semDynTy (Program.unordered Γ).ctx s.env.factory v = some ty)
    (hl : List.lookup t cfg.blocks = some blk)
    (hh : blk.handlerFor? (Program.unordered Γ).ctx ty = none)
    (hth : blk.throws = none) (ih : CmdGoal Γ Γ' f s c s₁ evs) :
    CfgGoal Γ Γ' f (.inBlock cfg t (c :: cs) tr s)
      (evs ++ uncaughtEvents (Program.unordered Γ).ctx s₁.env.factory s₁.env.store c)
      (.returned { s₁ with exn := none }) := by
  intro refIns refPars ann fr fr' hok c' hc
  obtain ⟨rfl, -, s', tl, post, rest, rest', rfl, hs, hse, hcs, htl, hpost, hr⟩ :=
    cfgRel_inBlock hc
  obtain ⟨b, hb, rfl⟩ := lookup_frCfg.1 hl
  rw [frCfg_handlerFor] at hh
  obtain ⟨b', hl', -⟩ := lowered_lookup hok.rel.lower hb
  obtain ⟨s₀', evs₀, cs₀', s₁', evs', hrn, hev₀, he, hev, hs₁, hsv, hf₀⟩ :=
    (cmd_sim hrun hwf hm hrt hok hs hse hcs htl hpost hr h ih).2 v hx
  have hty' : semDynTy (Program.unordered Γ').ctx s₀'.env.factory v = some ty := by
    rw [semDynTy_lowered hrun, hf₀, ← hs.safe.1]; exact hty
  have hh' : fr'.body.handlerFor? (Program.unordered Γ').ctx t ty = none := by
    rw [handlerFor_lowered hrun hok.rel.lower]; exact hh
  refine ⟨_, evs₀ ++ _, .trans _ hrn
    (step_one (StepCortex.cmd_uncaught_nothrows he (hs₁.rel.exn.trans hx) hty'
      (lookup_frCfg.2 ⟨b', hl', rfl⟩)
      (by rw [frCfg_handlerFor]; exact hh') (hok.rel.throws.trans hth))),
    ?_, hs₁.setExn none, rfl⟩
  rw [hs₁.rel.factory]
  simpa using hev₀.append
    (hev.append (uncaught_htrace hs₁.rel.offHeap (raiseSummary_lowered hrun h)))

/-! ## Transfers -/

/-- The output's configuration related to a configuration at the end of a block: the end of the
lowered block, after commands that run back to the same state with true assumptions and
assertions. -/
theorem cfgRel_end {Γ Γ' : UnorderedProgram} {f : Fac}
    {refPars : List (Core.Expression.Ident × LMonoTy)}
    {ann : Core.Expression.Ident → Option LMonoTy} {fr fr' : Fr} {cfg : CFG Label IBlock}
    {t : Label} {tr : TransferCmd Label CortexExpression} {s : CState} {c' : CConfig}
    (h : CfgRel Γ Γ' f refPars ann fr fr' (.inBlock cfg t [] tr s) c') :
    cfg = fr.cfg (Program.unordered Γ).ctx ∧ TrOff Γ tr ∧ ∃ s' evp,
      ReflTransTrace (StepCortex (Program.unordered Γ').ctx (EvalIRCmd (Program.unordered Γ').ctx))
        c' evp (.inBlock (fr'.cfg (Program.unordered Γ').ctx) t [] tr s') ∧
      HTrace [] evp ∧
      SRel Γ f ann (bodyTemps Γ fr.body) (bodyRefVars Γ refPars fr.body) s s' ∧ s.exn = none := by
  obtain ⟨rfl, htr, s', tl, post, rest, rest', rfl, hs, hse, hcs, -, ⟨evp, hrp, hhp⟩, hr⟩ :=
    cfgRel_inBlock h
  obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hcs.symm
  obtain rfl := Rest.nil_inv hr
  exact ⟨rfl, htr, s', evp, by simpa using hrp.steps (hs.rel.exn.trans hse) _ t [] tr, hhp, hs,
    hse⟩

/-- A conditional jump is simulated. -/
theorem goto_goal {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {f : Fac}
    {cfg : CFG Label IBlock} {t lt lf : Label} {e : Expr} {md : MD} {s : CState} {b : Bool}
    (hb : ceval (Program.unordered Γ).ctx s.env.factory s.env.store e =
      some (SemValue.ofBool s.env.factory.model.tcInterp b)) :
    CfgGoal Γ Γ' f (.inBlock cfg t [] (.condGoto e lt lf md) s) []
      (.atBlock cfg (if b then lt else lf) s) := by
  intro refIns refPars ann fr fr' hok c' hc
  obtain ⟨rfl, htr, s', evp, hrp, hhp, hs, hse⟩ := cfgRel_end hc
  have hb' : ceval (Program.unordered Γ').ctx s'.env.factory s'.env.store e =
      some (SemValue.ofBool s'.env.factory.model.tcInterp b) := by
    rw [ceval_lowered hrun (htr e lt lf md rfl) hs.rel.offHeap, hs.rel.factory]; exact hb
  refine ⟨.atBlock (fr'.cfg (Program.unordered Γ').ctx) (if b then lt else lf) s', evp,
    by simpa using ReflTransTrace.trans _ hrp (step_one (stepGoto hb' (hs.rel.exn.trans hse))),
    by simpa using hhp, ?_⟩
  exact ⟨rfl, rfl, rfl, hs, hse⟩

/-- A nondeterministic jump is simulated. -/
theorem nondet_goal {Γ Γ' : UnorderedProgram} {f : Fac} {cfg : CFG Label IBlock}
    {t lt lf : Label} {md : MD} {s : CState} (b : Bool) :
    CfgGoal Γ Γ' f (.inBlock cfg t [] (.nondetGoto lt lf md) s) []
      (.atBlock cfg (if b then lt else lf) s) := by
  intro refIns refPars ann fr fr' hok c' hc
  obtain ⟨rfl, -, s', evp, hrp, hhp, hs, hse⟩ := cfgRel_end hc
  refine ⟨.atBlock (fr'.cfg (Program.unordered Γ').ctx) (if b then lt else lf) s', evp,
    by simpa using ReflTransTrace.trans _ hrp (step_one (stepNondet b (hs.rel.exn.trans hse))),
    by simpa using hhp, ?_⟩
  exact ⟨rfl, rfl, rfl, hs, hse⟩

/-- A normal return is simulated. -/
theorem finish_goal {Γ Γ' : UnorderedProgram} {f : Fac} {cfg : CFG Label IBlock} {t : Label}
    {md : MD} {s : CState} : CfgGoal Γ Γ' f (.inBlock cfg t [] (.finish md) s) [] (.returned s) := by
  intro refIns refPars ann fr fr' hok c' hc
  obtain ⟨rfl, -, s', evp, hrp, hhp, hs, hse⟩ := cfgRel_end hc
  exact ⟨.returned s', evp ++ [], .trans _ hrp (step_one (stepFinish (hs.rel.exn.trans hse))),
    by simpa using hhp, hs, hse⟩


/-- The first command of the checked form of a command that stays in its block is no call. -/
theorem checked_head_noCall {Γ : UnorderedProgram} {vars : List (String × String)}
    {c₀ c : IRCmd} {tail : List IRCmd} (hk : LocalCmd c₀)
    (hck : checkedCmd Γ vars c₀ = c :: tail) : ¬ CallCmd c := by
  have hc : c ∈ checkedCmd Γ vars c₀ := hck ▸ List.mem_cons_self ..
  have hc' : c = c₀ ∨ ∃ b, c = .cmd b := by
    clear hck
    cases c₀ <;> simp only [LocalCmd] at hk <;> simp only [checkedCmd] at hc
    all_goals (repeat' split at hc) <;>
      simp only [List.mem_map, List.mem_cons, List.mem_append] at hc
    all_goals first | grind | (cases ‹Core.Expression.Ty›; grind)
  rcases hc' with rfl | ⟨b, rfl⟩
  · rintro (⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩) <;> exact hk
  · rintro (⟨_, _, _, _, ⟨⟩⟩ | ⟨_, _, _, _, _, ⟨⟩⟩)

/-- A call at the head of the input's block, in a block related to the output's, is reached by
the output after steps without events but true assumptions and assertions, at the same call,
in the same state; the input's checks `post₁` after the call, and the output's `post₁'`, are
followed by related commands, and are the same when the call is one of the unwrap of a nullable
reference. -/
theorem call_head {Γ Γ' : UnorderedProgram} {refPars : List (Core.Expression.Ident × LMonoTy)}
    {fr fr' : Fr}
    (t : Label) (tr : TransferCmd Label CortexExpression) {s' : CState}
    {tl post rest rest' cs : List IRCmd} {c : IRCmd} (hcc : CallCmd c) (hcs : c :: cs = tl ++ rest)
    (htl : ∀ c ∈ tl, ChkCmd Γ c) (hpost : PostOK Γ' post s') (hse' : s'.exn = none)
    (hr : Rest Γ Γ' fr.vars fr'.vars (bodyTemps Γ fr.body) (bodyRefVars Γ refPars fr.body)
      (· ∈ bodyCmds fr.body) rest rest') :
    ∃ evs₀ post₁ post₁' rest₁ rest₁', CmdOff Γ c ∧
      ReflTransTrace (StepCortex (Program.unordered Γ').ctx (EvalIRCmd (Program.unordered Γ').ctx))
        (.inBlock (fr'.cfg (Program.unordered Γ').ctx) t (tl ++ post ++ rest') tr s') evs₀
        (.inBlock (fr'.cfg (Program.unordered Γ').ctx) t (c :: post₁' ++ rest₁') tr s') ∧
      HTrace [] evs₀ ∧ cs = post₁ ++ rest₁ ∧ (∀ c ∈ post₁, ChkCmd Γ c) ∧
      (∀ lhs args md, c = .call lhs nullableValueName args md → post₁' = post₁) ∧
      Rest Γ Γ' fr.vars fr'.vars (bodyTemps Γ fr.body) (bodyRefVars Γ refPars fr.body)
        (· ∈ bodyCmds fr.body) rest₁ rest₁' := by
  have hchk : ¬ ChkCmd Γ c := by
    rintro ⟨_, _, _, hc', -⟩
    rcases hc' with rfl | rfl <;> simp [CallCmd] at hcc
  cases tl with
  | cons c₁ tl' => exact absurd (htl c₁ (.head _)) ((List.cons.inj hcs).1 ▸ hchk)
  | nil =>
    rw [List.nil_append] at hcs ⊢
    obtain ⟨evp, hrp, hhp⟩ := hpost
    have hfl := hrp.steps hse' (fr'.cfg (Program.unordered Γ').ctx) t rest' tr
    cases hr with
    | nil => cases hcs
    | check hc _ => exact absurd hc ((List.cons.inj hcs).1 ▸ hchk)
    | @lowered c₀ _ _ _ _ hk _ _ _ _ =>
      cases hck : checkedCmd (Program.unordered Γ).ctx fr.vars c₀ with
      | nil => exact absurd hck (checkedCmd_ne_nil _ _ _)
      | cons c' tail =>
        rw [hck, List.cons_append, List.cons.injEq] at hcs
        exact absurd (hcs.1 ▸ hcc) (checked_head_noCall hk hck)
    | write => obtain ⟨rfl, -⟩ := List.cons.inj hcs; simp [CallCmd, IRCmd.writeField] at hcc
    | new => obtain ⟨rfl, -⟩ := List.cons.inj hcs; simp [CallCmd] at hcc
    | newArray => obtain ⟨rfl, -⟩ := List.cons.inj hcs; simp [CallCmd] at hcc
    | @call _ post₁ post₁' rest₁ rest₁' _ _ hoff hpc _ hnu hr' =>
      simp only [List.cons_append, List.cons.injEq] at hcs
      obtain ⟨rfl, rfl⟩ := hcs
      exact ⟨evp, post₁, post₁', rest₁, rest₁', hoff, by simpa using hfl, hhp, rfl, hpc, hnu, hr'⟩
    | throw => obtain ⟨rfl, -⟩ := List.cons.inj hcs; simp [CallCmd] at hcc

/-- A call of the unwrap of a nullable reference whose precondition fails on its argument is
simulated: the output reaches the same call, which fails the same precondition on the same
argument, and writes the same value to the same target. -/
theorem unwrapNull_goal {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {f : Fac}
    {cfg : CFG Label IBlock} {t : Label} {lhs : List Core.Expression.Ident} {args : List Expr}
    {md : MD} {cs : List IRCmd} {tr : TransferCmd Label CortexExpression} {s : CState}
    {p : Procedure} {a : Expr} {n : SemValue} {x : Core.Expression.Ident} {ty : LTy}
    {pre : Precondition} {y : Core.Expression.Ident} {w : SemValue} {σ₁ : Store}
    (hp : (Program.unordered Γ).ctx.findProcedure? nullableValueName = some p)
    (hin : p.inputs = [(x, ty)]) (ha : args = [a])
    (hn : ceval (Program.unordered Γ).ctx s.env.factory s.env.store a = some n)
    (hpre : pre ∈ p.requires) (hfl : UnwrapFails (Program.unordered Γ).ctx s.env.factory x n pre)
    (hy : lhs = [y]) (hst : HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory s.env.store y w)
    (hw : SafeRef s.env.factory s.heap w)
    (hu : UpdateState Core.Expression s.env.store y w σ₁) :
    CfgGoal Γ Γ' f (.inBlock cfg t (.call lhs nullableValueName args md :: cs) tr s)
      [unwrapEvent (Program.unordered Γ).ctx s.env.factory x n pre md]
      (.inBlock cfg t cs tr ⟨{ s.env with store := σ₁ }, s.heap, none, s.times⟩) := by
  intro refIns refPars ann fr fr' hok c' hc
  obtain ⟨rfl, htr, s', tl, post, rest, rest', rfl, hs, hse, hcs, htl, hpost, hr⟩ :=
    cfgRel_inBlock hc
  obtain ⟨evs₀, post₁, post₁', rest₁, rest₁', hoff, hrn, hev₀, rfl, hpc, hnu, hr₁⟩ :=
    call_head t tr (.inl ⟨_, _, _, _, rfl⟩) hcs htl hpost (hs.rel.exn.trans hse) hr
  cases hnu _ _ _ rfl
  obtain ⟨p', hfp', hl⟩ := lowered_proc hrun hp
  subst ha hy
  obtain ⟨-, -, hee⟩ := ctx_erase hrun
  have hf : s'.env.factory = s.env.factory := hs.rel.factory
  have hyo : ¬ pfx.isPrefixOf y.name := (callOff hoff).1 y (.head _)
  have hn' : ceval (Program.unordered Γ').ctx s'.env.factory s'.env.store a = some n := by
    rw [ceval_lowered hrun (hoff.exprOff (by simp [ReadsOK]) (by simp [IRCmd.exprs])) hs.rel.offHeap,
      hf]; exact hn
  have hfl' : UnwrapFails (Program.unordered Γ').ctx s'.env.factory x n pre := by
    rw [hf]; simpa only [UnwrapFails, hee] using hfl
  obtain ⟨hu', hσ₁, hk₁⟩ := updateState_offHeap hu hyo hs.rel.offHeap
  have hst' := storedTy_agree hst (hs.rel.offHeap y hyo)
  have hw' : SafeRef s'.env.factory s'.heap w := by
    rw [hf]; exact hw.mono fun o ho ha => (hs.rel.outAlloc o ho).mpr ha
  have hstep := StepCortex.unwrapNull (Γ := (Program.unordered Γ').ctx)
    (EvalCmd := EvalIRCmd (Program.unordered Γ').ctx) (cfg := fr'.cfg (Program.unordered Γ').ctx)
    (t := t) (cs := post₁ ++ rest₁') (tr := tr) (md := md) hfp' (hl.inputs.trans hin) rfl hn'
    (by rw [hl.requires]; exact List.mem_append_left _ hpre) hfl' rfl (hf ▸ hst') hw' hu'
  have he : unwrapEvent (Program.unordered Γ').ctx s'.env.factory x n pre md =
      unwrapEvent (Program.unordered Γ).ctx s.env.factory x n pre md := by
    simp only [unwrapEvent, hee, hf]
  refine ⟨_, evs₀ ++ [unwrapEvent (Program.unordered Γ').ctx s'.env.factory x n pre md],
    hrn.trans _ (step_one hstep), ?_, ?_⟩
  · rw [he]
    have hk : HTrace [unwrapEvent (Program.unordered Γ).ctx s.env.factory x n pre md]
        [unwrapEvent (Program.unordered Γ).ctx s.env.factory x n pre md] :=
      .keep (sameValue_refl _) .nil
    simpa using HTrace.pre hev₀ hk
  · dsimp only [CfgRel]
    refine ⟨rfl, rfl, rfl, rfl, htr, ?_, rfl, post₁, [], rest₁, rest₁', rfl, by simp, hpc,
      ⟨[], .nil, .nil⟩, hr₁⟩
    have hw₁ := SRel.write hs (fun p hp => (hok.temps p hp).1) hk₁ hσ₁ hu hst hw hyo
    rwa [hse, hs.rel.exn.trans hse] at hw₁

end -- public section

end Cortex.HeapExplicit
