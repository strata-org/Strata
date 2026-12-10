/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.HeapExplicitCallsCallSim
import all Strata.Languages.Cortex.Semantics
import all Strata.Languages.Cortex.SafeRefsProps
import all Strata.Languages.Cortex.Module
import all Strata.Languages.Cortex.HeapExplicit
import all Strata.Languages.Cortex.HeapExplicitProps
import all Strata.Languages.Cortex.HeapExplicitSim
import all Strata.Languages.Cortex.HeapExplicitNew
import all Strata.Languages.Cortex.HeapExplicitCallsProc
import all Strata.Languages.Cortex.HeapExplicitCallsStep
import all Strata.Languages.Cortex.HeapExplicitCallsEvents
import all Strata.Languages.Cortex.HeapExplicitCallsCall
import all Strata.Languages.Cortex.HeapExplicitCallsEntry
import all Strata.Languages.Cortex.HeapExplicitCallsCallSim

/-! # Calls of an abstract procedure

A call of the input that takes its callee's contract is simulated by the same call in the
output, whose callee also takes the free contract `addRefContract` adds: its free preconditions
hold of the typed, safe arguments, and its free postconditions of the typed, safe results.

## Key results

- `callAbstract_sim`: the case `CallProc.abstract`.
-/

namespace Cortex.HeapExplicit

open Imperative Lambda Cortex.Sem

public section

/-- Keeping the types of a store composes. -/
private theorem KeepsTy.trans {f : Fac} {σ σ₁ σ₂ : Store} (h₁ : KeepsTy f σ σ₁)
    (h₂ : KeepsTy f σ₁ σ₂) : KeepsTy f σ σ₂ := fun y u t hy ht =>
  have ⟨u₁, hu₁, ht₁⟩ := h₁ y u t hy ht
  h₂ y u₁ t hu₁ ht₁

/-- A havoc at the stored types keeps the types of the store. -/
private theorem havocVars_keepsTy {f : Fac} {σ σ' : Store} {xs : List Core.Expression.Ident}
    (h : Calls.HavocVars (P := Core.Expression) f σ xs σ') : KeepsTy f σ σ' := by
  induction h with
  | update_none => exact KeepsTy.refl _ _
  | update_some hu ht _ ih => exact (updateState_keepsTy hu ht).trans ih

/-- The names of an initialization are distinct. -/
private theorem initStates_nodup {σ σ' : Store} {xs : List Core.Expression.Ident}
    {vs : List SemValue} (h : InitStates σ xs vs σ') : xs.Nodup := by
  induction h with
  | init_none => exact .nil
  | @init_some σ₀ x v σ₁ xs vs σ₂ h₁ h₂ ih =>
    refine List.nodup_cons.mpr ⟨fun hx => ?_, ih⟩
    cases h₁ with
    | init _ hs _ =>
    have hq1 := (initStates_bound h₂ x hx).2
    rw [hs] at hq1
    cases hq1

/-- Two pairs of a list whose first components are distinct, with the same first component, are
equal. -/
private theorem eq_of_nodup_fst {α β : Type _} {l : List (α × β)} (hl : (l.map Prod.fst).Nodup)
    {a b : α × β} (ha : a ∈ l) (hb : b ∈ l) (he : a.1 = b.1) : a = b := by
  induction l with
  | nil => cases ha
  | cons c l ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hl
    rcases List.mem_cons.mp ha with ha1 | ha1 <;> rcases List.mem_cons.mp hb with hb1 | hb1
    · rw [ha1, hb1]
    · subst ha1; exact absurd ⟨b, hb1, he.symm⟩ hl.1
    · subst hb1; exact absurd ⟨a, ha1, he⟩ hl.1
    · exact ih hl.2 ha1 hb1

/-- The inputs of a well-typed call hold values of their erased types in the callee's entry
store. -/
private theorem callFrame_inputsTyped {Γ : UnorderedProgram} {n : ProcName} {p : Procedure}
    (hfp : (Program.unordered Γ).ctx.findProcedure? n = some p) {f : Fac} {σ σ₀ : Store}
    {args : List Expr} {lhs : List Core.Expression.Ident}
    (hcf : CallFrame (Program.unordered Γ).ctx f σ p args lhs σ₀)
    {ann : Core.Expression.Ident → Option LMonoTy} (ht : TypedStore f ann σ)
    (hty : CallArgsTyped Γ ann lhs n args) :
    ∀ xt ∈ p.inputs, ∀ v m, σ₀ xt.1 = some v → (eraseTy Γ xt.2).toMonoType? = some m →
      IsOfTy f v m := by
  obtain ⟨htyi, -⟩ := hty p hfp
  have hce : eraseExpr (Program.unordered Γ).ctx = eraseExpr Γ := by
    funext e; unfold eraseExpr; rw [ctx_eraseMono]
  have hnd : (p.inputs.map Prod.fst).Nodup := by
    obtain ⟨_, _, _, _, _, -, -, -, hii, -, -⟩ := hcf
    exact initStates_nodup hii
  obtain ⟨-, hin, hch, ins, outs, hev, -, hval⟩ := callFrame_facts hcf
  intro xt hxt v m hv hm
  have hxi : xt.1 ∈ p.inputs.map Prod.fst := List.mem_map.mpr ⟨xt, hxt, rfl⟩
  rcases hval _ v hv with ⟨hg, -⟩ | ⟨xt', hxt', he⟩ | ⟨xt', hxt', he⟩
  · exact absurd hg (hin _ hxi)
  · obtain rfl := eq_of_nodup_fst hnd (List.of_mem_zip hxt').1 hxt he
    obtain ⟨e', he', hev'⟩ := evalExpressions_align hev xt' v hxt'
    rw [List.zip_map_left, List.mem_map] at he'
    obtain ⟨⟨e, xt''⟩, hez, hee⟩ := he'
    simp only [Prod.map, id, Prod.mk.injEq] at hee
    obtain ⟨rfl, rfl⟩ := hee
    obtain ⟨τ, hτ, -, hfv, htc⟩ := htyi e _ hez
    rw [hm] at hτ
    cases hτ
    rw [hce] at hev'
    exact eval_annTyped hfv htc ht hev'
  · exact absurd (he ▸ hxi) (hch _ (List.mem_map.mpr ⟨xt', (List.of_mem_zip hxt').1, rfl⟩)).2

/-- The outputs of a call that writes them back to typed targets hold values of their erased
types. -/
theorem outputs_typed {Γ : UnorderedProgram} {f : Fac} {σ σ₁ : Store}
    {ann : Core.Expression.Ident → Option LMonoTy} (ht : TypedStore f ann σ) :
    ∀ (lhs : List Core.Expression.Ident) (os : List (Core.Expression.Ident × LTy))
      (outs : List SemValue), ReadValues f σ₁ (os.map Prod.fst) outs →
      List.Rel₂ (HasVal.valueOfStoredTy (P := Core.Expression) f σ) lhs outs →
      (∀ x xt, (x, xt) ∈ lhs.zip os → ann x = (eraseTy Γ xt.2).toMonoType?) →
      ∀ xt ∈ os, ∀ v m, σ₁ xt.1 = some v → (eraseTy Γ xt.2).toMonoType? = some m →
        IsOfTy f v m
  | _, [], _, _, _, _, xt, hxt, _, _, _, _ => by cases hxt
  | [], _ :: _, _, hr, hrel, _, _, _, _, _, _, _ => by
    obtain ⟨_, _, rfl, -, -⟩ := readValues_cons hr
    cases hrel
  | x :: lhs, o :: os, outs, hr, hrel, hl, xt, hxt, v, m, hv, hm => by
    obtain ⟨u, outs', rfl, hu, hr'⟩ := readValues_cons hr
    cases hrel with
    | cons hst hrel' =>
    rcases List.mem_cons.mp hxt with rfl | hxt
    · cases hu.symm.trans hv
      obtain ⟨prev, ty, hp, h1, h2⟩ := hst
      have hpm := ht x prev m hp ((hl x xt (.head _)).trans hm)
      obtain rfl := Core.valueOfTy_unique h1 hpm
      exact h2
    · exact outputs_typed ht lhs os outs' hr' hrel' (fun y yt h => hl y yt (.tail _ h)) xt hxt
        v m hv hm

/-- A havoc keeps the names it does not bind unbound. -/
theorem havocVars_none {f : Fac} {σ σ' : Store} {xs : List Core.Expression.Ident}
    (h : Calls.HavocVars (P := Core.Expression) f σ xs σ') {y : Core.Expression.Ident}
    (hy : σ y = none) : σ' y = none := by
  induction h with
  | update_none => exact hy
  | update_some hu _ _ ih =>
    cases hu with
    | update hold _ hrest =>
    exact ih ((hrest y fun e => by rw [e, hy] at hold; cases hold).trans hy)

/-- Names whose values are read are bound. -/
theorem readValues_bound {f : Fac} {σ : Store} {xs : List Core.Expression.Ident}
    {vs : List SemValue} (h : ReadValues f σ xs vs) : ∀ x ∈ xs, (σ x).isSome := by
  induction h with
  | read_none => nofun
  | read_some hx _ _ ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · rw [hx]; rfl
    · exact ih y hy

/-- The entry checks of a procedure of the output are those of the input's. -/
private theorem entryChecks_ctx' {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ')
    {p p' : Procedure} (hp : p ∈ Γ.procedures) (hl : LoweredProc Γ p p') :
    entryChecks (Program.unordered Γ').ctx p' = entryChecks (Program.unordered Γ).ctx p := by
  cases hb : p.body with
  | some b => exact entryChecks_ctx hrun hp hl hb
  | none =>
    obtain ⟨hk, hc⟩ := run_keeps hrun
    have hcn := constrainedName?_lowered hrun
    have hac : addConstrainedVar (Program.unordered Γ').ctx =
        addConstrainedVar (Program.unordered Γ).ctx := by
      funext m x t; simp only [addConstrainedVar, hcn]
    simp only [entryChecks, constrainedVars, hl.bodyNone hb, hb, hl.inputs, hl.outputs, hl.md,
      hac, checkVar, checkOf_congr (Γ := (Program.unordered Γ).ctx)
        (Γ' := (Program.unordered Γ').ctx) hk hc]

/-- The free preconditions `addRefContract` adds hold at the output's entry of a call whose
reference inputs hold references safe in the heap `h`. -/
private theorem refRequires_hold' {Γ : UnorderedProgram} {f : Fac}
    (hm : HeapApiModel (Program.unordered Γ).ctx f) {p : Procedure} (hp : p ∈ Γ.procedures)
    {Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {σ₀ : Store} {h : SemValue}
    (hht : IsOfTy f h heapTy) (hbound : ∀ x ∈ p.inputs.map Prod.fst, (σ₀ x).isSome)
    (hin : ∀ xt ∈ p.inputs, ∀ v m, σ₀ xt.1 = some v → (eraseTy Γ xt.2).toMonoType? = some m →
      IsOfTy f v m) (hss : StoreSafe f h σ₀) :
    ∀ x ∈ refInputs Γ p, Core.Expression.eval f (bind σ₀ (ident heapVar) h) (entryAllocatedT x) =
      some (HasBool.ttVal (P := Core.Expression) f) := by
  intro x hx
  simp only [refInputs, List.mem_map, List.mem_filter] at hx
  obtain ⟨⟨x', t⟩, ⟨hxt, hr⟩, rfl⟩ := hx
  have hxi : x' ∈ p.inputs.map Prod.fst := List.mem_map.mpr ⟨_, hxt, rfl⟩
  have hxh : x' ≠ ident heapVar := fun e => (run_paramsOff hrun hp).1 x' hxi (e ▸ pfx_heapVar)
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hbound x' hxi)
  have hrt : (eraseTy Γ t).toMonoType? = some refTy := by
    apply isRefTy_mono
    unfold isRefTy
    revert hr
    cases eraseTy Γ t with
    | forAll vs m => cases vs <;> simp
  exact eval_entryAllocated hm (by simp [bind]) (by simp [bind, hxh, hv]) hht
    (hin (x', t) hxt v refTy hv hrt) (hss x' v hv)

/-- A global a call may write is one it passes. -/
private theorem writtenGlobals_callGlobals {Γ : UnorderedProgram} {p : Procedure}
    {y : Core.Expression.Ident} {t : LTy} (h : (y, t) ∈ writtenGlobals Γ p) :
    y ∈ callGlobals Γ p := by
  simp only [writtenGlobals, List.mem_filter] at h
  unfold callGlobals
  split
  · refine List.mem_map.mpr ⟨(y, t), List.mem_filter.mpr ⟨h.1, ?_⟩, rfl⟩
    simp only [Bool.or_eq_true]
    exact .inr h.2
  · exact List.mem_map.mpr ⟨(y, t), h.1, rfl⟩

/-- A call of the input that takes its callee's contract is simulated by the same call in the
output. -/
theorem callAbstract_sim {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {f : Fac}
    (hm : HeapApiModel (Program.unordered Γ).ctx f) {s : CState}
    {lhs : List Core.Expression.Ident} {n : ProcName} {args : List Expr} {md : MD}
    {p : Procedure} {σ₀ σ₁ : Store} {outs : List SemValue} {σL σ' : Store} {h' : SemValue}
    (hfp : (Program.unordered Γ).ctx.findProcedure? n = some p) (habs : p.isAbstract = true)
    (hcf : CallFrame (Program.unordered Γ).ctx s.env.factory s.env.store p args lhs σ₀)
    (hss0 : StoreSafe s.env.factory s.heap σ₀)
    (hhav : Havoc (Program.unordered Γ).ctx s.env.factory p σ₀ σ₁)
    (hh't : IsOfTy s.env.factory h' heapTy)
    (hwt : WellTagged (Program.unordered Γ).ctx s.env.factory h')
    (hgr : ∀ o, IsOfTy s.env.factory o refTy →
      apiHolds s.env.factory [("$h", s.heap), ("$o", o)] (allocatedT (apiVar "$h") (apiVar "$o")) →
      apiHolds s.env.factory [("$h", h'), ("$o", o)] (allocatedT (apiVar "$h") (apiVar "$o")))
    (hss1 : StoreSafe s.env.factory h' σ₁)
    (hcl : HeapClosed (Program.unordered Γ).ctx s.env.factory h') (hnd : lhs.Nodup)
    (hrd : ReadValues s.env.factory σ₁ (p.outputs.map Prod.fst) outs)
    (hrel : List.Rel₂ (HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory s.env.store)
      lhs outs) (hup : UpdateStates s.env.store lhs outs σL)
    (hgb : GlobalsBack (Program.unordered Γ).ctx s.env.factory p σL σ₁ σ') :
    CallGoal Γ Γ' f s lhs n args md ⟨{ s.env with store := σ' }, h', s.exn⟩
      (requiresEvents (Program.unordered Γ).ctx p md s.env.factory σ₀ ++
        checkEvents (Program.unordered Γ).ctx (entryChecks (Program.unordered Γ).ctx p)
          s.env.factory (heapStore σ₀ s.heap) ++
        assumeEnsuresEvents (Program.unordered Γ).ctx p s.env.factory σ₀ σ₁) := by
  intro ann ts rv s' hs hse hts hlhs hargs hgr' hga hty
  have hf : s.env.factory = f := hs.safe.1
  subst hf
  have hp : p ∈ Γ.procedures := List.mem_of_find?_eq_some hfp
  obtain ⟨p', hfp', hl⟩ := lowered_proc hrun hfp
  have hf' := hs.rel.factory
  obtain ⟨hc, hk⟩ := run_keeps hrun
  obtain ⟨hcf', hss', hentry⟩ := entry_lowered hrun hs hfp hl hcf hss0 hlhs hargs hga hty
  have hoff : OffHeap σ₀ (bind σ₀ (ident heapVar) s.heap) := hentry.offHeap
  obtain ⟨σ₁', hhav', hσ₁, hh1, hk1⟩ := havoc_lowered hrun hp hl hhav hoff (by simp [bind])
    hs.heapTy hh't
  have hout : NamesOff (p.outputs.map Prod.fst) := (run_paramsOff hrun hp).2.1
  obtain ⟨σL', hup', hσL, hkL⟩ := updateStates_offHeap hup hlhs hs.rel.offHeap
  have hhL : σL' (ident heapVar) = some s.heap := (hkL _ pfx_heapVar).trans hs.rel.heap
  obtain ⟨σ'', hgb', hσ'', hh'', hk''⟩ := globalsBack_lowered hrun hp hl hgb hσL hσ₁ hh1
    (LawfulHasVal.valueOfTy_isVal (P := Core.Expression) _ _ _ hh't) hhL
  have hss1' : StoreSafe s.env.factory h' σ₁' := by
    intro x v hx
    by_cases hxp : pfx.isPrefixOf x.name
    · by_cases hxh : x = ident heapVar
      · subst hxh
        rw [hh1] at hx
        cases hx
        exact safeRef_of_isOfTy hh't (by decide) (by decide) (by decide)
      · rw [show σ₁' x = none from (hk1 x hxp hxh).trans (hentry.fresh x hxp hxh)] at hx
        cases hx
    · exact hss1 x v ((hσ₁ x hxp).symm.trans hx)
  have hwt' : WellTagged (Program.unordered Γ').ctx s.env.factory h' := by
    rw [wellTagged_lowered hrun]; exact hwt
  have hcl' : HeapClosed (Program.unordered Γ').ctx s.env.factory h' :=
    heapClosed_congr (Γ₁ := (Program.unordered Γ).ctx) (Γ₂ := (Program.unordered Γ').ctx)
      hc.symm hk.symm (run_elemTys hrun).symm hcl
  have hcall : CallProc (Program.unordered Γ').ctx s' lhs n args md
      ⟨{ s'.env with store := σ'' }, h', s'.exn⟩
      (requiresEvents (Program.unordered Γ').ctx p' md s'.env.factory
          (bind σ₀ (ident heapVar) s.heap) ++
        checkEvents (Program.unordered Γ').ctx (entryChecks (Program.unordered Γ').ctx p')
          s'.env.factory (heapStore (bind σ₀ (ident heapVar) s.heap) s'.heap) ++
        assumeEnsuresEvents (Program.unordered Γ').ctx p' s'.env.factory
          (bind σ₀ (ident heapVar) s.heap) σ₁') := by
    refine .abstract hfp' (hl.isAbstract.trans habs) hcf' hss' (hf' ▸ hhav') (hf' ▸ hh't)
      (hf' ▸ hwt') ?_ (hf' ▸ hss1') (hf' ▸ hcl') hnd ?_ ?_ hup' ?_
    · rw [hf']
      exact fun o ho ha => hgr o ho ((hs.rel.outAlloc o ho).mp ha)
    · rw [hl.outputs, hf']; exact readValues_offHeap hrd hout hσ₁
    · rw [hf']; exact storedTys_offHeap hrel hlhs hs.rel.offHeap
    · rw [hf']; exact hgb'
  obtain ⟨-, hinG, hchG, -⟩ := callFrame_facts hcf
  have hσ₀G : ∀ g ∈ callGlobals (Program.unordered Γ).ctx p,
      σ₀ g = s.env.store g := (callFrame_facts hcf).1
  have hEtyped : ∀ g ∈ Γ.globals, g.1 ∈ callGlobals (Program.unordered Γ).ctx p → ∀ v m,
      σ₁ g.1 = some v → (eraseTy Γ g.2).toMonoType? = some m → IsOfTy s.env.factory v m := by
    intro g hg hgG v m hv hm
    cases h0 : σ₀ g.1 with
    | none => rw [havocVars_none hhav h0] at hv; cases hv
    | some u =>
      have hu : IsOfTy s.env.factory u m :=
        hs.typed g.1 u m ((hσ₀G g.1 hgG).symm.trans h0) ((hga g hg).trans hm)
      obtain ⟨u', hu', hut⟩ := havocVars_keepsTy hhav g.1 u m h0 hu
      exact Option.some.inj (hu'.symm.trans hv) ▸ hut
  have houtT := outputs_typed hs.typed lhs p.outputs outs hrd hrel
    (fun x xt hx => (hty p hfp).2 x xt hx)
  refine ⟨_, _, hcall, ?_, ?_, fun _ h => nomatch h.symm.trans hse⟩
  · have hins := callFrame_inputsTyped hfp hcf hs.typed hty
    refine HTrace.append (HTrace.append ?_ ?_) ?_
    · rw [hf']
      exact requiresEvents_htrace hrun hp hl hoff (fun _ =>
        refRequires_hold' hm hp hrun hs.heapTy (callFrame_inputs hcf) hins hss0)
    · have hbh : bind σ₀ (ident heapVar) s.heap (ident heapVar) = some s.heap := by simp [bind]
      rw [hf', entryChecks_ctx' hrun hp hl, heapStore_bound (h := s'.heap) hbh]
      have hoff' := offHeap_heapStore (h := s.heap) (h' := s'.heap) hoff
      rw [heapStore_bound hbh] at hoff'
      refine checkEvents_htrace hrun (entryChecks_chk hrun hp) hoff' ?_
      simp only [bind, heapStore, ite_true, show σ₀ (ident heapVar) = none from
        hentry.noHeap _ pfx_heapVar, Option.none_or]; rfl
    · rw [hf']
      refine assumeEnsures_htrace hrun hp hl hoff hσ₁ (fun _ => ?_)
      · refine refEnsures_hold hrun hp hm hσ₁ (by simp [bind]) hh1 hs.heapTy hh't hgr hcl hss1
          (fun y hy => ?_) (fun y hy => ?_)
        · simp only [refResults, List.mem_map, List.mem_filter, List.mem_append] at hy
          obtain ⟨⟨y', t⟩, ⟨hyo | hyw, hr⟩, rfl⟩ := hy
          · have hrt : (eraseTy Γ t).toMonoType? = some refTy := by
              apply isRefTy_mono
              unfold isRefTy
              revert hr
              cases eraseTy Γ t with
              | forAll vs m => cases vs <;> simp
            obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp
              (readValues_bound hrd y' (List.mem_map.mpr ⟨_, hyo, rfl⟩))
            exact ⟨v, hv, houtT (y', t) hyo v refTy hv hrt⟩
          · have hyG : y' ∈ callGlobals (Program.unordered Γ).ctx p :=
              writtenGlobals_callGlobals hyw
            have hrt : (eraseTy Γ t).toMonoType? = some refTy := by
              apply isRefTy_mono
              unfold isRefTy
              revert hr
              cases eraseTy Γ t with
              | forAll vs m => cases vs <;> simp
            obtain ⟨gv, hr', -⟩ := hgb
            obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (readValues_bound hr' y' hyG)
            exact ⟨u, hu, hEtyped (y', t) (List.mem_filter.mp hyw).1 hyG u refTy hu hrt⟩
        · simp only [refResults, List.mem_map, List.mem_filter, List.mem_append] at hy
          obtain ⟨⟨y', t⟩, ⟨hyo | hyw, -⟩, rfl⟩ := hy
          · exact .inr (List.mem_map.mpr ⟨_, hyo, rfl⟩)
          · exact .inl fun hyi => hinG y' hyi (writtenGlobals_callGlobals hyw)
  · exact caller_after hrun hs hts hlhs hgr' hga hrel hup hgb hσ'' hh''
      (fun y hy hyh => (hk'' y hy hyh).trans (hkL y hy)) hss1.composite hcl hh't hgr
      (fun v hv => .inl (hss1.readValues hrd v hv)) ⟨hh't, hwt⟩ (fun _ _ => .rfl) hEtyped

end -- public section

end Cortex.HeapExplicit
