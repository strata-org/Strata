/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsEntry
import all Strata.Languages.Cortex.Semantics
import all Strata.Languages.Cortex.SafeRefsProps
import all Strata.Languages.Cortex.Module
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicit
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitProps
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitSim
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitNew
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsProc
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsStep
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsEvents
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsCall
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsEntry

/-! # Calls of a procedure with a body

A call of the input that runs its callee's body, to a normal return or to an exception, is
simulated by the same call in the output, which runs the lowered body.

## Key results

- `callNormal_sim`, `callRaised_sim`: the cases `CallProc.normal` and `CallProc.raised`.
- `ensuresEvents_htrace_of`, `ensuresEvents_htrace`: the postcondition assertions of a normal
  return, of a list of postconditions in the input and in the output, and of a procedure and of
  its lowering, are related.
-/

namespace Cortex.HeapExplicit

open Imperative Lambda Cortex.Sem

public section

/-- A value of the type of the value a name holds is one of the type of the value it holds in a
store that agrees there. -/
theorem storedTy_agree {f : Fac} {σ σ' : Store} {x : Core.Expression.Ident} {v : SemValue}
    (h : HasVal.valueOfStoredTy (P := Core.Expression) f σ x v) (hx : σ' x = σ x) :
    HasVal.valueOfStoredTy (P := Core.Expression) f σ' x v := by
  obtain ⟨prev, ty, hp, h1, h2⟩ := h
  exact ⟨prev, ty, hx.trans hp, h1, h2⟩

/-- `storedTy_agree` for the targets of a call, which have no prefix `$heap`. -/
theorem storedTys_offHeap {f : Fac} {σ σ' : Store} {xs : List Core.Expression.Ident}
    {vs : List SemValue} (h : List.Rel₂ (HasVal.valueOfStoredTy (P := Core.Expression) f σ) xs vs)
    (hx : NamesOff xs) (hσ : OffHeap σ σ') :
    List.Rel₂ (HasVal.valueOfStoredTy (P := Core.Expression) f σ') xs vs := by
  induction h with
  | nil => exact .nil
  | cons hv _ ih =>
    exact .cons (storedTy_agree hv (hσ _ (hx _ (.head _))))
      (ih fun y hy => hx y (.tail _ hy))

/-- The inputs of a callee are bound in its entry store. -/
theorem callFrame_inputs {Γ : UnorderedProgram} {f : Fac} {σ σ₀ : Store} {p : Procedure}
    {args : List Expr} {lhs : List Core.Expression.Ident}
    (h : CallFrame Γ f σ p args lhs σ₀) : ∀ x ∈ p.inputs.map Prod.fst, (σ₀ x).isSome := by
  obtain ⟨gvals, ins, outs, σG, σI, -, -, -, hii, -, hio⟩ := h
  intro x hx
  rw [initStates_keepBound hio ((initStates_bound hii) x hx).1]
  exact ((initStates_bound hii) x hx).1

/-- An update by values of the types the names hold, then a copy of globals from a store `σE`:
each value the final store binds is one `σ` bound at that name, up to its type, or the value of
a global in `σE`. -/
theorem after_writes {f : Fac} {Γ : UnorderedProgram} {p : Procedure} {σ σL σE σ' : Store}
    {lhs : List Core.Expression.Ident} {outs : List SemValue}
    (hrel : List.Rel₂ (HasVal.valueOfStoredTy (P := Core.Expression) f σ) lhs outs)
    (hup : UpdateStates σ lhs outs σL) (hgb : GlobalsBack Γ f p σL σE σ') :
    ∀ y v, σ' y = some v → (∃ u, σ y = some u ∧ ∀ m, IsOfTy f u m → IsOfTy f v m) ∨
      (y ∈ callGlobals Γ p ∧ σE y = some v) := by
  obtain ⟨gvals, hr, hu⟩ := hgb
  intro y v hv
  rcases updateStates_read (readValues_rel₂ hr) hu y v hv with h1 | ⟨hy, hyv⟩
  · rcases updateStates_read hrel hup y v h1 with h2 | ⟨-, prev, ty, hp, ht1, ht2⟩
    · exact .inl ⟨v, h2, fun _ h => h⟩
    · exact .inl ⟨prev, hp, fun m hm => ⟨ht2.1, hm.2.trans (ht1.2.symm.trans ht2.2)⟩⟩
  · exact .inr ⟨hy, hyv⟩

/-- A global the call passes is a global. -/
theorem callGlobals_mem {Γ : UnorderedProgram} {p : Procedure} {y : Core.Expression.Ident}
    (hy : y ∈ callGlobals Γ p) : ∃ g ∈ Γ.globals, g.1 = y := by
  unfold callGlobals at hy
  split at hy <;> obtain ⟨g, hg, he⟩ := List.mem_map.mp hy
  · exact ⟨g, (List.mem_filter.mp hg).1, he⟩
  · exact ⟨g, hg, he⟩

/-- Copying the globals back keeps a store typed: if the caller's store and the globals read from
the callee's store hold values of their declared types, so does the resulting store. -/
theorem globalsBack_typed {Γ : UnorderedProgram} {f : Fac}
    {ann : Core.Expression.Ident → Option LMonoTy} {p : Procedure} {σ σE σG : Store}
    (ht : TypedStore f ann σ) (hga : GlobalsAnn Γ ann)
    (hEt : ∀ g ∈ Γ.globals, g.1 ∈ callGlobals (Program.unordered Γ).ctx p → ∀ v m,
      σE g.1 = some v → (eraseTy Γ g.2).toMonoType? = some m → IsOfTy f v m)
    (hgb : GlobalsBack (Program.unordered Γ).ctx f p σ σE σG) : TypedStore f ann σG := by
  obtain ⟨gvals, hr, hu⟩ := hgb
  intro y v m hv hm
  rcases updateStates_read (readValues_rel₂ hr) hu y v hv with h | ⟨hy, hyv⟩
  · exact ht y v m h hm
  · obtain ⟨g, hg, rfl⟩ := callGlobals_mem hy
    exact hEt g hg hy v m hyv ((hga g hg).symm.trans hm)

/-- The entry checks of a lowered procedure that runs a body are the input's, and are checks. -/
theorem entryChecks_ctx {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {p p' : Procedure}
    (hp : p ∈ Γ.procedures) (hl : LoweredProc Γ p p') {b : Body} (hb : p.body = some b) :
    entryChecks (Program.unordered Γ').ctx p' = entryChecks (Program.unordered Γ).ctx p := by
  obtain ⟨b', hb', hlow⟩ := hl.bodySome b hb
  have h := entryChecks_lowered (p' := { p' with body := some b' }) hrun hl.inputs hl.outputs
    hl.md hb rfl hlow hp
  simp only [entryChecks, hb'] at h ⊢
  exact h

/-- The premise of a call of the unwrap of a nullable reference that no precondition of the
callee that is not free fails at its entry store carries to the output's call, from an entry
store that agrees off the heap's names: the preconditions the output adds are free. -/
theorem unwrapReq_lowered {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {p p' : Procedure}
    (hp : p ∈ Γ.procedures) (hl : LoweredProc Γ p p') {n : ProcName} {f : Fac} {σ₀ σ₀' : Store}
    {hv hv' : SemValue} (hσ : OffHeap (bindHeap σ₀ hv) σ₀')
    (hh : σ₀' heapIdent = bindHeap σ₀ hv heapIdent)
    (h : n = nullableValueName → ∀ pre ∈ p.requires, pre.free = false →
      Core.Expression.eval f (bindHeap σ₀ hv) (eraseExpr (Program.unordered Γ).ctx pre.cond) ≠
        some (HasBool.ffVal (P := Core.Expression) f)) :
    n = nullableValueName → ∀ pre ∈ p'.requires, pre.free = false →
      Core.Expression.eval f (bindHeap σ₀' hv') (eraseExpr (Program.unordered Γ').ctx pre.cond) ≠
        some (HasBool.ffVal (P := Core.Expression) f) := by
  intro hn pre hpre hfree
  have hb : bindHeap σ₀' hv' = σ₀' := by
    cases hs : σ₀ heapIdent with
    | none => exact bindHeap_of_some (hh.trans (bindHeap_of_none hs))
    | some u => exact bindHeap_of_some (v := u) (hh.trans (by simp [bindHeap, hs]))
  rw [hb]
  rw [hl.requires, List.mem_append] at hpre
  rcases hpre with hpre | hpre
  · obtain ⟨-, -, hee⟩ := ctx_erase hrun
    rw [hee, ctx_eraseExpr Γ, eval_heapAgree (hS := run_stateFunctions_nil (Γ := Γ) hrun)
      ((run_contractOff hrun hp).1 pre hpre) hσ hh,
      ← ctx_eraseExpr Γ]
    exact h hn pre hpre hfree
  · split at hpre
    · cases hpre
    · simp only [refRequires, List.mem_map] at hpre
      obtain ⟨x, -, rfl⟩ := hpre
      cases hfree

/-- The entry checks of a procedure of the input are checks that name no variable with the prefix
`$heap`. -/
theorem entryChecks_chk {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {p : Procedure}
    (hp : p ∈ Γ.procedures) :
    ∀ c ∈ entryChecks (Program.unordered Γ).ctx p, ChkCmd Γ (.cmd c) := by
  intro c hc
  simp only [entryChecks, List.mem_flatMap] at hc
  obtain ⟨⟨x, t⟩, hx, hc⟩ := hc
  exact checkVar_chk (run_predOff hrun)
    ((run_paramsOff hrun hp).1 _ (List.mem_map.mpr ⟨_, hx, rfl⟩)) c hc

/-- The free preconditions `addRefContract` adds hold at the output's entry of a call of a
procedure with a body, whose inputs assumed safe hold values of their types that are safe. -/
theorem refRequires_hold {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {f : Fac}
    (hm : HeapApiModel (Program.unordered Γ).ctx f) {p : Procedure} (hp : p ∈ Γ.procedures)
    {b : Body} (hb : p.body = some b) {σ₀ : Store} {h : SemValue} (hht : IsOfTy f h heapTy)
    (hbound : ∀ x ∈ p.inputs.map Prod.fst, (σ₀ x).isSome)
    (hrefs : RefsHold f (bodyRefVars Γ (refParams Γ p) b) σ₀) (hss : StoreSafe f h σ₀) :
    ∀ x t, (x, t) ∈ refInputs Γ p →
      Core.Expression.eval f (bind σ₀ (ident heapVar) h)
          (safeT t (apiVar heapVar) (apiVar x.name)) =
        some (HasBool.ttVal (P := Core.Expression) f) := by
  intro x t hx
  obtain ⟨ty, hxt, hst⟩ := mem_refInputs hx
  have hxi : x ∈ p.inputs.map Prod.fst := List.mem_map.mpr ⟨_, hxt, rfl⟩
  have hxo : ¬ pfx.isPrefixOf x.name := (run_paramsOff hrun hp).1 x hxi
  have hxh : x ≠ ident heapVar := fun e => hxo (e ▸ pfx_heapVar)
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hbound x hxi)
  have hmem : (x.name, t) ∈ bodyRefVars Γ (refParams Γ p) b :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨(x, t),
      List.mem_filterMap.mpr ⟨(x, ty), List.mem_append_left _ hxt,
        by simp only [hst, Option.map_some]⟩, rfl⟩))
  obtain ⟨m, hl⟩ := Option.isSome_iff_exists.mp
    (List.lookup_isSome_iff.mpr ⟨_, hmem, beq_self_eq_true _⟩)
  have hmt := (run_refVarsTyped hrun hp hb hl).1 (x, ty)
    (List.mem_append_left _ (List.mem_append_left _ hxt)) rfl
  cases hst.symm.trans hmt
  obtain ⟨hs, hvt⟩ := hrefs x.name t hl
  exact eval_entryAllocated hm (by simp [bind]) (by simp [bind, hxh, hv]) hs hht (hvt v hv)
    (hss x v hv)

/-- The caller's state after a call that copied the globals back and then wrote the targets
`xs`, is related to the output's, which did the same. -/
theorem caller_afterRaised {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {f : Fac}
    {ann : Core.Expression.Ident → Option LMonoTy} {ts : List (String × LMonoTy)}
    {rv : List (String × LMonoTy)} {s s' : CState} (hs : SRel Γ f ann ts rv s s')
    (hts : ∀ p ∈ ts, pfx.isPrefixOf p.1 ∧ ident p.1 ≠ ident heapVar)
    {xs : List Core.Expression.Ident} (hxs : NamesOff xs)
    (hgr : GlobalsRef Γ rv) (hga : GlobalsAnn Γ ann) {p : Procedure}
    {σE σG σ' σ'' : Store} {vals : List SemValue} {hE hE' : SemValue} {ex : Option SemValue}
    (hgb : GlobalsBack (Program.unordered Γ).ctx s.env.factory p s.env.store σE σG)
    (hrel : List.Rel₂ (HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory σG) xs vals)
    (hup : UpdateStates σG xs vals σ')
    (hσ'' : OffHeap σ' σ'') (hh'' : σ'' (ident heapVar) = some hE)
    (hk'' : ∀ y : Core.Expression.Ident, pfx.isPrefixOf y.name → y ≠ ident heapVar →
      σ'' y = s'.env.store y)
    (hEsafe : StoreSafe f hE σE) (hEcl : HeapClosed (Program.unordered Γ).ctx f hE)
    (hEcon : HeapConstrained (Program.unordered Γ).ctx f hE)
    (hEty : IsOfTy f hE heapTy) (hgrow : AllocGrows f s.heap hE)
    (hvalsSafe : ∀ v ∈ vals, WriteSafe f hE v)
    (hEout : IsOfTy f hE' heapTy ∧ WellTagged Γ f hE')
    (hEalloc : ∀ o, IsOfTy f o compositeTy →
      (apiHolds f [("$h", hE'), ("$o", o)] (allocatedT (apiVar "$h") (apiVar "$o")) ↔
        apiHolds f [("$h", hE), ("$o", o)] (allocatedT (apiVar "$h") (apiVar "$o"))))
    (hEtyped : ∀ g ∈ Γ.globals, g.1 ∈ callGlobals (Program.unordered Γ).ctx p → ∀ v m,
      σE g.1 = some v → (eraseTy Γ g.2).toMonoType? = some m → IsOfTy f v m) :
    SRel Γ f ann ts rv ⟨{ s.env with store := σ' }, hE, ex, s.times⟩
      ⟨{ s'.env with store := σ'' }, hE', ex, s'.times⟩ := by
  obtain ⟨hf, hss, -⟩ := hs.safe
  subst hf
  have hG : NamesOff (callGlobals (Program.unordered Γ).ctx p) := fun x hx => by
    obtain ⟨g, hg, rfl⟩ := callGlobals_mem hx
    exact run_globalsOff hrun _ (List.mem_map.mpr ⟨g, hg, rfl⟩)
  obtain ⟨gvals, hr, hu⟩ := hgb
  -- a value of the final store is one of the caller's or of a global of the callee, up to type
  have hw : ∀ y v, σ' y = some v → (∃ u, s.env.store y = some u ∧
      ∀ m, IsOfTy s.env.factory u m → IsOfTy s.env.factory v m) ∨
      (∃ u, (y ∈ callGlobals (Program.unordered Γ).ctx p ∧ σE y = some u) ∧
        ∀ m, IsOfTy s.env.factory u m → IsOfTy s.env.factory v m) := by
    intro y v hv
    have hG' : ∀ u, σG y = some u → (∃ w, s.env.store y = some w ∧
        ∀ m, IsOfTy s.env.factory w m → IsOfTy s.env.factory u m) ∨
        (∃ w, (y ∈ callGlobals (Program.unordered Γ).ctx p ∧ σE y = some w) ∧
          ∀ m, IsOfTy s.env.factory w m → IsOfTy s.env.factory u m) := fun u hu' =>
      (updateStates_read (readValues_rel₂ hr) hu y u hu').imp (fun h => ⟨u, h, fun _ h => h⟩)
        fun ⟨hy, hyu⟩ => ⟨u, ⟨hy, hyu⟩, fun _ h => h⟩
    rcases updateStates_read hrel hup y v hv with h1 | ⟨-, prev, ty, hp, ht1, ht2⟩
    · exact hG' v h1
    · have hpv : ∀ m, IsOfTy s.env.factory prev m → IsOfTy s.env.factory v m :=
        fun m hm => ⟨ht2.1, hm.2.trans (ht1.2.symm.trans ht2.2)⟩
      rcases hG' prev hp with ⟨w, hw, hwt⟩ | ⟨w, hw, hwt⟩
      · exact .inl ⟨w, hw, fun m h => hpv m (hwt m h)⟩
      · exact .inr ⟨w, hw, fun m h => hpv m (hwt m h)⟩
  refine ⟨⟨hs.rel.factory, hσ'', hh'', fun q hq => ?_, rfl, hEout, hEalloc⟩,
    ⟨rfl, ((hss.mono hgrow).updateStates hu (hEsafe.readValues hr)).updateStates hup hvalsSafe,
      hEcl⟩, hEty, fun y m hy => ⟨(hs.refs y m hy).1, fun v hv => ?_⟩, fun y v m hv hm => ?_,
      fun y hy => ?_, hEcon⟩
  · obtain ⟨u, hu', hut⟩ := hs.rel.temps q hq
    exact ⟨u, (hk'' _ (hts q hq).1 (hts q hq).2).trans hu', hut⟩
  · rcases hw _ v hv with ⟨u, hu', hut⟩ | ⟨u, ⟨hyG, hyu⟩, hut⟩
    · exact hut _ ((hs.refs y m hy).2 u hu')
    · obtain ⟨g, hg, he⟩ := callGlobals_mem hyG
      have hgt := hgr.2 y m hy g hg (by rw [he]; rfl)
      exact hut _ (hEtyped g hg (he ▸ hyG) u m (he ▸ hyu) (safeMono_mono hgt))
  · rcases hw y v hv with ⟨u, hu', hut⟩ | ⟨u, ⟨hyG, hyu⟩, hut⟩
    · exact hut _ (hs.typed y u m hu' hm)
    · obtain ⟨g, hg, rfl⟩ := callGlobals_mem hyG
      exact hut _ (hEtyped g hg hyG u m hyu ((hga g hg).symm.trans hm))
  · have hyl : y ∉ xs := fun h => hxs y h hy
    have hyG : y ∉ callGlobals (Program.unordered Γ).ctx p := fun h => hG y h hy
    simp only
    rw [updateStates_keep hup hyl, updateStates_keep hu hyG]
    exact hs.noHeap y hy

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

/-- The postcondition assertions of related states are related. -/
theorem posts_htrace {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {f : Fac} {σ σ' : Store}
    (hσ : ∀ x : Core.Expression.Ident, ¬ pfx.isPrefixOf x.name → x ≠ Core.CoreIdent.mkOld heapVar →
      σ' x = σ x) (hh : σ' heapIdent = σ heapIdent) :
    ∀ L : List Postcondition, (∀ post ∈ L, ∀ x ∈ LocExpr.fvs post.cond,
      ¬ pfx.isPrefixOf x.name ∧ x ≠ Core.CoreIdent.mkOld heapVar) →
    (∀ post ∈ L, post.cond.timePure = true) →
    HTrace (postEvents Event.assert (Program.unordered Γ).ctx f σ L)
      (postEvents Event.assert (Program.unordered Γ').ctx f σ' L)
  | [], _, _ => .nil
  | post :: L, hL, hLo => by
    obtain ⟨-, -, hee⟩ := ctx_erase hrun
    have hv := eval_offOld (f := f) (e := post.cond) (hLo post (.head _)) (fun x hx => by
        obtain ⟨h1, h2⟩ := hL post (.head _) x hx
        simp only [reservedName, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
        exact ⟨by simpa using h1, fun he => h2 (by cases x; simp_all [Core.CoreIdent.mkOld])⟩)
      hσ hh (Program.unordered Γ).ctx (run_stateFunctions_nil (Γ := Γ) hrun)
    simp only [postEvents, List.map_cons, hee] at ⊢
    have ih := posts_htrace hrun (f := f) hσ hh L (fun p hp => hL p (.tail _ hp))
      fun p hp => hLo p (.tail _ hp)
    simp only [postEvents, hee] at ih
    exact .keep ⟨rfl, rfl, trivial, rfl, rfl, hv⟩ ih

/-- The postcondition assertions of a normal return of a procedure with the postconditions `ens`,
the inputs `ins` and the outputs `outs`, in the input and in the output, are related, for
inputs and postconditions that read no name with the prefix `$heap` nor `old $heap`, from entry
stores that agree off the heap's names, at return states of the same factory whose stores agree
off those names. -/
theorem ensuresEvents_htrace_of {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ')
    {ens : List Postcondition} {ins outs : List Core.Expression.Ident} (hins : NamesOff ins)
    (hens : ∀ post ∈ ens, ∀ x ∈ LocExpr.fvs post.cond,
      ¬ pfx.isPrefixOf x.name ∧ x ≠ Core.CoreIdent.mkOld heapVar)
    (henso : ∀ post ∈ ens, post.cond.timePure = true)
    {σ₀ σ₀' : Store} (hσ₀ : OffHeap σ₀ σ₀') {sE sE' : CState}
    (hf : sE'.env.factory = sE.env.factory) (hσ : OffHeap sE.env.store sE'.env.store)
    (hnh : sE.env.store heapIdent = none) (hh : sE'.env.store heapIdent = some sE.heap) :
    HTrace (ensuresEvents (Program.unordered Γ).ctx ens ins outs σ₀ sE)
      (ensuresEvents (Program.unordered Γ').ctx ens ins outs σ₀' sE') := by
  have hnm : ∀ g : String, Core.CoreIdent.mkOld g ≠ heapIdent := fun g e =>
    mkOld_ne_heapVar g (congrArg (·.name) (e.trans heapIdent_eq))
  have hin : heapIdent ∉ ins ∨ heapIdent ∈ outs := .inl (heapIdent_eq ▸ heapVar_not_mem hins)
  have hst : ∀ x : Core.Expression.Ident, ¬ pfx.isPrefixOf x.name →
      x ≠ Core.CoreIdent.mkOld heapVar →
      postStore (entryOld (Program.unordered Γ').ctx ins outs σ₀') sE'.env.store x =
      postStore (entryOld (Program.unordered Γ).ctx ins outs σ₀)
        (bindHeap sE.env.store sE.heap) x :=
    fun x hx hxo => by
      have hne : x ≠ heapIdent := fun e => hx (e ▸ heapIdent_eq ▸ pfx_heapVar)
      simp only [postStore, bindHeap, hne, ↓reduceIte, entryOld_agree hrun hins hσ₀ hx hxo,
        hσ x hx]
  have hhh : postStore (entryOld (Program.unordered Γ').ctx ins outs σ₀') sE'.env.store
        heapIdent =
      postStore (entryOld (Program.unordered Γ).ctx ins outs σ₀)
        (bindHeap sE.env.store sE.heap) heapIdent := by
    simp only [postStore, entryOld_none (Γ := (Program.unordered Γ').ctx) hnm hin,
      entryOld_none (Γ := (Program.unordered Γ).ctx) hnm hin, Option.none_or,
      bindHeap_of_none hnh, hh]
  unfold ensuresEvents
  have hpf : ∀ post ∈ ens.filter (!·.free), post.cond.timePure = true := fun post hpost =>
    henso post (List.mem_filter.mp hpost).1
  rw [postEventsAt_of_timePure hpf, postEventsAt_of_timePure hpf]
  rw [hf, bindHeap_of_some (σ := sE'.env.store) (h := sE'.heap) (hh ▸ rfl : sE'.env.store heapIdent = some sE.heap)]
  exact posts_htrace hrun (f := sE.env.factory) hst hhh (ens.filter (!·.free))
    (fun post hpost x hx => hens post (List.mem_filter.mp hpost).1 x hx)
    fun post hpost => henso post (List.mem_filter.mp hpost).1

/-- The postcondition assertions of a normal return of a procedure of the input and of its
lowering are related, from entry stores that agree off the heap's names, at return states of the
same factory whose stores agree off those names. -/
theorem ensuresEvents_htrace {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {p p' : Procedure}
    (hp : p ∈ Γ.procedures) (hl : LoweredProc Γ p p') {σ₀ σ₀' : Store} (hσ₀ : OffHeap σ₀ σ₀')
    {sE sE' : CState} (hf : sE'.env.factory = sE.env.factory)
    (hσ : OffHeap sE.env.store sE'.env.store) (hnh : sE.env.store heapIdent = none)
    (hh : sE'.env.store heapIdent = some sE.heap) :
    HTrace (ensuresEvents (Program.unordered Γ).ctx p.ensures (p.inputs.map Prod.fst)
        (p.outputs.map Prod.fst) σ₀ sE)
      (ensuresEvents (Program.unordered Γ').ctx p'.ensures (p'.inputs.map Prod.fst)
        (p'.outputs.map Prod.fst) σ₀' sE') := by
  have hens : p'.ensures.filter (!·.free) = p.ensures.filter (!·.free) := by
    simp only [hl.ensures, List.filter_append]
    split
    · simp
    · simp [refEnsures_free]
  have he : ensuresEvents (Program.unordered Γ').ctx p'.ensures (p.inputs.map Prod.fst)
      (p.outputs.map Prod.fst) σ₀' sE' = ensuresEvents (Program.unordered Γ').ctx p.ensures
      (p.inputs.map Prod.fst) (p.outputs.map Prod.fst) σ₀' sE' := by
    simp only [ensuresEvents, hens]
  rw [hl.inputs, hl.outputs, he]
  exact ensuresEvents_htrace_of hrun (run_paramsOff hrun hp).1 (fun post hpost x hx => by
      have h := (run_contractOff hrun hp).2 post hpost x hx
      simp only [reservedName, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
      exact ⟨by simpa using h.1, fun he => h.2 (by rw [he])⟩)
    (run_progTimePure hrun hp).2.1 hσ₀ hf hσ hnh hh

/-- A call of the input that runs its callee's body to a normal return is simulated by the
same call in the output, given the simulation of the body (`BodyGoal`). -/
theorem callNormal_sim {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {f : Fac}
    (hm : HeapApiModel (Program.unordered Γ).ctx f) {s : CState}
    {lhs : List Core.Expression.Ident} {n : ProcName} {args : List Expr} {md : MD}
    {p : Procedure} {σ₀ : Store} {evs : Trace Core.Expression} {sE : CState} {outs : List SemValue}
    {σG σ' : Store} (hfp : (Program.unordered Γ).ctx.findProcedure? n = some p)
    (habs : p.isAbstract = false)
    (hcf : CallFrame (Program.unordered Γ).ctx s.env.factory s.env.store p args lhs σ₀)
    (hss0 : StoreSafe s.env.factory s.heap σ₀)
    (hnu : n = nullableValueName → ∀ pre ∈ p.requires, pre.free = false →
      Core.Expression.eval s.env.factory (bindHeap σ₀ s.heap)
        (eraseExpr (Program.unordered Γ).ctx pre.cond) ≠
        some (HasBool.ffVal (P := Core.Expression) s.env.factory)) (hnd : lhs.Nodup)
    (hrd : ReadValues s.env.factory sE.env.store (p.outputs.map Prod.fst) outs)
    (hgb : GlobalsBack (Program.unordered Γ).ctx s.env.factory p s.env.store sE.env.store σG)
    (hrel : List.Rel₂ (HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory σG) lhs outs)
    (hup : UpdateStates σG lhs outs σ')
    (ih : BodyGoal Γ Γ' f p (CState.init ⟨σ₀, s.env.factory⟩ s.heap) evs (.returned sE)) :
    CallGoal Γ Γ' f s lhs n args md ⟨{ s.env with store := σ' }, sE.heap, s.exn, s.times⟩
      (requiresEvents (Program.unordered Γ).ctx p md s.env.factory (bindHeap σ₀ s.heap) ++
        checkEvents (Program.unordered Γ).ctx (entryChecks (Program.unordered Γ).ctx p)
          s.env.factory (heapStore σ₀ s.heap) ++ evs ++
            ensuresEvents (Program.unordered Γ).ctx p.ensures
            (p.inputs.map Prod.fst) (p.outputs.map Prod.fst) σ₀ sE) := by
  intro ann ts rv s' hs hse hts hlhs hargs hgr hga hty
  have hf : s.env.factory = f := hs.safe.1
  subst hf
  have hp : p ∈ Γ.procedures := List.mem_of_find?_eq_some hfp
  obtain ⟨p', hfp', hl⟩ := lowered_proc hrun hfp
  obtain ⟨b, hb⟩ : ∃ b, p.body = some b := by
    cases hpb : p.body with
    | none => simp [Procedure.isAbstract, hpb] at habs
    | some b => exact ⟨b, rfl⟩
  have hf' := hs.rel.factory
  obtain ⟨hcf', hss', hentry⟩ := entry_lowered hrun hs hfp hl hcf hss0 hlhs hargs hga hty
  obtain ⟨evs', r', hrb', htr, hres⟩ := ih p' _ hp hl hentry
  cases r' with
  | raised => exact hres.elim
  | returned sE' =>
  obtain ⟨b₂, hb₂, hsE, hgrow⟩ := hres
  cases hb.symm.trans hb₂
  obtain ⟨hfE, hsEsafe, hsEcl⟩ := hsE.safe
  have hout : NamesOff (p.outputs.map Prod.fst) := (run_paramsOff hrun hp).2.1
  obtain ⟨σG', hgb', hσG, hhG, hkG⟩ := globalsBack_lowered hrun hp hl hgb hs.rel.offHeap
    hsE.rel.offHeap hsE.rel.heap (LawfulHasVal.valueOfTy_isVal (P := Core.Expression) _ _ _
      hsE.heapTy) hs.rel.heap
  obtain ⟨σ'', hup', hσ'', hk''⟩ := updateStates_offHeap hup hlhs hσG
  have hag₀ := bindHeap_agree (h := s.heap) hentry.offHeap
    (hentry.noHeap heapIdent (heapIdent_eq ▸ pfx_heapVar))
      (by simp [CState.init, bind, heapIdent_eq])
  have hcall : CallProc (Program.unordered Γ').ctx s' lhs n args md
      ⟨{ s'.env with store := σ'' }, sE'.heap, s'.exn, s'.times⟩
      (requiresEvents (Program.unordered Γ').ctx p' md s'.env.factory
          (bindHeap (bind σ₀ (ident heapVar) s.heap) s'.heap) ++
        checkEvents (Program.unordered Γ').ctx (entryChecks (Program.unordered Γ').ctx p')
          s'.env.factory (heapStore (bind σ₀ (ident heapVar) s.heap) s'.heap) ++ evs' ++
        ensuresEvents (Program.unordered Γ').ctx p'.ensures (p'.inputs.map Prod.fst)
          (p'.outputs.map Prod.fst) (bind σ₀ (ident heapVar) s.heap) sE') := by
    refine .normal hfp' (hl.isAbstract.trans habs) hcf' hss'
      (hf' ▸ unwrapReq_lowered hrun hp hl hag₀.1 hag₀.2 hnu) (hf' ▸ hrb') hnd ?_ ?_ ?_ hup'
    · rw [hl.outputs, hf']; exact readValues_offHeap hrd hout hsE.rel.offHeap
    · rw [hf']; exact hgb'
    · rw [hf']; exact storedTys_offHeap hrel hlhs hσG
  refine ⟨_, _, hcall, ?_, ?_, fun _ h => nomatch h.symm.trans hse⟩
  · have hoff : OffHeap σ₀ (bind σ₀ (ident heapVar) s.heap) := hentry.offHeap
    refine HTrace.append (HTrace.append (HTrace.append ?_ ?_) htr)
      (ensuresEvents_htrace hrun hp hl hoff hsE.rel.factory hsE.rel.offHeap
        (hsE.noHeap heapIdent (heapIdent_eq ▸ pfx_heapVar)) (heapIdent_eq ▸ hsE.rel.heap))
    · have hbh : bind σ₀ (ident heapVar) s.heap heapIdent = some s.heap := by
        simp [bind, heapIdent_eq]
      have hag := bindHeap_agree hoff (hentry.noHeap heapIdent (heapIdent_eq ▸ pfx_heapVar)) hbh
      rw [hf', bindHeap_of_some hbh]
      exact requiresEvents_htrace hrun hp hl hag.1 hag.2 fun _ =>
        refRequires_hold hrun hm hp hb hs.heapTy (callFrame_inputs hcf) (hentry.refs b hb) hss0
    · have hbh : bind σ₀ (ident heapVar) s.heap (ident heapVar) = some s.heap := by simp [bind]
      rw [hf', entryChecks_ctx hrun hp hl hb, heapStore_bound (h := s'.heap) hbh]
      have hoff' := offHeap_heapStore (h := s.heap) (h' := s'.heap) hoff
      rw [heapStore_bound hbh] at hoff'
      refine checkEvents_htrace hrun (entryChecks_chk hrun hp) hoff' ?_
      simp only [bind, heapStore, ite_true, show σ₀ (ident heapVar) = none from
        hentry.noHeap _ pfx_heapVar, Option.none_or]; rfl
  · have hEtyped : ∀ g ∈ Γ.globals, g.1 ∈ callGlobals (Program.unordered Γ).ctx p → ∀ v m,
        sE.env.store g.1 = some v → (eraseTy Γ g.2).toMonoType? = some m →
        IsOfTy s.env.factory v m := fun g hg _ v m hv hm =>
      hsE.typed g.1 v m hv ((run_declAnn_params hrun hp hb g (List.mem_append_right _ hg)).trans
        hm)
    have hhh : σ'' (ident heapVar) = some sE.heap := (hk'' _ pfx_heapVar).trans hhG
    rw [hs.rel.exn]
    exact caller_afterRaised hrun hs hts hlhs hgr hga hgb hrel hup hσ'' hhh
      (fun y hy hyh => (hk'' y hy).trans (hkG y hy hyh)) hsEsafe hsEcl hsE.constrained hsE.heapTy
      hgrow (hsEsafe.readValues hrd) (hfE ▸ hsE.rel.outHeap) (hfE ▸ hsE.rel.outAlloc) hEtyped

/-- A call of the input that runs its callee's body to an exception is simulated by the same
call in the output, given the simulation of the body (`BodyGoal`). -/
theorem callRaised_sim {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {f : Fac}
    (hm : HeapApiModel (Program.unordered Γ).ctx f) {s : CState}
    {lhs : List Core.Expression.Ident} {n : ProcName} {args : List Expr} {md : MD}
    {p : Procedure} {σ₀ : Store} {evs : Trace Core.Expression} {sE : CState} {v : SemValue}
    {σG : Store}
    (hfp : (Program.unordered Γ).ctx.findProcedure? n = some p)
    (habs : p.isAbstract = false)
    (hcf : CallFrame (Program.unordered Γ).ctx s.env.factory s.env.store p args lhs σ₀)
    (hss0 : StoreSafe s.env.factory s.heap σ₀)
    (hnu : n = nullableValueName → ∀ pre ∈ p.requires, pre.free = false →
      Core.Expression.eval s.env.factory (bindHeap σ₀ s.heap)
        (eraseExpr (Program.unordered Γ).ctx pre.cond) ≠
        some (HasBool.ffVal (P := Core.Expression) s.env.factory)) (hnd : lhs.Nodup)
    (hgb : GlobalsBack (Program.unordered Γ).ctx s.env.factory p s.env.store sE.env.store σG)
    (ih : BodyGoal Γ Γ' f p (CState.init ⟨σ₀, s.env.factory⟩ s.heap) evs (.raised sE v)) :
    CallGoal Γ Γ' f s lhs n args md ⟨{ s.env with store := σG }, sE.heap, some v, s.times⟩
      (requiresEvents (Program.unordered Γ).ctx p md s.env.factory (bindHeap σ₀ s.heap) ++
        checkEvents (Program.unordered Γ).ctx (entryChecks (Program.unordered Γ).ctx p)
          s.env.factory (heapStore σ₀ s.heap) ++ evs) := by
  intro ann ts rv s' hs _ hts hlhs hargs hgr hga hty
  have hf : s.env.factory = f := hs.safe.1
  subst hf
  have hp : p ∈ Γ.procedures := List.mem_of_find?_eq_some hfp
  obtain ⟨p', hfp', hl⟩ := lowered_proc hrun hfp
  obtain ⟨b, hb⟩ : ∃ b, p.body = some b := by
    cases hpb : p.body with
    | none => simp [Procedure.isAbstract, hpb] at habs
    | some b => exact ⟨b, rfl⟩
  have hf' := hs.rel.factory
  obtain ⟨hcf', hss', hentry⟩ := entry_lowered hrun hs hfp hl hcf hss0 hlhs hargs hga hty
  obtain ⟨evs', r', hrb', htr, hres⟩ := ih p' _ hp hl hentry
  cases r' with
  | returned => exact hres.elim
  | raised sE' v' =>
  obtain ⟨hvv, b₂, hb₂, hsE, hvs, hgrow⟩ := hres
  subst v'
  cases hb.symm.trans hb₂
  obtain ⟨hfE, hsEsafe, hsEcl⟩ := hsE.safe
  obtain ⟨σG', hgb', hσG, hhG, hkG⟩ := globalsBack_lowered hrun hp hl hgb hs.rel.offHeap
    hsE.rel.offHeap hsE.rel.heap (LawfulHasVal.valueOfTy_isVal (P := Core.Expression) _ _ _
      hsE.heapTy) hs.rel.heap
  have hag₀ := bindHeap_agree (h := s.heap) hentry.offHeap
    (hentry.noHeap heapIdent (heapIdent_eq ▸ pfx_heapVar))
      (by simp [CState.init, bind, heapIdent_eq])
  have hcall : CallProc (Program.unordered Γ').ctx s' lhs n args md
      ⟨{ s'.env with store := σG' }, sE'.heap, some v, s'.times⟩
      (requiresEvents (Program.unordered Γ').ctx p' md s'.env.factory
          (bindHeap (bind σ₀ (ident heapVar) s.heap) s'.heap) ++
        checkEvents (Program.unordered Γ').ctx (entryChecks (Program.unordered Γ').ctx p')
          s'.env.factory (heapStore (bind σ₀ (ident heapVar) s.heap) s'.heap) ++ evs') := by
    refine .raised (σG := σG') hfp' (hl.isAbstract.trans habs) hcf' hss'
      (hf' ▸ unwrapReq_lowered hrun hp hl hag₀.1 hag₀.2 hnu) (hf' ▸ hrb') hnd ?_
    rw [hf']; exact hgb'
  refine ⟨_, _, hcall, ?_, ?_, fun w h => ?_⟩
  · have hoff : OffHeap σ₀ (bind σ₀ (ident heapVar) s.heap) := hentry.offHeap
    refine HTrace.append (HTrace.append ?_ ?_) htr
    · have hbh : bind σ₀ (ident heapVar) s.heap heapIdent = some s.heap := by
        simp [bind, heapIdent_eq]
      have hag := bindHeap_agree hoff (hentry.noHeap heapIdent (heapIdent_eq ▸ pfx_heapVar)) hbh
      rw [hf', bindHeap_of_some hbh]
      exact requiresEvents_htrace hrun hp hl hag.1 hag.2 fun _ =>
        refRequires_hold hrun hm hp hb hs.heapTy (callFrame_inputs hcf) (hentry.refs b hb) hss0
    · have hbh : bind σ₀ (ident heapVar) s.heap (ident heapVar) = some s.heap := by simp [bind]
      rw [hf', entryChecks_ctx hrun hp hl hb, heapStore_bound (h := s'.heap) hbh]
      have hoff' := offHeap_heapStore (h := s.heap) (h' := s'.heap) hoff
      rw [heapStore_bound hbh] at hoff'
      refine checkEvents_htrace hrun (entryChecks_chk hrun hp) hoff' ?_
      simp only [bind, heapStore, ite_true, show σ₀ (ident heapVar) = none from
        hentry.noHeap _ pfx_heapVar, Option.none_or]; rfl
  · have hEtyped : ∀ g ∈ Γ.globals, g.1 ∈ callGlobals (Program.unordered Γ).ctx p → ∀ v m,
        sE.env.store g.1 = some v → (eraseTy Γ g.2).toMonoType? = some m →
        IsOfTy s.env.factory v m := fun g hg _ v m hv hm =>
      hsE.typed g.1 v m hv ((run_declAnn_params hrun hp hb g (List.mem_append_right _ hg)).trans
        hm)
    exact caller_afterRaised hrun hs hts (xs := []) (fun _ h => nomatch h) hgr hga hgb .nil
      .update_none hσG hhG hkG hsEsafe hsEcl hsE.constrained hsE.heapTy hgrow
      (fun _ h => nomatch h) (hfE ▸ hsE.rel.outHeap) (hfE ▸ hsE.rel.outAlloc) hEtyped
  · cases h
    exact hvs

end -- public section

end Cortex.HeapExplicit
