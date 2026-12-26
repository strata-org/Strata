/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.TimeElabProps
public import Strata.Languages.Cortex.TypedRunProps
import all Strata.Languages.Cortex.SafeRefsProps
import all Strata.Languages.Cortex.Semantics
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicit
import Strata.DL.Lambda.Denote.LExprDenote
import Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsCall
import Strata.Languages.Cortex.CopyAssignedInputsProps
import Strata.Languages.Cortex.SemanticsProps
public import Strata.Languages.Cortex.ReservedNamesCorrect
import all Strata.Languages.Cortex.ReservedNamesCorrect
import all Strata.DL.Lambda.LExpr
import all Strata.Languages.Cortex.TimeElab
import all Strata.Languages.Cortex.TypeCheck
import all Strata.Languages.Cortex.Module
import all Strata.Languages.Cortex.Pipeline
import all Strata.Languages.Cortex.TypeCheckProps
import all Strata.Languages.Cortex.Location
import Strata.Util.ExceptProps

/-! # The sorts of the states that the time stamps read

The store of an annotation (`Stamps.bind`) reads a variable at the stamp `t` from the state that
`t` records. The denotation of the elaboration of a check reads it at the sort that the current
store gives it (`ceval_denote_elabAnnot_bind`, premise `Stamps.SortsAt`). This file proves that
every state a run reaches gives each name its recorded sort: no command unbinds a variable or
changes the sort of its value, and every heap is a value of the sort `Heap`. It also proves the
premise `hg` of `annotCheck_HasTypeA_elabAnnot` for the postconditions, the checks and
the loop invariants of a program the pipeline accepts.

Key definitions: `SortsKept` (each binding of a store is kept at its sort), `HeapSort` (a value
of the sort `Heap`), `CState.StampsSorted` (the states a state's time stamps read have the sorts
of its store), `CConfig.state` (the state of a configuration).

Key theorems:
- `run_sortsKept`: a command, a call and a body run keep the sort of each binding of the store
  they start from, and give a heap of the sort `Heap` from such a heap;
- `stampsSorted_step` and `trace_stampsSorted`: a step and a run of a body of a typed program
  keep `CState.StampsSorted`;
- `CState.StampsSorted.sortsAt`: a state whose stamps are sorted gives the names a check reads
  their sorts (`Stamps.SortsAt`) in the store in which its checks are evaluated;
- `cortex_reachable_stampsSorted`: every configuration that a run of a typed program reaches has
  a state whose stamps are sorted;
- `CState.StampsSorted.ann_heap`: in the store of a check of such a state the heap has the sort
  `Heap`;
- `run_ensures_annotsGround`, `run_check_annotsGround` and `run_invariant_annotsGround`: the
  elaboration of a postcondition, a check or a loop invariant of a program the source checker
  accepts, with ground annotations, is ground;
- `eraseMono_elab`: the checker's reading of a type in the form of the elaborations is `eraseMono`;
- `checkStore_ann_declared`: the premise `hvar` of `annotCheck_HasTypeA_elabAnnot` for a
  variable the body declares, in a store typed at the declared types (`TypedStore`).
-/

namespace Cortex.Sem

open Imperative Lambda Cortex.HeapExplicit

public section

/-- Every binding of the store `σ` is kept in `σ'` at its sort. -/
@[expose] def SortsKept (σ σ' : Store) : Prop :=
  ∀ x v, σ x = some v → ∃ w, σ' x = some w ∧ w.sort = v.sort

/-- The value `v` has the sort `Heap`. -/
@[expose] def HeapSort (v : SemValue) : Prop := v.sort.toMonoTy = heapTy

/-- Every store keeps its own sorts. -/
theorem SortsKept.refl (σ : Store) : SortsKept σ σ := fun _ v h => ⟨v, h, rfl⟩

/-- Keeping sorts is transitive. -/
theorem SortsKept.trans {σ σ' σ'' : Store} (h : SortsKept σ σ') (h' : SortsKept σ' σ'') :
    SortsKept σ σ'' := fun x v hx => by
  obtain ⟨w, hw, hs⟩ := h x v hx
  obtain ⟨u, hu, hs'⟩ := h' x w hw
  exact ⟨u, hu, hs'.trans hs⟩

/-- A value of the type `Heap` has the sort `Heap`. -/
theorem HeapSort.of_isOfTy {f : Fac} {v : SemValue} (h : IsOfTy f v heapTy) : HeapSort v := by
  have ht : heapTy = v.sort.toMonoTy := by simpa [IsOfTy, HasVal.valueOfTy, LTy.toMonoType?] using h.2
  exact ht.symm

/-- Two values of the sort `Heap` have the same sort. -/
theorem HeapSort.sort_eq {v w : SemValue} (hv : HeapSort v) (hw : HeapSort w) : v.sort = w.sort :=
  LSort.toMonoTy_injective (hv.trans hw.symm)

/-- A value of the type of the value bound to `x` has its sort. -/
theorem sort_eq_of_valueOfStoredTy {f : Fac} {σ : Store} {x : Core.Expression.Ident}
    {v w : SemValue} (h : HasVal.valueOfStoredTy (P := Core.Expression) f σ x v)
    (hw : σ x = some w) : v.sort = w.sort := by
  obtain ⟨w', ty, hw', ⟨-, h1⟩, -, h2⟩ := h
  cases hw.symm.trans hw'
  exact LSort.toMonoTy_injective (Option.some.inj (h2.symm.trans h1))

/-- An update with a value of the sort of the value it replaces keeps the sorts. -/
theorem updateState_sortsKept {σ σ' : Store} {x : Core.Expression.Ident} {v : SemValue}
    (h : UpdateState Core.Expression σ x v σ') (hv : ∀ w, σ x = some w → v.sort = w.sort) :
    SortsKept σ σ' := fun y u hy => by
  obtain ⟨hx, hx', ho⟩ := h
  by_cases hxy : x = y
  · subst hxy
    exact ⟨v, hx', hv u hy⟩
  · exact ⟨u, (ho y hxy).trans hy, rfl⟩

/-- An initialization keeps the sorts. -/
theorem initState_sortsKept {σ σ' : Store} {x : Core.Expression.Ident} {v : SemValue}
    (h : InitState Core.Expression σ x v σ') : SortsKept σ σ' := fun y u hy => by
  obtain ⟨hx, -, ho⟩ := h
  have hxy : x ≠ y := fun e => by rw [e, hy] at hx; cases hx
  exact ⟨u, (ho y hxy).trans hy, rfl⟩

/-- Updates of values of the sorts of the values they replace keep the sorts. -/
theorem updateStates_sortsKept {σ σ' : Store} {xs : List Core.Expression.Ident}
    {vs : List SemValue} (h : UpdateStates σ xs vs σ')
    (hv : ∀ p ∈ xs.zip vs, ∀ w, σ p.1 = some w → p.2.sort = w.sort) : SortsKept σ σ' := by
  induction h with
  | update_none => exact SortsKept.refl _
  | @update_some σ₀ x v σ₁ xs vs σ₂ h₁ _ ih =>
    have hk := updateState_sortsKept h₁ (hv (x, v) (.head _))
    refine hk.trans (ih fun p hp w hw => ?_)
    obtain ⟨hx, hx', ho⟩ := h₁
    by_cases hxp : x = p.1
    · rw [← hxp, hx'] at hw
      cases hw
      rw [hv p (.tail _ hp) _ (hxp ▸ hx), hv (x, v) (.head _) _ hx]
    · exact hv p (.tail _ hp) w ((ho p.1 hxp).symm.trans hw)

/-- Havocking variables at the types of the values they hold keeps the sorts. -/
theorem havocVars_sortsKept {f : Fac} {σ σ' : Store} {xs : List Core.Expression.Ident}
    (h : Calls.HavocVars (P := Core.Expression) f σ xs σ') : SortsKept σ σ' := by
  induction h with
  | update_none => exact SortsKept.refl _
  | update_some hu hv _ ih => exact (updateState_sortsKept hu fun _ hw => sort_eq_of_valueOfStoredTy hv hw).trans ih

/-- A base command keeps the sorts of its store. -/
theorem evalCmdE_sortsKept {f : Fac} {σ σ' : Store} {c : Cmd Core.Expression}
    {evs : Trace Core.Expression} (h : EvalCmdE Core.Expression f σ c σ' evs) :
    SortsKept σ σ' := by
  cases h with
  | eval_init _ hi _ _ | eval_init_unconstrained hi _ _ => exact initState_sortsKept hi
  | eval_set _ hu hv _ | eval_set_nondet hu hv _ =>
    exact updateState_sortsKept hu fun _ hw => sort_eq_of_valueOfStoredTy hv hw
  | eval_assert | eval_check | eval_assume | eval_cover => exact SortsKept.refl _

/-- Reading values from a store reads at each name the value it binds. -/
private theorem readValues_zip {f : Fac} {σ : Store} {xs : List Core.Expression.Ident}
    {vs : List SemValue} (h : ReadValues f σ xs vs) : ∀ q ∈ xs.zip vs, σ q.1 = some q.2 := by
  induction h with
  | read_none => nofun
  | read_some hx _ _ ih =>
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact hx
    · exact ih q hq

/-- Initializing names to the values a store gives them binds them to those values. -/
private theorem initStates_of_readValues {f : Fac} {σ : Store} {xs : List Core.Expression.Ident}
    {vs : List SemValue} (hr : ReadValues f σ xs vs) :
    ∀ {σ₀ σ'}, InitStates σ₀ xs vs σ' → ∀ x ∈ xs, ∀ w, σ x = some w → σ' x = some w := by
  induction hr with
  | read_none => exact fun _ => nofun
  | read_some hx _ _ ih =>
    intro σ₀ σ' hi y hy w hw
    cases hi with
    | init_some h₁ h₂ =>
    rcases List.mem_cons.1 hy with rfl | hy
    · obtain ⟨-, hs, -⟩ := h₁
      rw [initStates_keepBound h₂ (by rw [hs]; rfl), hs, ← hx, hw]
    · exact ih h₂ y hy w hw

/-- The callee's entry store of a call holds the caller's values of the globals the call
passes. -/
theorem callFrame_globals {Γ : UnorderedProgram} {f : Fac} {σ σ₀ : Store} {p : Procedure}
    {args : List Expr} {lhs : List Core.Expression.Ident}
    (h : CallFrame Γ f σ p args lhs σ₀) :
    ∀ x ∈ callGlobals Γ p, ∀ w, σ x = some w → σ₀ x = some w := by
  intro x hx w hw
  obtain ⟨_, _, _, _, _, hr, hg, -, hi, -, ho⟩ := h
  have hG := initStates_of_readValues hr hg x hx w hw
  have hI := (initStates_keepBound hi (by rw [hG]; rfl)).trans hG
  exact (initStates_keepBound ho (by rw [hI]; rfl)).trans hI

/-- Copying back the globals of a callee whose final store keeps the sorts of its entry store,
which holds the caller's values of those globals, keeps the sorts of the caller's store. -/
theorem globalsBack_sortsKept {Γ : UnorderedProgram} {f : Fac} {p : Procedure}
    {σ σE σ' : Store} (h : GlobalsBack Γ f p σ σE σ')
    (hE : ∀ x ∈ callGlobals Γ p, ∀ w, σ x = some w → ∃ u, σE x = some u ∧ u.sort = w.sort) :
    SortsKept σ σ' := by
  obtain ⟨gvals, hr, hu⟩ := h
  refine updateStates_sortsKept hu fun q hq w hw => ?_
  obtain ⟨u, hu', hs⟩ := hE q.1 (List.of_mem_zip hq).1 w hw
  rw [Option.some.inj ((readValues_zip hr q hq).symm.trans hu')]
  exact hs

/-- Related lists relate the pairs of their zip. -/
private theorem rel₂_zip {α β : Type _} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Rel₂ R xs ys) : ∀ q ∈ xs.zip ys, R q.1 q.2 := by
  induction h with
  | nil => nofun
  | cons hr _ ih =>
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact hr
    · exact ih q hq

/-- The state of a configuration. -/
@[expose] def CConfig.state : CConfig → CState
  | .atBlock _ _ s | .inBlock _ _ _ _ s | .returned s | .raised s _ => s

/-- The writes of a `new` give a heap of the sort `Heap`, from such a heap. -/
private theorem newWrites_heapSort {Γ : UnorderedProgram} {f : Fac} {σ : Store} {h o : SemValue}
    {inits : List (FieldRef × Expr)} :
    ∀ {fs : List (FieldRef × FieldDecl)} {h₁ h' : SemValue}, HeapSort h₁ →
      NewWrites Γ f σ h o inits fs h₁ h' → HeapSort h'
  | [], _, _, hh, hw => by cases hw; exact hh
  | (_, _) :: _, _, _, _, ⟨_, _, _, _, _, _, _, hw, hwr, hrest⟩ =>
    newWrites_heapSort (.of_isOfTy (write_typed (isGround_of_isOfTy hw) hwr).2.2) hrest

/-- The update of the binder of a handler with a value of the type of the value it holds keeps
the sorts. -/
private theorem update_sortsKept {f : Fac} {σ : Store} {x : Core.Expression.Ident} {v : SemValue}
    (h : HasVal.valueOfStoredTy (P := Core.Expression) f σ x v) :
    SortsKept σ (σ.update x v) := fun y u hy => by
  by_cases hxy : y = x
  · subst hxy
    exact ⟨v, by simp [SemanticStore.update], sort_eq_of_valueOfStoredTy h hy⟩
  · exact ⟨u, by simp [SemanticStore.update, hxy, hy], rfl⟩

/-- **Runs keep sorts.** A command, from a state whose heap has the sort `Heap`, ends in a
state whose heap has that sort and whose store keeps the sort of each binding of the store it
started from; so does every run of a body, between the states of its configurations. A call
gives the callee an entry store that holds the caller's globals, and copies them back from a
callee's final store that keeps their sorts. -/
theorem run_sortsKept (Γ : UnorderedProgram) :
    (∀ s c s' evs, EvalIRCmd Γ s c s' evs → HeapSort s.heap →
      HeapSort s'.heap ∧ SortsKept s.env.store s'.env.store) ∧
    ∀ c evs c', ReflTransTrace (StepCortex Γ (EvalIRCmd Γ)) c evs c' →
      HeapSort c.state.heap →
        HeapSort c'.state.heap ∧ SortsKept c.state.env.store c'.state.env.store := by
  refine ⟨@EvalIRCmd.rec _
    (motive_1 := fun s _ s' _ _ => HeapSort s.heap →
      HeapSort s'.heap ∧ SortsKept s.env.store s'.env.store)
    (motive_2 := fun s _ _ _ _ s' _ _ => HeapSort s.heap →
      HeapSort s'.heap ∧ SortsKept s.env.store s'.env.store)
    (motive_3 := fun _ s₀ _ r _ => HeapSort s₀.heap → match r with
      | .returned s | .raised s _ => HeapSort s.heap ∧ SortsKept s₀.env.store s.env.store)
    (motive_4 := fun c _ c' _ => HeapSort c.state.heap →
      HeapSort c'.state.heap ∧ SortsKept c.state.env.store c'.state.env.store)
    (motive_5 := fun c _ c' _ => HeapSort c.state.heap →
      HeapSort c'.state.heap ∧ SortsKept c.state.env.store c'.state.env.store)
    (motive_6 := fun c _ c' _ => HeapSort c.state.heap →
      HeapSort c'.state.heap ∧ SortsKept c.state.env.store c'.state.env.store)
    ?c1 ?c2 ?c3 ?c4 ?c5 ?c6 ?c7 ?c8 ?c9 ?c10 ?c11 ?c12 ?c13 ?c14 ?c15 ?c16 ?c17 ?c18 ?c19 ?c20
    ?c21 ?c22 ?c23 ?c24 ?c25 ?c26 ?c27 ?c28 ?c29 ?c30 ?c31 ?c32 ?c33 ?c34,
    @EvalIRCmd.rec_1 _
    (motive_1 := fun s _ s' _ _ => HeapSort s.heap →
      HeapSort s'.heap ∧ SortsKept s.env.store s'.env.store)
    (motive_2 := fun s _ _ _ _ s' _ _ => HeapSort s.heap →
      HeapSort s'.heap ∧ SortsKept s.env.store s'.env.store)
    (motive_3 := fun _ s₀ _ r _ => HeapSort s₀.heap → match r with
      | .returned s | .raised s _ => HeapSort s.heap ∧ SortsKept s₀.env.store s.env.store)
    (motive_4 := fun c _ c' _ => HeapSort c.state.heap →
      HeapSort c'.state.heap ∧ SortsKept c.state.env.store c'.state.env.store)
    (motive_5 := fun c _ c' _ => HeapSort c.state.heap →
      HeapSort c'.state.heap ∧ SortsKept c.state.env.store c'.state.env.store)
    (motive_6 := fun c _ c' _ => HeapSort c.state.heap →
      HeapSort c'.state.heap ∧ SortsKept c.state.env.store c'.state.env.store)
    ?c1 ?c2 ?c3 ?c4 ?c5 ?c6 ?c7 ?c8 ?c9 ?c10 ?c11 ?c12 ?c13 ?c14 ?c15 ?c16 ?c17 ?c18 ?c19 ?c20
    ?c21 ?c22 ?c23 ?c24 ?c25 ?c26 ?c27 ?c28 ?c29 ?c30 ?c31 ?c32 ?c33 ?c34⟩
  · rintro s c s' evs hev - - - - hh
    obtain ⟨σ', hb, rfl⟩ := evalCState_iff.1 hev
    exact ⟨hh, evalCmdE_sortsKept hb⟩
  · exact fun _ _ hh => ⟨hh, SortsKept.refl _⟩
  · rintro s c σ' evs - - hev - - - hh
    refine ⟨hh, fun x v hx => ?_⟩
    by_cases hxh : x = heapIdent
    · exact ⟨v, by simp only [CState.unview, hxh, ↓reduceIte]; rw [← hxh]; exact hx, rfl⟩
    · obtain ⟨w, hw, hs⟩ := evalCmdE_sortsKept hev x v (by simpa [CState.view, hxh] using hx)
      exact ⟨w, by simp only [CState.unview, hxh, ↓reduceIte]; exact hw, hs⟩
  · rintro s loc rhs md s' - h hh
    rcases h with hb | ⟨_, _, hw, _⟩ | ⟨_, hw, _⟩
    · obtain rfl := hb.noWrite_state
      exact ⟨hh, SortsKept.refl _⟩
    all_goals
      cases hw with
      | field _ _ _ _ hty hwr _ =>
        exact ⟨.of_isOfTy (write_typed (isGround_of_isOfTy hty) hwr).2.2, SortsKept.refl _⟩
  · rintro s x ty inits md cd v h₁ h' σ' - hn hws hst hu - -
    exact ⟨newWrites_heapSort (.of_isOfTy (allocated_typed hn.2.1).1) hws,
      updateState_sortsKept hu fun _ hw => sort_eq_of_valueOfStoredTy hst hw⟩
  · rintro s x obj ty md v mty b σ' - - - hst hu hh
    exact ⟨hh, updateState_sortsKept hu fun _ hw => sort_eq_of_valueOfStoredTy hst hw⟩
  · rintro s x ety len md t n v h' σ' - - - - - hn hst hu -
    exact ⟨.of_isOfTy (allocated_typed hn.2.1).1,
      updateState_sortsKept hu fun _ hw => sort_eq_of_valueOfStoredTy hst hw⟩
  · rintro s x arr idx ety md a i t w σ' - - - - - - - hst hu hh
    exact ⟨hh, updateState_sortsKept hu fun _ hw => sort_eq_of_valueOfStoredTy hst hw⟩
  · rintro s arr idx rhs ety md a i w t h' - - - - - - - - hw hwr -
    exact ⟨.of_isOfTy (writeElem_isHeap hw hwr), SortsKept.refl _⟩
  · rintro s x arr md a n σ' - - - hst hu hh
    exact ⟨hh, updateState_sortsKept hu fun _ hw => sort_eq_of_valueOfStoredTy hst hw⟩
  · rintro s x obj arr md v a b σ' - - - hst hu hh
    exact ⟨hh, updateState_sortsKept hu fun _ hw => sort_eq_of_valueOfStoredTy hst hw⟩
  · exact fun _ _ hh => ⟨hh, SortsKept.refl _⟩
  · exact fun hh => ⟨hh, SortsKept.refl _⟩
  · exact fun _ ih => ih
  · exact fun _ _ _ ih => ih
  · rintro s lhs n args md p σ₀ evs sE outs σG σ' - - hcf - - _ - - hgb hrel hup ih hh
    obtain ⟨hhE, hkE⟩ := ih hh
    refine ⟨hhE, (globalsBack_sortsKept hgb fun x hx w hw =>
      hkE x w (callFrame_globals hcf x hx w hw)).trans
        (updateStates_sortsKept hup fun q hq w hw => ?_)⟩
    have hq' := rel₂_zip hrel q hq
    exact sort_eq_of_valueOfStoredTy hq' hw
  · rintro s lhs n args md p σ₀ evs sE v σG - - hcf - - _ - hgb ih hh
    obtain ⟨hhE, hkE⟩ := ih hh
    exact ⟨hhE, globalsBack_sortsKept hgb fun x hx w hw =>
      hkE x w (callFrame_globals hcf x hx w hw)⟩
  · rintro s lhs n args md p σ₀ σ₁ outs σG σ' h' - - hcf - hhv hh' - - - - hgb hrel hup -
    refine ⟨.of_isOfTy hh', (globalsBack_sortsKept hgb fun x hx w hw =>
      havocVars_sortsKept hhv x w (callFrame_globals hcf x hx w hw)).trans
        (updateStates_sortsKept hup fun q hq w hw => ?_)⟩
    have hq' := rel₂_zip hrel q hq
    exact sort_eq_of_valueOfStoredTy hq' hw
  · exact fun _ _ ih hh => ih hh
  · exact fun _ _ ih hh => ih hh
  · exact fun _ hh => ⟨hh, SortsKept.refl _⟩
  · intro _ _ _ _ _ _ _ ih ih' hh
    obtain ⟨h₁, k₁⟩ := ih hh
    obtain ⟨h₂, k₂⟩ := ih' h₁
    exact ⟨h₂, k₁.trans k₂⟩
  · exact fun _ ih => ih
  · intros
    rename_i hvs ih hh
    obtain ⟨h₁, k₁⟩ := ih hh
    exact ⟨h₁, k₁.trans (update_sortsKept hvs)⟩
  · intros
    rename_i ih hh
    exact ih hh
  · intros
    rename_i ih hh
    exact ih hh
  · intros
    rename_i hvs _ hu hh
    exact ⟨hh, updateState_sortsKept hu fun _ hw => sort_eq_of_valueOfStoredTy hvs hw⟩
  · exact fun _ hh => ⟨hh, SortsKept.refl _⟩
  · intro _ _ _ _ _ _ _ _ _ _ ih hh
    exact ih hh
  · exact fun _ hh => ⟨hh, SortsKept.refl _⟩
  · exact fun _ hh => ⟨hh, SortsKept.refl _⟩
  · exact fun hh => ⟨hh, SortsKept.refl _⟩
  · exact fun hh => ⟨hh, SortsKept.refl _⟩
  · exact fun hh => ⟨hh, SortsKept.refl _⟩

/-- A command keeps the states that the time stamps read, or is a snapshot that records the
store and the heap of the state it starts from. -/
theorem evalIRCmd_times {Γ : UnorderedProgram} {s s' : CState} {c : IRCmd}
    {evs : Trace Core.Expression} (h : EvalIRCmd Γ s c s' evs) :
    s'.times = s.times ∨
      ∃ l md, c = .snapshot l md ∧ s'.times = s.times.record l s.env.store s.heap := by
  cases h with
  | baseState hev =>
    obtain ⟨σ', -, rfl⟩ := evalCState_iff.1 hev
    exact .inl rfl
  | setLoc _ hl =>
    rcases EvalCLoc.state_eq hl with rfl | ⟨_, rfl⟩ <;> exact .inl rfl
  | snapshot => exact .inr ⟨_, _, rfl, rfl⟩
  | call hc | virtualCall _ _ hc => cases hc <;> exact .inl rfl
  | _ => exact .inl rfl

/-- An update keeps a name unbound. -/
private theorem updateState_unbound {σ σ' : Store} {x y : Core.Expression.Ident} {v : SemValue}
    (h : UpdateState Core.Expression σ x v σ') (hy : σ y = none) : σ' y = none := by
  obtain ⟨hx, -, ho⟩ := h
  have hxy : x ≠ y := fun e => by rw [e, hy] at hx; cases hx
  exact (ho y hxy).trans hy

/-- Updates keep a name unbound. -/
private theorem updateStates_unbound {σ σ' : Store} {xs : List Core.Expression.Ident}
    {vs : List SemValue} {y : Core.Expression.Ident} (h : UpdateStates σ xs vs σ')
    (hy : σ y = none) : σ' y = none := by
  induction h with
  | update_none => exact hy
  | update_some h₁ _ ih => exact ih (updateState_unbound h₁ hy)

/-- An initialization at a type of a value keeps a name unbound unless it initializes that name at
a type that is no monotype. -/
private theorem initState_unbound {f : Fac} {σ σ' : Store} {x y : Core.Expression.Ident}
    {v : SemValue} {ty : Core.Expression.Ty} (hi : InitState Core.Expression σ x v σ')
    (hv : HasVal.valueOfTy (P := Core.Expression) f v ty) (hy : σ y = none)
    (hc : x = y → ty.toMonoType? = none) : σ' y = none := by
  obtain ⟨-, -, ho⟩ := hi
  by_cases hxy : x = y
  · have hn := hc hxy
    rw [hv.2] at hn
    cases hn
  · exact (ho y hxy).trans hy

/-- A base command keeps a name unbound unless it initializes it at a monotype. -/
private theorem evalCmdE_unbound {f : Fac} {σ σ' : Store} {c : Cmd Core.Expression}
    {evs : Trace Core.Expression} {y : Core.Expression.Ident}
    (h : EvalCmdE Core.Expression f σ c σ' evs) (hy : σ y = none)
    (hc : ∀ ty e md, c = .init y ty e md → ty.toMonoType? = none) : σ' y = none := by
  cases h with
  | eval_init _ hi hv _ | eval_init_unconstrained hi hv _ =>
    exact initState_unbound hi hv hy fun hxy => hc _ _ _ (by rw [hxy])
  | eval_set _ hu _ _ | eval_set_nondet hu _ _ => exact updateState_unbound hu hy
  | eval_assert | eval_check | eval_assume | eval_cover => exact hy

/-- A command keeps `$heap` unbound unless it initializes it at a type whose erasure is a
monotype. -/
theorem evalIRCmd_heapUnbound {Γ : UnorderedProgram} {s s' : CState} {c : IRCmd}
    {evs : Trace Core.Expression} (h : EvalIRCmd Γ s c s' evs)
    (hc : ∀ t e md, c = .cmd (.init heapIdent t e md) → (eraseTy Γ t).toMonoType? = none)
    (hn : s.env.store heapIdent = none) : s'.env.store heapIdent = none := by
  cases h with
  | @baseState _ c₀ _ _ hev =>
    obtain ⟨σ', hb, rfl⟩ := evalCState_iff.1 hev
    refine evalCmdE_unbound hb hn fun ty e md he => ?_
    cases c₀ with
    | init x t e' md' =>
      simp only [eraseCmd, Cmd.init.injEq] at he
      obtain ⟨rfl, rfl, -, -⟩ := he
      exact hc t e' md' rfl
    | set l _ _ => cases l <;> simp [eraseCmd] at he
    | _ => simp [eraseCmd] at he
  | baseHeap => simpa [CState.unview] using hn
  | setLoc _ hl =>
    rcases EvalCLoc.state_eq hl with rfl | ⟨_, rfl⟩ <;> exact hn
  | new _ _ _ _ hu _ | instanceOf _ _ _ _ hu | newArray _ _ _ _ _ _ _ hu
  | readElem _ _ _ _ _ _ _ _ hu | arrayLength _ _ _ _ hu | instanceOfComponent _ _ _ _ hu =>
    exact updateState_unbound hu hn
  | call hc' | virtualCall _ _ hc' =>
    cases hc' with
    | normal _ _ _ _ _ _ _ _ hgb _ hup =>
      obtain ⟨_, -, hG⟩ := hgb
      exact updateStates_unbound hup (updateStates_unbound hG hn)
    | raised _ _ _ _ _ _ _ hgb =>
      obtain ⟨_, -, hG⟩ := hgb
      exact updateStates_unbound hG hn
    | abstract _ _ _ _ _ _ _ _ _ _ hgb _ hup =>
      obtain ⟨_, -, hG⟩ := hgb
      exact updateStates_unbound hup (updateStates_unbound hG hn)
  | _ => exact hn

/-- A step of a body run keeps the states that the time stamps read, or records the store and
the heap of the state it starts from under a label; and it keeps `$heap` unbound unless it
initializes it at a type whose erasure is a monotype. -/
theorem stepCortex_stamps {Γ : UnorderedProgram} {c c' : CConfig} {evs : Trace Core.Expression}
    (h : StepCortex Γ (EvalIRCmd Γ) c evs c')
    (hc : ∀ cfg t c₀ cs tr s, c = .inBlock cfg t (c₀ :: cs) tr s → ∀ ty e md,
      c₀ = .cmd (.init heapIdent ty e md) → (eraseTy Γ ty).toMonoType? = none) :
    (c'.state.times = c.state.times ∨
      ∃ l, c'.state.times = c.state.times.record l c.state.env.store c.state.heap) ∧
    (c.state.env.store heapIdent = none → c'.state.env.store heapIdent = none) := by
  have ht : ∀ {s s' c₀ evs}, EvalIRCmd Γ s c₀ s' evs → (s'.times = s.times ∨
      ∃ l, s'.times = s.times.record l s.env.store s.heap) := fun he =>
    (evalIRCmd_times he).imp_right fun ⟨l, _, _, h⟩ => ⟨l, h⟩
  cases h with
  | base hb =>
    cases hb with
    | step_cmd he => exact ⟨ht he, evalIRCmd_heapUnbound he (hc _ _ _ _ _ _ rfl)⟩
    | _ => exact ⟨.inl rfl, id⟩
  | cmd_caught he _ _ _ _ hvs =>
    have h1 := ht he
    refine ⟨h1, fun hn => ?_⟩
    have hn' := evalIRCmd_heapUnbound he (hc _ _ _ _ _ _ rfl) hn
    obtain ⟨_, _, hb, -⟩ := hvs
    show SemanticStore.update (P := Core.Expression) _ _ _ heapIdent = none
    simp only [SemanticStore.update]
    split
    · rename_i heq
      rw [← heq, hn'] at hb
      cases hb
    · exact hn'
  | cmd_uncaught_throws he | cmd_uncaught_nothrows he =>
    have h1 := ht he
    have h2 := evalIRCmd_heapUnbound he (hc _ _ _ _ _ _ rfl)
    exact ⟨h1, h2⟩
  | unwrapNull _ _ _ _ _ _ _ _ _ hu => exact ⟨.inl rfl, updateState_unbound hu⟩

/-- The states of `s` give the time stamps their sorts: the heap of `s`, the value of `$heap`
if the store binds it, and the heaps that the time stamps read have the sort `Heap`, and the
current store keeps the sort of each binding of the store of the entry state and of each
recorded state. -/
@[expose] def CState.StampsSorted (s : CState) : Prop :=
  HeapSort s.heap ∧ (∀ v, s.env.store heapIdent = some v → HeapSort v) ∧
    SortsKept s.times.entry.store s.env.store ∧ HeapSort s.times.entry.heap ∧
    ∀ l E, s.times.snapshots l = some E → SortsKept E.store s.env.store ∧ HeapSort E.heap

/-- A step of a body run keeps `CState.StampsSorted` when it initializes `$heap` at no type
whose erasure is a monotype. -/
theorem stampsSorted_step {Γ : UnorderedProgram} {c c' : CConfig} {evs : Trace Core.Expression}
    (h : StepCortex Γ (EvalIRCmd Γ) c evs c')
    (hc : ∀ cfg t c₀ cs tr s, c = .inBlock cfg t (c₀ :: cs) tr s → ∀ ty e md,
      c₀ = .cmd (.init heapIdent ty e md) → (eraseTy Γ ty).toMonoType? = none)
    (hs : c.state.StampsSorted) : c'.state.StampsSorted := by
  obtain ⟨hh, hhv, hent, hentH, hsnap⟩ := hs
  obtain ⟨hh', hk⟩ := (run_sortsKept Γ).2 _ _ _ (.step _ _ _ _ _ h (.refl _)) hh
  obtain ⟨ht, hu⟩ := stepCortex_stamps h hc
  have hhv' : ∀ v, c'.state.env.store heapIdent = some v → HeapSort v := fun v hv => by
    cases hb : c.state.env.store heapIdent with
    | none => rw [hu hb] at hv; cases hv
    | some w =>
      obtain ⟨w', hw', hs'⟩ := hk _ _ hb
      rw [hw'] at hv
      cases hv
      exact (congrArg LSort.toMonoTy hs').trans (hhv w hb)
  rcases ht with ht | ⟨l, ht⟩
  · rw [CState.StampsSorted, ht]
    exact ⟨hh', hhv', hent.trans hk, hentH, fun l E hE =>
      ⟨(hsnap l E hE).1.trans hk, (hsnap l E hE).2⟩⟩
  · rw [CState.StampsSorted, ht]
    refine ⟨hh', hhv', hent.trans hk, hentH, fun l' E hE => ?_⟩
    simp only [Stamps.record] at hE
    split at hE
    · cases hE
      exact ⟨hk, hh⟩
    · exact ⟨(hsnap l' E hE).1.trans hk, (hsnap l' E hE).2⟩

/-- A configuration typed by `ann`, which gives `$heap` no type, initializes `$heap` at no type
whose erasure is a monotype. -/
private theorem typed_noHeapInit {Γ : UnorderedProgram} {f : Fac}
    {ann : Core.Expression.Ident → Option LMonoTy} {c : CConfig} (hc : c.Typed Γ f ann)
    (hnh : ann heapIdent = none) :
    ∀ cfg t c₀ cs tr s, c = .inBlock cfg t (c₀ :: cs) tr s → ∀ ty e md,
      c₀ = .cmd (.init heapIdent ty e md) → (eraseTy Γ ty).toMonoType? = none := by
  rintro cfg t c₀ cs tr s rfl ty e md rfl
  exact ((hc.2.1 _ (.head _)).1 _ _ _ _ rfl).symm.trans hnh

/-- Every configuration that a body run of a typed program reaches, from a configuration typed
by `ann` that records no exception and whose state gives the time stamps their sorts
(`CState.StampsSorted`), gives them their sorts, when `ann` gives `$heap` no type. -/
theorem trace_stampsSorted {prog : Program} (hty : ProgTyped prog.ctx = true) {f : Fac}
    {ann : Core.Expression.Ident → Option LMonoTy} (hnh : ann heapIdent = none) {c c' : CConfig}
    {evs : Trace Core.Expression}
    (h : ReflTransTrace (StepCortex prog.ctx (EvalIRCmd prog.ctx)) c evs c') :
    c.NoExn → c.Typed prog.ctx f ann → c.state.StampsSorted → c'.state.StampsSorted := by
  induction h with
  | refl => exact fun _ _ hs => hs
  | step _ _ _ _ _ hst _ ih =>
    intro hn hc hs
    exact ih hst.noExn (trace_typed hty (.step _ _ _ _ _ hst (.refl _)) hn hc)
      (stampsSorted_step hst (typed_noHeapInit hc hnh) hs)

/-- The value of a name in a recorded state `E` has, in the store of a check `heapStore σ h`,
the sort of its value there, when `σ` keeps the sorts of `E`'s store and every heap involved
has the sort `Heap`. -/
theorem EntryVals.read_sort {E : EntryVals} {σ : Store} {h : SemValue} (hk : SortsKept E.store σ)
    (hE : HeapSort E.heap) (hh : HeapSort h) (hhv : ∀ v, σ heapIdent = some v → HeapSort v)
    (x : Core.CoreIdent) :
    (E.read (heapStore σ h) x).map (·.sort) = (heapStore σ h x).map (·.sort) := by
  by_cases hx : x = heapIdent
  · subst hx
    simp only [EntryVals.read, ↓reduceIte, heapStore, heapIdent, readHeapVar]
    cases hEx : E.store ⟨"$heap", ()⟩ with
    | some v =>
      obtain ⟨w, hw, hs⟩ := hk _ v hEx
      simp [hw, hs]
    | none =>
      cases hσ : σ ⟨"$heap", ()⟩ with
      | some w => simp [HeapSort.sort_eq hE (hhv w hσ)]
      | none => simp [HeapSort.sort_eq hE hh]
  · simp only [EntryVals.read, hx, ↓reduceIte]
    cases hEx : E.store x with
    | some v =>
      obtain ⟨w, hw, hs⟩ := hk x v hEx
      simp [heapStore, hw, hs]
    | none => rfl

/-- **The stamps of a state have their sorts.** In a state whose stamps are sorted
(`CState.StampsSorted`), the stamps give each name `x` that a check may read at `t` its sort
(`Stamps.SortsAt`) in the store in which the checks of the state are evaluated: `x` is no `old`
name, a snapshot label has no `$`, and at `entry` the `old` name of `x` is no name at a snapshot
label. -/
theorem CState.StampsSorted.sortsAt {s : CState} (hs : s.StampsSorted) {t : StateLabel}
    {x : Core.CoreIdent} (hx : ∀ z, x ≠ oldIdent z) (hl : ∀ l, t = .custom l → '$' ∉ l.toList)
    (he : t = .entry → ¬ ∃ l w, oldIdent x = labelIdent l w) :
    s.times.SortsAt (heapStore s.env.store s.heap) t x := by
  obtain ⟨hh, hhv, hent, hentH, hsnap⟩ := hs
  cases t with
  | entry => exact ⟨hx, he rfl, EntryVals.read_sort hent hentH hh hhv x⟩
  | current => trivial
  | custom l =>
    exact ⟨hx, hl l rfl, fun E hE => EntryVals.read_sort (hsnap l E hE).1 (hsnap l E hE).2 hh hhv x⟩

/-- **Every reachable state gives the time stamps their sorts.** Every body configuration that a
run of a typed program reaches, from an initial environment satisfying `CortexInitEnvWF` whose
store does not bind `$heap` and an entry whose frame's body is the body of the procedure `p` the
frame names, has a state whose stamps are sorted (`CState.StampsSorted`), when no declared type
of that body is the type of `$heap` (`declAnn`). The pipeline discharges that premise:
`reservedNamesPass` refuses every name with the prefix `$heap`. -/
theorem cortex_reachable_stampsSorted {prog : Program} (hty : ProgTyped prog.ctx = true)
    {params : Core.Logic.InitEnvWFParams} {st : Entry} {ρ : Imperative.Env Core.Expression}
    (hwf : CortexInitEnvWF prog.ctx params st.frame ρ) {p : Procedure}
    (hp : prog.ctx.findProcedure? st.frame.proc = some p) (hb : p.body = some st.frame.body)
    (hnh : declAnn prog.ctx p st.frame.body heapIdent = none) (hρ : ρ.store heapIdent = none)
    {τ : Trace Core.Expression} {ens : List Postcondition} {ins outs : List Core.Expression.Ident}
    {σ₀ : Store} {c : CConfig}
    (h : (EventLang.cortex prog).traceStar ((EventLang.cortex prog).stmtCfg st ρ) τ
      (.running ens ins outs σ₀ c)) :
    c.state.StampsSorted := by
  have h₀ := cortex_reachable_typed hty hwf hp hb (.refl ((EventLang.cortex prog).stmtCfg st ρ))
  have hs₀ : (st.frame.entryCfg prog.ctx ρ).state.StampsSorted := by
    obtain ⟨he, hhe, hht, -⟩ := hwf.entryHeap
    have hH : HeapSort (entryHeap ρ.factory ρ.store) := by
      simp only [entryHeap, hhe, Option.getD_some]
      exact .of_isOfTy hht
    exact ⟨hH, fun v hv => by simp [Frame.entryCfg, CConfig.state, CState.init, hρ] at hv,
      SortsKept.refl _, hH, fun _ _ hE => by simp [Frame.entryCfg, CConfig.state, CState.init,
        Stamps.init] at hE⟩
  rcases StepProc.run_cases h with ⟨c', he, htr⟩ | ⟨s, evs₁, he, -, -⟩
  · cases he
    exact trace_stampsSorted hty hnh htr rfl h₀ hs₀
  · cases he

/-- **The heap is typed in the store of a check.** In the store in which a check of a state with
`CState.StampsSorted` is evaluated, `s.checkStore (heapStore s.env.store s.heap)`, the heap
`$heap` has the sort `Heap`: this is the premise `hheap` of `annotCheck_HasTypeA_elabAnnot`. -/
theorem CState.StampsSorted.ann_heap {s : CState} (hs : s.StampsSorted) :
    ValStore.ann (T := Core.CoreLParams) (s.checkStore (heapStore s.env.store s.heap)) heapIdent =
      some heapTy := by
  rw [ValStore.ann, CState.checkStore, Stamps.bind_of_ne CopyAssignedInputs.heapIdent_ne_oldIdent, heapStore]
  cases h : s.env.store heapIdent with
  | none => simp only [Option.none_or, heapIdent, readHeapVar, ite_true, Option.map_some]; exact congrArg some hs.1
  | some v => simp only [Option.some_or, Option.map_some]; exact congrArg some (hs.2.1 v h)

/-! ## The elaboration of a check is ground

The premise `hg` of `annotCheck_HasTypeA_elabAnnot`: the source checker (`TypeCheck.run .source`)
annotates every postcondition and check (`annotateIn`), which refuses an undeclared field and an
element read without an element type, and `programAnnotsGround` gives the source annotations
closed; the relation reads a type with the type variables of the checker's reading. -/

mutual
/-- Every type is free of the aliases of an empty list. -/
private theorem aliasFree_nil' : (t : LMonoTy) → LMonoTy.aliasFree [] t
  | .ftvar _ | .bitvec _ => trivial
  | .tcons _ args => ⟨rfl, aliasFrees_nil' args⟩
/-- `aliasFree_nil'` on a list of types. -/
private theorem aliasFrees_nil' : (ts : List LMonoTy) → LMonoTys.aliasFree [] ts
  | [] => trivial
  | t :: ts => ⟨aliasFree_nil' t, aliasFrees_nil' ts⟩
end

/-- A closed type is a ground annotation. -/
private theorem ground_of {τ : LMonoTy} (h : τ.freeVars = []) : LExpr.GroundAnnot [] (some τ) :=
  ⟨τ, rfl, h, aliasFree_nil' τ⟩

mutual
/-- `refsTo` keeps the type variables of a type when its reference type is closed. -/
private theorem refsTo_freeVars {F : TypeCheck.Form} {Γ : UnorderedProgram}
    (hF : F.ref.freeVars = []) : (t : LMonoTy) → (TypeCheck.refsTo F Γ t).freeVars = t.freeVars
  | .ftvar _ | .bitvec _ => by simp [TypeCheck.refsTo]
  | .tcons n args => by
    simp only [TypeCheck.refsTo]
    split
    · rename_i h
      simp only [Bool.and_eq_true, List.isEmpty_iff] at h
      rw [hF, h.1]; rfl
    · simp only [LMonoTy.freeVars]; exact refsToList_freeVars hF args
/-- `refsToList_freeVars` on a list of types. -/
private theorem refsToList_freeVars {F : TypeCheck.Form} {Γ : UnorderedProgram}
    (hF : F.ref.freeVars = []) : (ts : List LMonoTy) →
      LMonoTys.freeVars (TypeCheck.refsToList F Γ ts) = LMonoTys.freeVars ts
  | [] => rfl
  | t :: ts => by
    simp only [TypeCheck.refsToList, LMonoTys.freeVars, refsTo_freeVars hF t,
      refsToList_freeVars hF ts]
end

mutual
/-- `eraseRefs` keeps the type variables of a type. -/
private theorem eraseRefs_freeVars {Γ : UnorderedProgram} :
    (t : LMonoTy) → (eraseRefs Γ t).freeVars = t.freeVars
  | .ftvar _ | .bitvec _ => by simp [eraseRefs]
  | .tcons n args => by
    simp only [eraseRefs]
    split
    · rename_i h
      simp only [Bool.and_eq_true, List.isEmpty_iff] at h
      rw [h.1]; rfl
    · simp only [LMonoTy.freeVars]; exact eraseRefsList_freeVars args
/-- `eraseRefs_freeVars` on a list of types. -/
private theorem eraseRefsList_freeVars {Γ : UnorderedProgram} : (ts : List LMonoTy) →
    LMonoTys.freeVars (eraseRefsList Γ ts) = LMonoTys.freeVars ts
  | [] => rfl
  | t :: ts => by
    simp only [eraseRefsList, LMonoTys.freeVars, eraseRefs_freeVars t, eraseRefsList_freeVars ts]
end

/-- **The relation's reading of a type has the type variables of the checker's**, for a form
whose reference type is closed: both read the constrained types alike and differ only in the
type they read references as. -/
theorem eraseMono_freeVars_form {F : TypeCheck.Form} {Γ : UnorderedProgram}
    (hF : F.ref.freeVars = []) (t : LMonoTy) :
    (eraseMono Γ t).freeVars = (TypeCheck.eraseMono F Γ t).freeVars := by
  rw [eraseMono, TypeCheck.eraseMono, eraseRefs_freeVars, refsTo_freeVars hF]

/-- An application `mkApp f es` of ground terms is ground. -/
private theorem annotsGround_mkApp (m : Core.ExpressionMetadata) :
    ∀ (es : List CExpr) {f : CExpr}, f.AnnotsGround [] → (∀ a ∈ es, a.AnnotsGround []) →
      (LExpr.mkApp m f es).AnnotsGround []
  | [], _, hf, _ => hf
  | a :: es, _, hf, hes =>
    annotsGround_mkApp m es ⟨hf, hes a (.head _)⟩ fun b hb => hes b (.tail _ hb)

/-- An `apiCall` at closed types of ground arguments is ground. -/
private theorem annotsGround_apiCall {n : String} {args : List LMonoTy} {res : LMonoTy}
    {es : List CExpr} (hty : (args.foldr LMonoTy.arrow res).freeVars = [])
    (hes : ∀ a ∈ es, a.AnnotsGround []) : (apiCall n args res es).AnnotsGround [] :=
  annotsGround_mkApp _ es (ground_of hty) hes

/-- A stamp literal is ground. -/
private theorem stampLit_ground (t : StateLabel) : (stampLit t).AnnotsGround [] := by
  cases t
  · exact ground_of rfl
  · exact ground_of rfl
  · exact ⟨ground_of rfl, trivial⟩

/-- The stamp `stampAt` is ground. -/
private theorem stampAt_ground (c : List Bool) (st : Option StateLabel) :
    (stampAt c st).AnnotsGround [] := by
  unfold stampAt; split
  · exact stampLit_ground _
  · split
    · trivial
    · exact stampLit_ground _

/-- The heap `heapAt` is ground. -/
private theorem heapAt_ground (c : List Bool) : (heapAt c).AnnotsGround [] := by
  unfold heapAt; split <;> trivial

/-- `atStamp` of a ground term is ground. -/
private theorem atStamp_ground {c st} {x : CExpr} (h : x.AnnotsGround []) :
    (atStamp c st x).AnnotsGround [] := ⟨h, stampAt_ground c st⟩

/-- A Boolean connective of ground terms is ground. -/
private theorem boolOpT_ground {n : String} {a b : CExpr} (ha : a.AnnotsGround [])
    (hb : b.AnnotsGround []) : (boolOpT n a b).AnnotsGround [] := ⟨⟨ground_of rfl, ha⟩, hb⟩

/-- A fold of a Boolean connective over ground terms is ground. -/
private theorem foldl_boolOpT_ground {n : String} :
    ∀ (es : List CExpr) {a : CExpr}, a.AnnotsGround [] → (∀ e ∈ es, e.AnnotsGround []) →
      (es.foldl (boolOpT n) a).AnnotsGround []
  | [], _, ha, _ => ha
  | e :: es, _, ha, hes =>
    foldl_boolOpT_ground es (boolOpT_ground ha (hes e (.head _))) fun x hx => hes x (.tail _ hx)

/-- The tag test `tagInT` of a ground term is ground. -/
private theorem tagInT_ground {x : CExpr} (hx : x.AnnotsGround []) (ns : List String) :
    (tagInT x ns).AnnotsGround [] := by
  have hall : ∀ y ∈ ns.map fun n => (.eq Core.coreLoc (tagOfT x) (tagNameT n) : CExpr),
      y.AnnotsGround [] := by
    intro y hy
    obtain ⟨n, -, rfl⟩ := List.mem_map.1 hy
    exact ⟨annotsGround_apiCall rfl fun a ha => by
      simp only [List.mem_singleton] at ha; exact ha ▸ hx, ground_of rfl⟩
  unfold tagInT
  split
  · trivial
  · rename_i e es heq
    rw [heq] at hall
    exact foldl_boolOpT_ground es (hall e (.head _)) fun y hy => hall y (.tail _ hy)

/-- **The guard of a quantifier over objects is ground** (`guardObj`): its connectives, the
allocation test and the tag test, over a ground heap, binder and body. -/
private theorem guardObj_ground {Γ : UnorderedProgram} {ty : Option LMonoTy}
    {k : Lambda.QuantifierKind} {h o body : CExpr} (hh : h.AnnotsGround [])
    (ho : o.AnnotsGround []) (hb : body.AnnotsGround []) :
    (guardObj Γ ty k h o body).AnnotsGround [] := by
  unfold guardObj
  split
  · rename_i _ ns _
    have hg := boolOpT_ground (n := "Bool.And")
      (annotsGround_apiCall (n := "Heap.allocated") (args := [heapTy, compositeTy]) (res := .bool)
        (es := [h, o]) rfl fun a ha => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
        rcases ha with rfl | rfl
        · exact hh
        · exact ho) (tagInT_ground ho ns)
    cases k
    · exact boolOpT_ground hg hb
    · exact boolOpT_ground hg hb
  · exact hb

/-- Closing a variable keeps a term ground: it turns reads into bound variables. -/
private theorem annotsGround_varClose (x : Core.CoreIdent × Option LMonoTy) :
    ∀ (g : CExpr) (k : Nat), g.AnnotsGround [] → (LExpr.varClose k x g).AnnotsGround []
  | .const .., _, h | .op .., _, h | .bvar .., _, h => by simpa only [LExpr.varClose] using h
  | .read .., _, _ => by
    simp only [LExpr.varClose]; split <;> (try split) <;> trivial
  | .abs _ _ _ b, k, h => by
    simp only [LExpr.varClose]; exact ⟨h.1, annotsGround_varClose x b (k + 1) h.2⟩
  | .quant _ _ _ _ tr b, k, h => by
    simp only [LExpr.varClose]
    exact ⟨h.1, annotsGround_varClose x tr (k + 1) h.2.1, annotsGround_varClose x b (k + 1) h.2.2⟩
  | .app _ f a, k, h => by
    simp only [LExpr.varClose]
    exact ⟨annotsGround_varClose x f k h.1, annotsGround_varClose x a k h.2⟩
  | .ite _ c t e, k, h => by
    simp only [LExpr.varClose]
    exact ⟨annotsGround_varClose x c k h.1, annotsGround_varClose x t k h.2.1,
      annotsGround_varClose x e k h.2.2⟩
  | .eq _ a b, k, h => by
    simp only [LExpr.varClose]
    exact ⟨annotsGround_varClose x a k h.1, annotsGround_varClose x b k h.2⟩

/-- **The guard of the body of a quantifier inside a constraint is ground** (`innerGuard`), when
the body and the ranges `R` are. -/
private theorem innerGuard_ground {Γ : UnorderedProgram} {R : Option LMonoTy → Option CExpr}
    (hR : ∀ ty g, R ty = some g → g.AnnotsGround []) {ty : Option LMonoTy}
    {k : Lambda.QuantifierKind} {body z : CExpr} (hb : body.AnnotsGround [])
    (h : innerGuard Γ R ty k body = some z) : z.AnnotsGround [] := by
  unfold innerGuard at h
  split at h
  · cases h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    exact guardObj_ground trivial trivial hb
  split at h
  · split at h
    · rename_i g hg
      simp only [Option.some.injEq] at h
      subst h
      cases k <;> exact boolOpT_ground (hR _ _ hg) hb
    · cases h
  · simp only [Option.some.injEq] at h
    subst h
    exact hb

mutual
/-- **The Core term of a constraint with given ranges is ground** (`LocExpr.lowerRangeWith`),
with the variables of `σ` replaced by expressions whose Core terms are ground, when its operators
and binders are annotated (`annotsPresent`) at types the relation reads as closed, in a program
whose fields (`hfld`) and state-reading functions (`hsf`) have closed types, when the ranges `R`
are ground. -/
private theorem lowerRangeWith_substFvars_ground {Γ : UnorderedProgram}
    (hfld : ∀ r d, Γ.findField? r = some d → (fieldMonoTy Γ d).freeVars = [])
    (hsf : ∀ f ∈ Γ.stateFunctions, (f.heapFnTy Γ).freeVars = [])
    {R : Option LMonoTy → Option CExpr} (hR : ∀ ty g, R ty = some g → g.AnnotsGround [])
    {σ : List (String × Expr)}
    (hσ : ∀ p ∈ σ, ∀ q, LocExpr.lowerRangeWith Γ R p.2 = some q → q.AnnotsGround []) :
    ∀ e : Expr, TypeCheck.annotsPresent e = true →
      (∀ p ∈ e.opAnnots, (eraseMono Γ p.2).freeVars = []) →
      (∀ t ∈ e.binderAnnotations, (eraseMono Γ t).freeVars = []) →
      ∀ q, LocExpr.lowerRangeWith Γ R (substFvars σ e) = some q → q.AnnotsGround []
  | .const _ _, _, _, _, q, h | .bvar _ _, _, _, _, q, h => by
    simp only [substFvars] at h; rw [mapExpr.eq_def] at h
    simp only [LocExpr.lowerRangeWith, Option.some.injEq] at h; subst h; trivial
  | .op m o ty, hp, ho, _, q, h => by
    simp only [substFvars] at h; rw [mapExpr.eq_def] at h
    simp only [LocExpr.lowerRangeWith, Option.some.injEq] at h; subst h
    split
    · rename_i f hf
      refine annotsGround_mkApp _ _ (ground_of (hsf f (List.mem_of_find?_eq_some hf))) ?_
      simp only [List.mem_map]
      rintro a ⟨g, -, rfl⟩
      trivial
    · obtain ⟨t, rfl⟩ := Option.isSome_iff_exists.1 hp
      exact ground_of (ho (o, t) (by simp))
  | .read m l ty, hp, ho, hb, q, h =>
    lowerRangeWith_substFvars_ground_read hfld hsf hR hσ m ty l hp ho hb q h
  | .abs m n ty b, hp, ho, hb, q, h => by
    have ih := lowerRangeWith_substFvars_ground hfld hsf hR hσ b
    simp only [substFvars] at h ih; rw [mapExpr.eq_def] at h
    simp only [TypeCheck.annotsPresent, Bool.and_eq_true, Option.isSome_iff_exists] at hp
    obtain ⟨⟨t, rfl⟩, hp⟩ := hp
    simp only [LExpr.opAnnots_abs] at ho
    simp only [LExpr.binderAnnotations_abs, Option.toList_some, List.cons_append, List.nil_append,
      List.mem_cons, forall_eq_or_imp] at hb
    simp only [LocExpr.lowerRangeWith, Option.map_eq_some_iff] at h
    obtain ⟨q', hq', rfl⟩ := h
    exact ⟨ground_of hb.1, ih hp ho hb.2 q' hq'⟩
  | .quant m k n ty tr b, hp, ho, hb, q, h => by
    have ih1 := lowerRangeWith_substFvars_ground hfld hsf hR hσ tr
    have ih2 := lowerRangeWith_substFvars_ground hfld hsf hR hσ b
    simp only [substFvars] at h ih1 ih2; rw [mapExpr.eq_def] at h
    simp only [TypeCheck.annotsPresent, Bool.and_eq_true, Option.isSome_iff_exists] at hp
    obtain ⟨⟨⟨t, rfl⟩, hp1⟩, hp2⟩ := hp
    simp only [LExpr.opAnnots_quant, List.mem_append, or_imp, forall_and] at ho
    simp only [LExpr.binderAnnotations_quant, Option.toList_some, List.cons_append,
      List.nil_append, List.mem_cons, List.mem_append, or_imp, forall_and, forall_eq] at hb
    simp only [LocExpr.lowerRangeWith, Bind.bind, Pure.pure, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨a, ha, b', hb', z, hz, rfl⟩ := h
    exact ⟨ground_of hb.1, ih1 hp1 ho.1 hb.2.1 a ha,
      innerGuard_ground hR (ih2 hp2 ho.2 hb.2.2 b' hb') hz⟩
  | .app m f x, hp, ho, hb, q, h | .eq m f x, hp, ho, hb, q, h => by
    have ih1 := lowerRangeWith_substFvars_ground hfld hsf hR hσ f
    have ih2 := lowerRangeWith_substFvars_ground hfld hsf hR hσ x
    simp only [substFvars] at h ih1 ih2; rw [mapExpr.eq_def] at h
    simp only [TypeCheck.annotsPresent, Bool.and_eq_true] at hp
    simp only [LExpr.opAnnots_app, LExpr.opAnnots_eq, List.mem_append, or_imp,
      forall_and] at ho
    simp only [LExpr.binderAnnotations_app, LExpr.binderAnnotations_eq, List.mem_append, or_imp,
      forall_and] at hb
    simp only [LocExpr.lowerRangeWith, Bind.bind, Pure.pure, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨a, ha, b', hb', rfl⟩ := h
    exact ⟨ih1 hp.1 ho.1 hb.1 a ha, ih2 hp.2 ho.2 hb.2 b' hb'⟩
  | .ite m c x y, hp, ho, hb, q, h => by
    have ih1 := lowerRangeWith_substFvars_ground hfld hsf hR hσ c
    have ih2 := lowerRangeWith_substFvars_ground hfld hsf hR hσ x
    have ih3 := lowerRangeWith_substFvars_ground hfld hsf hR hσ y
    simp only [substFvars] at h ih1 ih2 ih3; rw [mapExpr.eq_def] at h
    simp only [TypeCheck.annotsPresent, Bool.and_eq_true] at hp
    simp only [LExpr.opAnnots_ite, List.mem_append, or_imp, forall_and] at ho
    simp only [LExpr.binderAnnotations_ite, List.mem_append, or_imp, forall_and] at hb
    simp only [LocExpr.lowerRangeWith, Bind.bind, Pure.pure, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨a, ha, b', hb', d, hd, rfl⟩ := h
    exact ⟨ih1 hp.1.1 ho.1.1 hb.1.1 a ha, ih2 hp.1.2 ho.1.2 hb.1.2 b' hb',
      ih3 hp.2 ho.2 hb.2 d hd⟩
/-- `lowerRangeWith_substFvars_ground` for a read. -/
private theorem lowerRangeWith_substFvars_ground_read {Γ : UnorderedProgram}
    (hfld : ∀ r d, Γ.findField? r = some d → (fieldMonoTy Γ d).freeVars = [])
    (hsf : ∀ f ∈ Γ.stateFunctions, (f.heapFnTy Γ).freeVars = [])
    {R : Option LMonoTy → Option CExpr} (hR : ∀ ty g, R ty = some g → g.AnnotsGround [])
    {σ : List (String × Expr)}
    (hσ : ∀ p ∈ σ, ∀ q, LocExpr.lowerRangeWith Γ R p.2 = some q → q.AnnotsGround [])
    (m : Core.ExpressionMetadata) (ty : Option LMonoTy) :
    ∀ l : Location, TypeCheck.annotsPresent (.read m l ty) = true →
      (∀ p ∈ (LExpr.read m l ty : Expr).opAnnots, (eraseMono Γ p.2).freeVars = []) →
      (∀ t ∈ (LExpr.read m l ty : Expr).binderAnnotations, (eraseMono Γ t).freeVars = []) →
      ∀ q, LocExpr.lowerRangeWith Γ R (substFvars σ (.read m l ty)) = some q → q.AnnotsGround []
  | .var x, _, _, _, q, h => by
    simp only [substFvars] at h; rw [mapExpr.eq_def] at h
    cases hl : σ.lookup x.name with
    | none =>
      simp only [hl, mapLocExprsIn, LocExpr.lowerRangeWith, Location.lowerRangeWith,
        Option.some.injEq] at h
      subst h; trivial
    | some r =>
      simp only [hl] at h
      obtain ⟨l₁, l₂, hl', -⟩ := List.lookup_eq_some_iff.1 hl
      exact hσ (x.name, r) (by rw [hl']; simp) q h
  | .field r f, hp, ho, hb, q, h => by
    have ih := lowerRangeWith_substFvars_ground hfld hsf hR hσ r
    simp only [substFvars] at h ih; rw [mapExpr.eq_def] at h
    simp only [TypeCheck.annotsPresent, TypeCheck.annotsPresentLoc] at hp
    simp only [LExpr.opAnnots_read, LExpr.binderAnnotations_read] at ho hb
    simp only [mapLocExprsIn, LocExpr.lowerRangeWith, Location.lowerRangeWith, Bind.bind,
      Pure.pure, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨d, hd, r', hr', rfl⟩ := h
    have ht := hfld f d hd
    refine annotsGround_apiCall (by simp [ht, heapTy, compositeTy, fieldTy, LMonoTy.arrow,
      LMonoTy.freeVars, LMonoTys.freeVars]) ?_
    simp only [List.mem_cons, List.mem_nil_iff, or_false]
    rintro a (rfl | rfl | rfl)
    · trivial
    · exact ih hp (by simpa [Lambda.LocShape.children, Location.exprs] using ho)
        (by simpa [Lambda.LocShape.children, Location.exprs] using hb) _ hr'
    · exact ground_of (by simp [ht, fieldTy, LMonoTy.freeVars, LMonoTys.freeVars])
  | .elem .., _, _, _, q, h | .stateAt .., _, _, _, q, h => by
    simp only [substFvars] at h; rw [mapExpr.eq_def] at h
    simp [mapLocExprsIn, LocExpr.lowerRangeWith, Location.lowerRangeWith] at h
end

/-- **The Core terms with given ranges of the atoms of the ranges of binders are ground**
(`rangeAtoms`), in a program whose constraints have ground annotations (`hcg`, a part of
`TypeCheck.programAnnotsGround`) and whose state-reading functions have closed `f$heap` types,
when the ranges `R` are ground. -/
private theorem rangeAtomsWith_ground {Γ : UnorderedProgram}
    (hfld : ∀ r d, Γ.findField? r = some d → (fieldMonoTy Γ d).freeVars = [])
    (hcg : ∀ k ∈ Γ.constrained, TypeCheck.annotsGround Γ k.constraint = true)
    (hsf : ∀ f ∈ Γ.stateFunctions, (f.heapFnTy Γ).freeVars = [])
    {R : Option LMonoTy → Option CExpr} (hR : ∀ ty g, R ty = some g → g.AnnotsGround [])
    {c : String} {p : Expr}
    (hp : p ∈ rangeAtoms Γ c) {q : CExpr} (hq : LocExpr.lowerRangeWith Γ R p = some q) :
    q.AnnotsGround [] := by
  obtain ⟨k, hk, rfl⟩ := rangeAtoms_mem hp
  have hF : TypeCheck.Form.source.ref.freeVars = [] := rfl
  have hg := hcg k hk
  simp only [TypeCheck.annotsGround, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    List.isEmpty_iff] at hg
  obtain ⟨⟨⟨hp, ho⟩, hb⟩, -⟩ := hg
  refine lowerRangeWith_substFvars_ground hfld hsf hR (fun x hx q hq => ?_) _ hp
    (fun o ho' => by rw [eraseMono_freeVars_form hF]; exact (ho o ho').2)
    (fun t ht => by rw [eraseMono_freeVars_form hF]; exact hb t ht) q hq
  simp only [List.mem_singleton] at hx
  subst hx
  simp only [mkFvar, LocExpr.lowerRangeWith, Location.lowerRangeWith, Option.some.injEq] at hq
  subst hq
  trivial

/-- **The constraint part of a range is ground** (`conPart`), over a ground heap, when the
constraint is. -/
private theorem conPart_ground {g h r : CExpr} (hg : g.AnnotsGround []) (hh : h.AnnotsGround [])
    (hr : conPart g h = some r) : r.AnnotsGround [] := by
  unfold conPart at hr
  split at hr
  · simp only [Option.some.injEq] at hr
    subst hr
    exact annotsGround_varClose _ g 0 hg
  · split at hr
    · simp only [Option.some.injEq] at hr
      subst hr
      exact ⟨⟨ground_of (by simp [heapTy, LMonoTy.freeVars, LMonoTys.freeVars]),
        annotsGround_varClose _ _ 0 (annotsGround_varClose _ g 1 hg)⟩, hh⟩
    · cases hr

/-- **The range of a binder with given constraint parts is ground** (`rangeWith`), over a
ground heap, when the constraint parts `P` are ground. -/
private theorem rangeWith_ground {Γ : UnorderedProgram} {P : String → Option CExpr}
    (hP : ∀ c g, P c = some g → g.AnnotsGround [])
    {ty : Option LMonoTy} {h r : CExpr} (hh : h.AnnotsGround [])
    (hr : rangeWith Γ P ty h = some r) :
    r.AnnotsGround [] := by
  have hal : (allocatedT h (.bvar Core.coreLoc 0)).AnnotsGround [] :=
    annotsGround_apiCall (n := "Heap.allocated") (args := [heapTy, compositeTy]) (res := .bool)
      rfl fun a ha => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
        rcases ha with rfl | rfl
        · exact hh
        · trivial
  unfold rangeWith at hr
  split at hr
  · cases hr
  split at hr
  · dsimp only at hr
    split at hr
    · simp only [Option.some.injEq] at hr
      subst hr
      refine boolOpT_ground (annotsGround_apiCall ?_ fun a ha => ?_)
        (annotsGround_apiCall (n := "Heap.allocated") (args := [heapTy, compositeTy]) (res := .bool)
          rfl fun a ha => ?_)
      · split <;> rfl
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha; subst ha; trivial
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
        rcases ha with rfl | rfl
        · exact hh
        · refine annotsGround_apiCall ?_ fun a ha => ?_
          · split <;> rfl
          · simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha; subst ha; trivial
    · split at hr
      · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hr
        obtain ⟨q, hq, hr⟩ := hr
        obtain ⟨g', hg', hr⟩ := hr
        have hg := conPart_ground (hP _ q hq) hh hg'
        split at hr <;> simp only [Option.some.injEq] at hr <;> subst hr
        · exact boolOpT_ground
            (boolOpT_ground hal (tagInT_ground (x := .bvar Core.coreLoc 0) trivial _)) hg
        · exact hg
      · cases hr
  · cases hr

/-- **The Core terms at a fuel of the atoms of the ranges of binders are ground**
(`rangeAtoms`, `LocExpr.lowerRangeF`), in a program as in `rangeAtomsWith_ground`. -/
private theorem rangeAtomsF_ground {Γ : UnorderedProgram}
    (hfld : ∀ r d, Γ.findField? r = some d → (fieldMonoTy Γ d).freeVars = [])
    (hcg : ∀ k ∈ Γ.constrained, TypeCheck.annotsGround Γ k.constraint = true)
    (hsf : ∀ f ∈ Γ.stateFunctions, (f.heapFnTy Γ).freeVars = []) :
    ∀ fuel {c : String} {p : Expr}, p ∈ rangeAtoms Γ c → ∀ {q : CExpr},
      LocExpr.lowerRangeF Γ fuel p = some q → q.AnnotsGround []
  | 0, _, _, hp, _, hq => rangeAtomsWith_ground hfld hcg hsf (fun _ _ h => by cases h) hp hq
  | fuel + 1, _, _, hp, _, hq => by
    simp only [LocExpr.lowerRangeF] at hq
    refine rangeAtomsWith_ground hfld hcg hsf (fun ty g hg => ?_) hp hq
    have hh : (LExpr.read Core.coreLoc (StateLabel.ident .current heapIdent) none :
        CExpr).AnnotsGround [] := trivial
    refine rangeWith_ground (fun c g' hg' => ?_) hh hg
    simp only [predRangeWith, Bind.bind, Option.bind_eq_some_iff] at hg'
    obtain ⟨gs, hgs, hg'⟩ := hg'
    refine conjoinT_all (fun q : CExpr => q.AnnotsGround []) (fun _ _ => boolOpT_ground)
      (fun a ha => ?_) hg'
    obtain ⟨p', hp', hpa⟩ := List.mapM_option_mem hgs a ha
    exact rangeAtomsF_ground hfld hcg hsf fuel hp' hpa

/-- **The Core terms of the atoms of the ranges of binders are ground** (`rangeAtoms`), in a
program whose constraints have ground annotations (`hcg`, a part of
`TypeCheck.programAnnotsGround`) and whose state-reading functions have closed `f$heap` types. -/
private theorem rangeAtoms_ground {Γ : UnorderedProgram}
    (hfld : ∀ r d, Γ.findField? r = some d → (fieldMonoTy Γ d).freeVars = [])
    (hcg : ∀ k ∈ Γ.constrained, TypeCheck.annotsGround Γ k.constraint = true)
    (hsf : ∀ f ∈ Γ.stateFunctions, (f.heapFnTy Γ).freeVars = []) {c : String} {p : Expr}
    (hp : p ∈ rangeAtoms Γ c) {q : CExpr} (hq : LocExpr.lowerRange Γ p = some q) :
    q.AnnotsGround [] :=
  rangeAtomsF_ground hfld hcg hsf _ hp hq

/-- **The range of a binder is ground** (`rangeAt`), over a ground heap, in a program as in
`rangeAtoms_ground`. -/
private theorem rangeAt_ground {Γ : UnorderedProgram}
    (hfld : ∀ r d, Γ.findField? r = some d → (fieldMonoTy Γ d).freeVars = [])
    (hcg : ∀ k ∈ Γ.constrained, TypeCheck.annotsGround Γ k.constraint = true)
    (hsf : ∀ f ∈ Γ.stateFunctions, (f.heapFnTy Γ).freeVars = [])
    {ty : Option LMonoTy} {h r : CExpr} (hh : h.AnnotsGround []) (hr : rangeAt Γ ty h = some r) :
    r.AnnotsGround [] := by
  unfold rangeAt at hr
  exact rangeWith_ground (fun _ _ hq => predRange_all (fun q : CExpr => q.AnnotsGround [])
    (fun _ _ => boolOpT_ground) (fun _ hp _ hq => rangeAtoms_ground hfld hcg hsf hp hq) hq) hh hr

/-- **A body guarded by the range of its binder is ground** (`guardRangeAt`), over a ground heap
and body, as in `rangeAt_ground`. -/
private theorem guardRangeAt_ground {Γ : UnorderedProgram}
    (hfld : ∀ r d, Γ.findField? r = some d → (fieldMonoTy Γ d).freeVars = [])
    (hcg : ∀ k ∈ Γ.constrained, TypeCheck.annotsGround Γ k.constraint = true)
    (hsf : ∀ f ∈ Γ.stateFunctions, (f.heapFnTy Γ).freeVars = [])
    {ty : Option LMonoTy} {k : Lambda.QuantifierKind} {h b : CExpr} (hh : h.AnnotsGround [])
    (hb : b.AnnotsGround []) : (guardRangeAt Γ ty k h b).AnnotsGround [] := by
  unfold guardRangeAt
  cases hr : rangeAt Γ ty h with
  | none => exact hb
  | some g => cases k <;> exact boolOpT_ground (rangeAt_ground hfld hcg hsf hh hr) hb

/-- The facts of a source expression `e` from which its elaboration is ground: its operators and
binders are annotated, at types the relation reads as closed types; each field it reads is
declared; it has no read of an array element without an element type (`encodeLocs`); the element
types it reads at are read as closed types. -/
private def SrcOk (Γ : UnorderedProgram) (e : LocExpr) : Prop :=
  TypeCheck.annotsPresent e = true ∧ (∀ p ∈ e.opAnnots, (eraseMono Γ p.2).freeVars = []) ∧
    (∀ t ∈ e.binderAnnotations, (eraseMono Γ t).freeVars = []) ∧
    (∀ r ∈ e.fieldRefs, (Γ.findField? r).isSome) ∧ (∃ e', TypeCheck.encodeLocs e = .ok e') ∧
    (∀ t ∈ TypeCheck.elemAnnots e, (eraseMono Γ t).freeVars = [])

/-- Both computations of a two-step `Except` chain whose second does not read the first
succeed when the chain does. -/
private theorem bind2_ok {ε α β γ : Type} {x : Except ε α} {y : Except ε β}
    {g : α → β → Except ε γ} {r : γ} (h : (x >>= fun a => y >>= fun b => g a b) = .ok r) :
    (∃ a, x = .ok a) ∧ ∃ b, y = .ok b := by
  cases x <;> cases y <;> simp_all [Bind.bind, Except.bind]

/-- The source facts of the body of an abstraction, and its binder annotated at a type the
relation reads as closed. -/
private theorem SrcOk.abs {Γ : UnorderedProgram} {m n ty} {b : LocExpr}
    (h : SrcOk Γ (.abs m n ty b)) :
    (∃ t, ty = some t ∧ (eraseMono Γ t).freeVars = []) ∧ SrcOk Γ b := by
  obtain ⟨hp, ho, hb, hf, ⟨e', he⟩, hl⟩ := h
  simp only [TypeCheck.annotsPresent, Bool.and_eq_true, Option.isSome_iff_exists] at hp
  obtain ⟨⟨t, rfl⟩, hp⟩ := hp
  simp only [TypeCheck.encodeLocs, Except.bind_is_ok] at he
  obtain ⟨b', hb', -⟩ := he
  simp only [LExpr.opAnnots_abs, LExpr.binderAnnotations_abs, Option.toList_some, List.cons_append,
    List.nil_append, List.mem_cons, forall_eq_or_imp] at ho hb
  exact ⟨⟨t, rfl, hb.1⟩, hp, ho, hb.2, hf, ⟨b', hb'⟩, hl⟩

/-- The source facts of the trigger and the body of a quantifier, and its binder annotated at a
type the relation reads as closed. -/
private theorem SrcOk.quant {Γ : UnorderedProgram} {m k n ty} {tr b : LocExpr}
    (h : SrcOk Γ (.quant m k n ty tr b)) :
    (∃ t, ty = some t ∧ (eraseMono Γ t).freeVars = []) ∧ SrcOk Γ tr ∧ SrcOk Γ b := by
  obtain ⟨hp, ho, hb, hf, ⟨e', he⟩, hl⟩ := h
  simp only [TypeCheck.annotsPresent, Bool.and_eq_true, Option.isSome_iff_exists] at hp
  obtain ⟨⟨⟨t, rfl⟩, hp1⟩, hp2⟩ := hp
  obtain ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ := bind2_ok he
  simp only [LExpr.opAnnots_quant, LExpr.binderAnnotations_quant, Option.toList_some,
    List.cons_append, List.nil_append, List.mem_cons, List.mem_append, or_imp, forall_and] at ho hb
  simp only [LocExpr.fieldRefs, List.mem_append, or_imp, forall_and] at hf
  simp only [TypeCheck.elemAnnots, List.mem_append, or_imp, forall_and] at hl
  exact ⟨⟨t, rfl, hb.1 t rfl⟩, ⟨hp1, ho.1, hb.2.1, hf.1, ⟨_, h1⟩, hl.1⟩,
    ⟨hp2, ho.2, hb.2.2, hf.2, ⟨_, h2⟩, hl.2⟩⟩

/-- The source facts of the two sides of a binary node: an application or an equation. -/
private theorem SrcOk.bin {Γ : UnorderedProgram} {a b : LocExpr}
    (hp : TypeCheck.annotsPresent a && TypeCheck.annotsPresent b)
    (ho : ∀ p ∈ a.opAnnots ++ b.opAnnots, (eraseMono Γ p.2).freeVars = [])
    (hb : ∀ t ∈ a.binderAnnotations ++ b.binderAnnotations, (eraseMono Γ t).freeVars = [])
    (hf : ∀ r ∈ a.fieldRefs ++ b.fieldRefs, (Γ.findField? r).isSome)
    (he : (∃ e', TypeCheck.encodeLocs a = .ok e') ∧ ∃ e', TypeCheck.encodeLocs b = .ok e')
    (hl : ∀ t ∈ TypeCheck.elemAnnots a ++ TypeCheck.elemAnnots b,
      (eraseMono Γ t).freeVars = []) : SrcOk Γ a ∧ SrcOk Γ b := by
  simp only [Bool.and_eq_true] at hp
  simp only [List.mem_append, or_imp, forall_and] at ho hb hf hl
  exact ⟨⟨hp.1, ho.1, hb.1, hf.1, he.1, hl.1⟩, ⟨hp.2, ho.2, hb.2, hf.2, he.2, hl.2⟩⟩

/-- The source facts of the sides of an application. -/
private theorem SrcOk.app {Γ : UnorderedProgram} {m} {a b : LocExpr}
    (h : SrcOk Γ (.app m a b)) : SrcOk Γ a ∧ SrcOk Γ b := by
  obtain ⟨hp, ho, hb, hf, ⟨e', he⟩, hl⟩ := h
  exact SrcOk.bin (by simpa [TypeCheck.annotsPresent] using hp) (by simpa using ho)
    (by simpa using hb) (by simpa [LocExpr.fieldRefs] using hf) (bind2_ok he)
    (by simpa [TypeCheck.elemAnnots] using hl)

/-- The source facts of the sides of an equation. -/
private theorem SrcOk.eq {Γ : UnorderedProgram} {m} {a b : LocExpr}
    (h : SrcOk Γ (.eq m a b)) : SrcOk Γ a ∧ SrcOk Γ b := by
  obtain ⟨hp, ho, hb, hf, ⟨e', he⟩, hl⟩ := h
  exact SrcOk.bin (by simpa [TypeCheck.annotsPresent] using hp) (by simpa using ho)
    (by simpa using hb) (by simpa [LocExpr.fieldRefs] using hf) (bind2_ok he)
    (by simpa [TypeCheck.elemAnnots] using hl)

/-- The source facts of the three parts of a conditional. -/
private theorem SrcOk.ite {Γ : UnorderedProgram} {m} {a b d : LocExpr}
    (h : SrcOk Γ (.ite m a b d)) : SrcOk Γ a ∧ SrcOk Γ b ∧ SrcOk Γ d := by
  obtain ⟨hp, ho, hb, hf, ⟨e', he⟩, hl⟩ := h
  simp only [TypeCheck.encodeLocs, Except.bind_is_ok] at he
  obtain ⟨a', ha, b', hb', d', hd, -⟩ := he
  simp only [TypeCheck.annotsPresent, Bool.and_eq_true] at hp
  simp only [LExpr.opAnnots_ite, LExpr.binderAnnotations_ite, LocExpr.fieldRefs,
    TypeCheck.elemAnnots, List.mem_append, or_imp, forall_and] at ho hb hf hl
  exact ⟨⟨hp.1.1, ho.1.1, hb.1.1, hf.1.1, ⟨_, ha⟩, hl.1.1⟩, ⟨hp.1.2, ho.1.2, hb.1.2, hf.1.2, ⟨_, hb'⟩,
    hl.1.2⟩, ⟨hp.2, ho.2, hb.2, hf.2, ⟨_, hd⟩, hl.2⟩⟩

/-- The source facts of the receiver of a field read, and the field declared. -/
private theorem SrcOk.field {Γ : UnorderedProgram} {m ty} {r : LocExpr} {f : FieldRef}
    (h : SrcOk Γ (.read m (.field r f) ty)) : (∃ d, Γ.findField? f = some d) ∧ SrcOk Γ r := by
  obtain ⟨hp, ho, hb, hf, ⟨e', he⟩, hl⟩ := h
  simp only [TypeCheck.encodeLocs, TypeCheck.encodeLoc, Except.bind_is_ok] at he
  obtain ⟨r', hr, -⟩ := he
  simp only [TypeCheck.annotsPresent, TypeCheck.annotsPresentLoc] at hp
  simp only [LExpr.opAnnots_read, LExpr.binderAnnotations_read, LocShape.children,
    Location.exprs, List.flatMap_cons, List.flatMap_nil, List.append_nil] at ho hb
  simp only [LocExpr.fieldRefs, Location.fieldRefs, List.mem_cons, forall_eq_or_imp] at hf
  simp only [TypeCheck.elemAnnots, TypeCheck.elemAnnotsLoc] at hl
  exact ⟨Option.isSome_iff_exists.1 hf.1, hp, ho, hb, hf.2, ⟨_, hr⟩, hl⟩

/-- The source facts of the array and the index of an element read, and the read annotated at
an element type the relation reads as closed. -/
private theorem SrcOk.elem {Γ : UnorderedProgram} {m ty} {a i : LocExpr}
    (h : SrcOk Γ (.read m (.elem a i) ty)) :
    (∃ t, ty = some t ∧ (eraseMono Γ t).freeVars = []) ∧ SrcOk Γ a ∧ SrcOk Γ i := by
  obtain ⟨hp, ho, hb, hf, ⟨e', he⟩, hl⟩ := h
  cases ty with
  | none => simp [TypeCheck.encodeLocs, TypeCheck.encodeLoc] at he
  | some t =>
    simp only [TypeCheck.encodeLocs, TypeCheck.encodeLoc] at he
    obtain ⟨⟨_, ha⟩, ⟨_, hi⟩⟩ := bind2_ok he
    simp only [TypeCheck.annotsPresent, TypeCheck.annotsPresentLoc, Bool.and_eq_true] at hp
    simp only [LExpr.opAnnots_read, LExpr.binderAnnotations_read, LocShape.children,
      Location.exprs, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append,
      or_imp, forall_and] at ho hb
    simp only [LocExpr.fieldRefs, Location.fieldRefs, List.mem_append, or_imp, forall_and] at hf
    simp only [TypeCheck.elemAnnots, TypeCheck.elemAnnotsLoc, Option.toList_some,
      List.cons_append, List.nil_append, List.mem_cons, List.mem_append, or_imp,
      forall_and] at hl
    exact ⟨⟨t, rfl, hl.1 t rfl⟩, ⟨hp.1, ho.1, hb.1, hf.1, ⟨_, ha⟩, hl.2.1⟩,
      ⟨hp.2, ho.2, hb.2, hf.2, ⟨_, hi⟩, hl.2.2⟩⟩

/-- The source facts of the expression of a time binder. -/
private theorem SrcOk.stateAt {Γ : UnorderedProgram} {m ty} {e : LocExpr} {s : StateLabel}
    (h : SrcOk Γ (.read m (.stateAt e s) ty)) : SrcOk Γ e := by
  obtain ⟨hp, ho, hb, hf, ⟨e', he⟩, hl⟩ := h
  simp only [TypeCheck.encodeLocs, TypeCheck.encodeLoc, Except.bind_is_ok] at he
  obtain ⟨r', hr, -⟩ := he
  simp only [TypeCheck.annotsPresent, TypeCheck.annotsPresentLoc] at hp
  simp only [LExpr.opAnnots_read, LExpr.binderAnnotations_read, LocShape.children,
    Location.exprs, List.flatMap_cons, List.flatMap_nil, List.append_nil] at ho hb
  simp only [LocExpr.fieldRefs, Location.fieldRefs] at hf
  simp only [TypeCheck.elemAnnots, TypeCheck.elemAnnotsLoc] at hl
  exact ⟨hp, ho, hb, hf, ⟨_, hr⟩, hl⟩

mutual
/-- **The elaboration of an expression is ground** (`AnnotsGround`): every operator and binder of
`elabC e` is annotated with a closed type, for an expression with the source facts `SrcOk`, in
a program whose fields have closed types (`hfld`), whose state-reading functions have closed
`f$heap` types (`hsf`) and whose constraints have ground annotations (`hcg`), which the ranges of
binders read (`rangeAtoms_ground`). -/
private theorem LocExpr.annotsGround_elabC (Γ : UnorderedProgram) (isMut : Core.CoreIdent → Bool)
    (mk : Bool) (hfld : ∀ r d, Γ.findField? r = some d → (fieldMonoTy Γ d).freeVars = [])
    (hsf : ∀ f ∈ Γ.stateFunctions, (f.heapFnTy Γ).freeVars = [])
    (hcg : ∀ k ∈ Γ.constrained, TypeCheck.annotsGround Γ k.constraint = true) :
    ∀ (e : LocExpr) (c : List Bool) (st : Option StateLabel), SrcOk Γ e →
      (LocExpr.elabC Γ isMut mk e c st).AnnotsGround []
  | .const _ _, _, _, _ => trivial
  | .bvar _ _, _, _, _ => trivial
  | .op m o ty, c, st, ⟨hp, ho, _⟩ => by
    simp only [LocExpr.elabC]
    split
    · rename_i f hf
      refine annotsGround_mkApp _ _ (ground_of (hsf f (List.mem_of_find?_eq_some hf))) ?_
      simp only [List.mem_cons, List.mem_map]
      rintro a (rfl | ⟨g, -, rfl⟩)
      · exact atStamp_ground (heapAt_ground c)
      · exact atStamp_ground trivial
    · obtain ⟨t, rfl⟩ := Option.isSome_iff_exists.1 hp
      exact ground_of (ho (o, t) (by simp))
  | .read m l ty, c, st, h => Location.annotsGround_elabC Γ isMut mk hfld hsf hcg m ty l c st h
  | .abs m n ty b, c, st, h => by
    obtain ⟨⟨t, rfl, ht⟩, hb⟩ := h.abs
    exact ⟨ground_of ht, LocExpr.annotsGround_elabC Γ isMut mk hfld hsf hcg b _ st hb⟩
  | .quant m k n ty tr b, c, st, h => by
    obtain ⟨⟨t, rfl, ht⟩, htr, hb⟩ := h.quant
    exact ⟨ground_of ht, LocExpr.annotsGround_elabC Γ isMut mk hfld hsf hcg tr _ st htr,
      guardObj_ground (atStamp_ground (heapAt_ground _)) trivial
        (guardRangeAt_ground hfld hcg hsf (atStamp_ground (heapAt_ground _))
          (LocExpr.annotsGround_elabC Γ isMut mk hfld hsf hcg b _ st hb))⟩
  | .app m a b, c, st, h => by
    obtain ⟨ha, hb⟩ := h.app
    exact ⟨LocExpr.annotsGround_elabC Γ isMut mk hfld hsf hcg a c st ha,
      LocExpr.annotsGround_elabC Γ isMut mk hfld hsf hcg b c st hb⟩
  | .ite m a b d, c, st, h => by
    obtain ⟨ha, hb, hd⟩ := h.ite
    exact ⟨LocExpr.annotsGround_elabC Γ isMut mk hfld hsf hcg a c st ha,
      LocExpr.annotsGround_elabC Γ isMut mk hfld hsf hcg b c st hb,
      LocExpr.annotsGround_elabC Γ isMut mk hfld hsf hcg d c st hd⟩
  | .eq m a b, c, st, h => by
    obtain ⟨ha, hb⟩ := h.eq
    exact ⟨LocExpr.annotsGround_elabC Γ isMut mk hfld hsf hcg a c st ha,
      LocExpr.annotsGround_elabC Γ isMut mk hfld hsf hcg b c st hb⟩
/-- **The elaboration of a read is ground**, as in `LocExpr.annotsGround_elabC`. -/
private theorem Location.annotsGround_elabC (Γ : UnorderedProgram) (isMut : Core.CoreIdent → Bool)
    (mk : Bool) (hfld : ∀ r d, Γ.findField? r = some d → (fieldMonoTy Γ d).freeVars = [])
    (hsf : ∀ f ∈ Γ.stateFunctions, (f.heapFnTy Γ).freeVars = [])
    (hcg : ∀ k ∈ Γ.constrained, TypeCheck.annotsGround Γ k.constraint = true)
    (m : Core.ExpressionMetadata) (ty : Option LMonoTy) :
    ∀ (l : Location) (c : List Bool) (st : Option StateLabel), SrcOk Γ (.read m l ty) →
      (Location.elabC Γ isMut mk m ty l c st).AnnotsGround []
  | .var x, c, st, _ => by
    simp only [Location.elabC]
    split
    · exact ⟨trivial, stampAt_ground c st⟩
    · trivial
  | .field r f, c, st, h => by
    obtain ⟨⟨d, hd⟩, hr⟩ := h.field
    simp only [Location.elabC, hd, readT]
    have ht := hfld f d hd
    refine annotsGround_apiCall (by simp [ht, heapTy, compositeTy, fieldTy, LMonoTy.arrow,
      LMonoTy.freeVars, LMonoTys.freeVars]) ?_
    simp only [List.mem_cons, List.mem_nil_iff, or_false]
    rintro a (rfl | rfl | rfl)
    · exact atStamp_ground (heapAt_ground c)
    · exact LocExpr.annotsGround_elabC Γ isMut mk hfld hsf hcg r c st hr
    · exact ground_of (by simp [ht, fieldTy, LMonoTy.freeVars, LMonoTys.freeVars])
  | .elem a i, c, st, h => by
    obtain ⟨⟨t, rfl, ht⟩, ha, hi⟩ := h.elem
    simp only [Location.elabC, elemAtT, selectT]
    refine annotsGround_apiCall (by simp [ht, elemMapTy, LMonoTy.arrow, LMonoTy.freeVars,
      LMonoTys.freeVars]) ?_
    simp only [List.mem_cons, List.mem_nil_iff, or_false]
    rintro b (rfl | rfl)
    · simp only [readT]
      refine annotsGround_apiCall (by simp [ht, heapTy, compositeTy, fieldTy, elemMapTy,
        LMonoTy.arrow, LMonoTy.freeVars, LMonoTys.freeVars]) ?_
      simp only [List.mem_cons, List.mem_nil_iff, or_false]
      rintro b (rfl | rfl | rfl)
      · exact atStamp_ground (heapAt_ground c)
      · exact LocExpr.annotsGround_elabC Γ isMut mk hfld hsf hcg a c st ha
      · exact ground_of (by simp [ht, fieldTy, elemMapTy, LMonoTy.freeVars, LMonoTys.freeVars])
    · exact LocExpr.annotsGround_elabC Γ isMut mk hfld hsf hcg i c st hi
  | .stateAt e t, c, st, h => by
    have he := h.stateAt
    simp only [Location.elabC]
    split
    · exact ⟨⟨⟨ground_of (by simp [hatTy, heapTy, stampTy, LMonoTy.arrow, LMonoTy.freeVars,
        LMonoTys.freeVars]), ground_of (by simp [stampTy, LMonoTy.freeVars, LMonoTys.freeVars]),
        LocExpr.annotsGround_elabC Γ isMut mk hfld hsf hcg e _ none he⟩, heapAt_ground c⟩,
        stampLit_ground t⟩
    · exact LocExpr.annotsGround_elabC Γ isMut mk hfld hsf hcg e c (some t) he
end

/-- The checker's annotation of a source expression whose annotations are ground
(`TypeCheck.annotsGround`) gives its source facts `SrcOk`. -/
private theorem srcOk_of_annotateIn {Γ : UnorderedProgram} {C : TypeCheck.Ctx}
    {tys : TypeCheck.Tys} {e e' : LocExpr} {exp : Option LMonoTy} {ef : Bool}
    (hg : TypeCheck.annotsGround Γ e = true)
    (h : TypeCheck.annotateIn .source Γ C tys e exp ef = .ok e') : SrcOk Γ e := by
  obtain ⟨tbl, e1, -, -, -, -, htf, hte, hfr, hel, -, -, he1, -⟩ := TypeCheck.annotateIn_inv h
  have hF : TypeCheck.Form.source.ref.freeVars = [] := rfl
  simp only [TypeCheck.annotsGround, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    List.isEmpty_iff] at hg
  obtain ⟨⟨⟨hp, ho⟩, hb⟩, -⟩ := hg
  refine ⟨hp, fun q hq => ?_, fun t ht => ?_, fun r hr => ?_, ⟨e1, he1⟩, fun t ht => ?_⟩
  · rw [eraseMono_freeVars_form hF]; exact (ho q hq).2
  · rw [eraseMono_freeVars_form hF]; exact hb t ht
  · obtain ⟨t, ht⟩ := hfr r hr
    obtain ⟨d, hd, -⟩ := htf r t ht
    simp [hd]
  · rw [eraseMono_freeVars_form hF]; exact hte t (hel t ht)

/-- A successful `mapError` is a success. -/
private theorem mapError_ok' {ε ε' α : Type} {f : ε → ε'} {x : Except ε α} {v : α}
    (h : x.mapError f = .ok v) : x = .ok v := by
  cases x <;> simp_all [Except.mapError]

/-- **The checker annotates every postcondition, every check of a body and every loop
invariant**: a successful `checkProcedure` annotates (`annotateIn`) each postcondition, the
expression of each `assert`, `assume` and `cover` of a block (`TypeCheck.checkOf?`), and each
loop invariant. -/
private theorem checkProcedure_annot {F : TypeCheck.Form} {Γ : UnorderedProgram}
    {C : TypeCheck.Ctx} {p p' : Procedure} (h : TypeCheck.checkProcedure F Γ C p = .ok p') :
    (∀ post ∈ p.ensures, ∃ tys e', TypeCheck.annotateIn F Γ C tys post.cond
      (some TypeCheck.boolTy) = .ok e') ∧
    (∀ b, p.body = some b → ∀ lb ∈ b.cfg.blocks, ∀ c ∈ lb.2.cmds, ∀ e,
      TypeCheck.checkOf? c = some e →
      ∃ tys e', TypeCheck.annotateIn F Γ C tys e (some TypeCheck.boolTy) = .ok e') ∧
    (∀ b, p.body = some b → ∀ inv ∈ b.invariants, ∀ ne ∈ inv.invariants,
      ∃ tys e', TypeCheck.annotateIn F Γ C tys ne.2 (some TypeCheck.boolTy) = .ok e') := by
  unfold TypeCheck.checkProcedure at h
  obtain ⟨tys, -, h⟩ := (Except.bind_is_ok _ _ _).1 h
  obtain ⟨_req, -, h⟩ := (Except.bind_is_ok _ _ _).1 h
  obtain ⟨oldTys, -, h⟩ := (Except.bind_is_ok _ _ _).1 h
  obtain ⟨ens, hens, h⟩ := (Except.bind_is_ok _ _ _).1 h
  refine ⟨fun post hpost => ?_, fun b hb lb hlb c hc e he => ?_, fun b hb inv hinv ne hne => ?_⟩
  · obtain ⟨_, _, hq⟩ := mapM_except_mem_left _ _ _ hens post hpost
    obtain ⟨e', he', -⟩ := (Except.bind_is_ok _ _ _).1 hq
    exact ⟨oldTys, e', he'⟩
  · simp only [hb] at h
    obtain ⟨bl, hbl, -⟩ := (Except.bind_is_ok _ _ _).1 h
    obtain ⟨_, _, hq⟩ := mapM_except_mem_left _ _ _ hbl lb hlb
    obtain ⟨cmds, hcmds, -⟩ := (Except.bind_is_ok _ _ _).1 hq
    obtain ⟨c', -, hc'⟩ := mapM_except_mem_left _ _ _ hcmds c hc
    unfold TypeCheck.checkOf? at he
    split at he <;> cases he <;>
    · simp only [TypeCheck.checkCmd, TypeCheck.checkBaseCmd, Except.bind_is_ok] at hc'
      obtain ⟨-, ⟨e', he', -⟩, -⟩ := hc'
      exact ⟨tys, e', he'⟩
  · simp only [hb] at h
    obtain ⟨bl, -, h⟩ := (Except.bind_is_ok _ _ _).1 h
    obtain ⟨invs, hinvs, -⟩ := (Except.bind_is_ok _ _ _).1 h
    obtain ⟨_, _, hq⟩ := mapM_except_mem_left _ _ _ hinvs inv hinv
    obtain ⟨es, hes, -⟩ := (Except.bind_is_ok _ _ _).1 hq
    obtain ⟨_, _, hq⟩ := mapM_except_mem_left _ _ _ hes ne hne
    obtain ⟨e', he', -⟩ := (Except.bind_is_ok _ _ _).1 hq
    exact ⟨oldTys, e', he'⟩

/-- **The checker annotates every postcondition and every check of the procedures of a program it
accepts**, and every loop invariant, in some frame and context. -/
private theorem run_annot {F : TypeCheck.Form} {Γ q : UnorderedProgram}
    (h : TypeCheck.run F Γ = .ok q) {p : Procedure} (hp : p ∈ Γ.procedures) :
    ∃ C, (∀ post ∈ p.ensures, ∃ tys e', TypeCheck.annotateIn F Γ C tys post.cond
      (some TypeCheck.boolTy) = .ok e') ∧
    (∀ b, p.body = some b → ∀ lb ∈ b.cfg.blocks, ∀ c ∈ lb.2.cmds, ∀ e,
      TypeCheck.checkOf? c = some e →
      ∃ tys e', TypeCheck.annotateIn F Γ C tys e (some TypeCheck.boolTy) = .ok e') ∧
    (∀ b, p.body = some b → ∀ inv ∈ b.invariants, ∀ ne ∈ inv.invariants,
      ∃ tys e', TypeCheck.annotateIn F Γ C tys ne.2 (some TypeCheck.boolTy) = .ok e') := by
  unfold TypeCheck.run at h
  simp only [Except.bind_is_ok] at h
  obtain ⟨-, -, C, -, -, -, -, -, -, -, -, -, -, -, procs, hprocs, -⟩ := h
  obtain ⟨_, _, hq⟩ := mapM_except_mem_left _ _ _ hprocs p hp
  exact ⟨C, checkProcedure_annot (mapError_ok' hq)⟩

/-- The constraints of a program with ground annotations (`TypeCheck.programAnnotsGround`) have
ground annotations. -/
private theorem programAnnotsGround_constraints {Γ : UnorderedProgram}
    (hg : TypeCheck.programAnnotsGround Γ = true) :
    ∀ k ∈ Γ.constrained, TypeCheck.annotsGround Γ k.constraint = true := by
  simp only [TypeCheck.programAnnotsGround, Bool.and_eq_true, List.all_eq_true] at hg
  exact fun k hk => (hg.1.1.1 k hk).1

/-- The elaboration `elabM` of a source expression with the facts `SrcOk` is ground. -/
private theorem elabM_annotsGround {Γ : UnorderedProgram} (isMut : Core.CoreIdent → Bool)
    (hfld : ∀ r d, Γ.findField? r = some d → (fieldMonoTy Γ d).freeVars = [])
    (hsf : ∀ f ∈ Γ.stateFunctions, (f.heapFnTy Γ).freeVars = [])
    (hcg : ∀ k ∈ Γ.constrained, TypeCheck.annotsGround Γ k.constraint = true)
    {e : LocExpr} (he : SrcOk Γ e) : (LocExpr.elabM Γ isMut e).AnnotsGround [] :=
  ⟨ground_of (by simp [hatTy, heapTy, stampTy, LMonoTy.arrow, LMonoTy.freeVars,
    LMonoTys.freeVars]), ground_of (by simp [stampTy, LMonoTy.freeVars, LMonoTys.freeVars]),
    LocExpr.annotsGround_elabC Γ isMut true hfld hsf hcg e [false] none he⟩

/-- **`hg` for a postcondition**: the elaboration of a postcondition of a procedure of a program
that the source checker accepts (`TypeCheck.run .source`) and whose annotations are ground
(`TypeCheck.programAnnotsGround`, which `groundAnnotsPass` checks) is ground. -/
theorem run_ensures_annotsGround {Γ q : UnorderedProgram}
    (h : TypeCheck.run .source Γ = .ok q) (hg : TypeCheck.programAnnotsGround Γ = true)
    (isMut : Core.CoreIdent → Bool) {p : Procedure} (hp : p ∈ Γ.procedures) {post}
    (hpost : post ∈ p.ensures) : (LocExpr.elabM Γ isMut post.cond).AnnotsGround [] := by
  have hcg := programAnnotsGround_constraints hg
  obtain ⟨C, hens, -, -⟩ := run_annot h hp
  obtain ⟨tys, e', he'⟩ := hens post hpost
  simp only [TypeCheck.programAnnotsGround, Bool.and_eq_true, List.all_eq_true] at hg
  exact elabM_annotsGround isMut (timeTypeCheck_fieldsClosed (run_timeTypeCheck h))
    (timeTypeCheck_stateFuncsClosed (run_timeTypeCheck h)) hcg
    (srcOk_of_annotateIn ((hg.2 p hp).1.2 post hpost) he')

/-- **`hg` for a check of a body**: the elaboration of the expression of an `assert`, `assume` or
`cover` (`TypeCheck.checkOf?`) of a block of a procedure of a program as in
`run_ensures_annotsGround` is ground. -/
theorem run_check_annotsGround {Γ q : UnorderedProgram}
    (h : TypeCheck.run .source Γ = .ok q) (hg : TypeCheck.programAnnotsGround Γ = true)
    (isMut : Core.CoreIdent → Bool) {p : Procedure} (hp : p ∈ Γ.procedures) {b : Body}
    (hb : p.body = some b) {lb} (hlb : lb ∈ b.cfg.blocks) {c : IRCmd} (hc : c ∈ lb.2.cmds)
    {e : LocExpr} (he : TypeCheck.checkOf? c = some e) :
    (LocExpr.elabM Γ isMut e).AnnotsGround [] := by
  have hcg := programAnnotsGround_constraints hg
  obtain ⟨C, -, hchk, -⟩ := run_annot h hp
  obtain ⟨tys, e', he'⟩ := hchk b hb lb hlb c hc e he
  simp only [TypeCheck.programAnnotsGround, Bool.and_eq_true, List.all_eq_true] at hg
  have hce : e ∈ c.exprs := by
    unfold TypeCheck.checkOf? at he
    split at he <;> cases he <;> simp [IRCmd.exprs]
  have hgb := (hg.2 p hp).2
  simp only [hb, Option.all_some, List.all_eq_true, Bool.and_eq_true] at hgb
  exact elabM_annotsGround isMut (timeTypeCheck_fieldsClosed (run_timeTypeCheck h))
    (timeTypeCheck_stateFuncsClosed (run_timeTypeCheck h)) hcg
    (srcOk_of_annotateIn ((hgb.1 lb hlb).1 c hc e hce) he')

/-- **`hg` for a loop invariant**: the elaboration of a loop invariant of a body of a procedure of
a program as in `run_ensures_annotsGround` is ground. -/
theorem run_invariant_annotsGround {Γ q : UnorderedProgram}
    (h : TypeCheck.run .source Γ = .ok q) (hg : TypeCheck.programAnnotsGround Γ = true)
    (isMut : Core.CoreIdent → Bool) {p : Procedure} (hp : p ∈ Γ.procedures) {b : Body}
    (hb : p.body = some b) {inv : LoopInvariants} (hinv : inv ∈ b.invariants)
    {ne : String × LocExpr} (hne : ne ∈ inv.invariants) :
    (LocExpr.elabM Γ isMut ne.2).AnnotsGround [] := by
  have hcg := programAnnotsGround_constraints hg
  obtain ⟨C, -, -, hinvs⟩ := run_annot h hp
  obtain ⟨tys, e', he'⟩ := hinvs b hb inv hinv ne hne
  simp only [TypeCheck.programAnnotsGround, Bool.and_eq_true, List.all_eq_true] at hg
  have hgb := (hg.2 p hp).2
  simp only [hb, Option.all_some, List.all_eq_true, Bool.and_eq_true] at hgb
  exact elabM_annotsGround isMut (timeTypeCheck_fieldsClosed (run_timeTypeCheck h))
    (timeTypeCheck_stateFuncsClosed (run_timeTypeCheck h)) hcg
    (srcOk_of_annotateIn (hgb.2 inv hinv ne hne) he')

mutual
/-- `refsTo` in the form of the elaborations is the relation's `eraseRefs`. -/
private theorem refsTo_elab {Γ : UnorderedProgram} :
    (t : LMonoTy) → TypeCheck.refsTo TypeCheck.Form.elab Γ t = eraseRefs Γ t
  | .ftvar _ | .bitvec _ => by simp [TypeCheck.refsTo, eraseRefs]
  | .tcons n [] => by
    by_cases hr : isRefName Γ n
    · simp [TypeCheck.refsTo, eraseRefs, hr, TypeCheck.Form.elab]
    · by_cases hc : n = "$Composite"
      · subst hc
        simp [TypeCheck.refsTo, eraseRefs, hr, TypeCheck.Form.elab, compositeTy, eraseRefsList]
      · simp [TypeCheck.refsTo, eraseRefs, hr, hc, TypeCheck.refsToList, eraseRefsList]
  | .tcons n (a :: as) => by
    simp only [TypeCheck.refsTo, eraseRefs, List.isEmpty_cons, Bool.false_and, Bool.false_eq_true,
      ite_false]
    rw [refsToList_elab]
/-- `refsTo_elab` on a list of types. -/
private theorem refsToList_elab {Γ : UnorderedProgram} :
    (ts : List LMonoTy) → TypeCheck.refsToList TypeCheck.Form.elab Γ ts = eraseRefsList Γ ts
  | [] => rfl
  | t :: ts => by
    simp only [TypeCheck.refsToList, eraseRefsList, refsTo_elab t, refsToList_elab ts]
end

/-- **The checker's reading of a type in the form of the elaborations is the relation's**
(`eraseMono`). -/
theorem eraseMono_elab (Γ : UnorderedProgram) (t : LMonoTy) :
    TypeCheck.eraseMono TypeCheck.Form.elab Γ t = eraseMono Γ t := by
  rw [TypeCheck.eraseMono, eraseMono, refsTo_elab]

/-- Every type `tys` gives a name, `tys'` gives it too. -/
private abbrev TysKept (tys tys' : TypeCheck.Tys) : Prop :=
  ∀ (n : String) (t : LMonoTy), tys[n]? = some t → tys'[n]? = some t

/-- `bindTys` keeps the types it has and gives `x` the type `t`. -/
private theorem bindTys_kept {tys tys' : TypeCheck.Tys} {x : Core.Expression.Ident} {t : LMonoTy}
    (h : TypeCheck.bindTys tys x t = .ok tys') : TysKept tys tys' ∧ tys'[x.name]? = some t := by
  unfold TypeCheck.bindTys at h
  split at h
  · rename_i t' ht
    split at h
    · cases h
      rename_i heq
      exact ⟨fun _ _ h => h, by rw [ht, beq_iff_eq.1 heq]⟩
    · cases h
  · rename_i hn
    cases h
    refine ⟨fun n t' h' => ?_, by simp⟩
    rw [Std.HashMap.getElem?_insert]
    split
    · rename_i he
      rw [← beq_iff_eq.1 he, hn] at h'
      cases h'
    · exact h'

/-- A fold whose steps keep the types keeps them, and each element's step ends in a map whose
types the result keeps. -/
private theorem foldlM_kept {α : Type} {f : TypeCheck.Tys → α → Except String TypeCheck.Tys}
    (hf : ∀ acc a acc', f acc a = .ok acc' → TysKept acc acc') :
    ∀ {L : List α} {acc tys}, L.foldlM f acc = .ok tys →
      TysKept acc tys ∧ ∀ a ∈ L, ∃ acc0 acc1, f acc0 a = .ok acc1 ∧ TysKept acc1 tys
  | [], acc, tys, h => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨fun _ _ h => h, nofun⟩
  | a :: L, acc, tys, h => by
    rw [List.foldlM_cons] at h
    obtain ⟨acc1, h1, h⟩ := (Except.bind_is_ok _ _ _).1 h
    obtain ⟨hk, hL⟩ := foldlM_kept hf h
    refine ⟨fun n t h' => hk n t (hf _ _ _ h1 n t h'), fun b hb => ?_⟩
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨acc, acc1, h1, hk⟩
    · exact hL b hb

/-- A step of the fold of `frameTys` over the parameters and the globals binds `x` at the
erased `t`. -/
private theorem paramStep {F : TypeCheck.Form} {Γ : UnorderedProgram} {acc acc' : TypeCheck.Tys}
    {xt : Core.Expression.Ident × Core.Expression.Ty}
    (h : (do TypeCheck.bindTys acc xt.1 (← TypeCheck.eraseTy F Γ xt.2)) = .ok acc') :
    TysKept acc acc' ∧ ∀ m, TypeCheck.eraseTy F Γ xt.2 = .ok m → acc'[xt.1.name]? = some m := by
  obtain ⟨m, hm, h⟩ := (Except.bind_is_ok _ _ _).1 h
  obtain ⟨hk, hx⟩ := bindTys_kept h
  exact ⟨hk, fun m' hm' => by rw [hm] at hm'; cases hm'; exact hx⟩

/-- A step of the fold of `frameTys` over the commands of a block keeps the types, and binds the
variable of an `init` at its erased type. -/
private theorem cmdStep {F : TypeCheck.Form} {Γ : UnorderedProgram} {acc acc' : TypeCheck.Tys}
    {c : IRCmd}
    (h : (match c with
        | .cmd (.init x ty _ _) => do TypeCheck.bindTys acc x (← TypeCheck.eraseTy F Γ ty)
        | _ => pure acc) = .ok acc') :
    TysKept acc acc' ∧ ∀ x ty e md m, c = .cmd (.init x ty e md) →
      TypeCheck.eraseTy F Γ ty = .ok m → acc'[x.name]? = some m := by
  split at h
  · rename_i x ty _ _
    obtain ⟨hk, hx⟩ := paramStep (xt := (x, ty)) h
    exact ⟨hk, fun x' ty' e' md' m hc hm => by cases hc; exact hx m hm⟩
  · cases h
    rename_i hn
    exact ⟨fun _ _ h => h, fun x ty e md m hc => absurd hc (hn x ty e md)⟩

/-- **The frame types give a declared name the erased type of its declaration**: the type that
`declTyOf` reads for `n`. -/
private theorem frameTys_declTyOf {F : TypeCheck.Form} {Γ : UnorderedProgram} {p : Procedure}
    {b : Body} {tys : TypeCheck.Tys} (h : TypeCheck.frameTys F Γ p = .ok tys)
    (hb : p.body = some b) {n : String} {t : Core.Expression.Ty} {m : LMonoTy}
    (hd : declTyOf Γ p b n = some t) (hm : TypeCheck.eraseTy F Γ t = .ok m) :
    tys[n]? = some m := by
  unfold TypeCheck.frameTys at h
  obtain ⟨acc, hacc, h⟩ := (Except.bind_is_ok _ _ _).1 h
  simp only [hb] at h
  obtain ⟨acc2, hacc2, h⟩ := (Except.bind_is_ok _ _ _).1 h
  have k3 := (foldlM_kept (fun _ _ _ h => (bindTys_kept h).1) h).1
  obtain ⟨k2, hblk⟩ :=
    foldlM_kept (fun _ _ _ h => (foldlM_kept (fun _ _ _ h => (cmdStep h).1) h).1) hacc2
  obtain ⟨-, hpar⟩ := foldlM_kept (fun _ _ _ h => (paramStep h).1) hacc
  unfold declTyOf at hd
  split at hd
  · rename_i xt hxt
    cases hd
    have hn : xt.1.name = n := by simpa using List.find?_some hxt
    obtain ⟨a0, a1, h1, hk⟩ :=
      hpar xt (by simpa [List.append_assoc] using List.mem_of_find?_eq_some hxt)
    exact k3 _ _ (k2 _ _ (hk _ _ (hn ▸ (paramStep h1).2 m hm)))
  · obtain ⟨lb, hlb, ht⟩ := List.mem_flatMap.1 (List.mem_of_mem_head? hd)
    obtain ⟨c, hc, hct⟩ := List.mem_filterMap.1 ht
    obtain ⟨b0, b1, hb1, kb⟩ := hblk lb hlb
    obtain ⟨c0, c1, hc1, kc⟩ := (foldlM_kept (fun _ _ _ h => (cmdStep h).1) hb1).2 c hc
    have hcm := (cmdStep hc1).2
    split at hct
    · rename_i x ty e md
      split at hct
      · rename_i hx
        cases hct
        have := hcm x _ e md m rfl hm
        rw [beq_iff_eq.1 hx] at this
        exact k3 _ _ (kb _ _ (kc _ _ this))
      · cases hct
    · cases hct

/-- **`hvar` for a declared variable.** In the store of a check of the state `s`, whose store
holds a value of its declared type at each declared variable it binds (`TypedStore`, which
`cortex_reachable_typed` gives), a variable `x` that the body declares, that the store binds and
whose name is no name of a time stamp has the type the frame types give it. -/
theorem checkStore_ann_declared {Γ : UnorderedProgram} {p : Procedure} {b : Body}
    {tys : TypeCheck.Tys} (hfr : TypeCheck.frameTys TypeCheck.Form.elab Γ p = .ok tys)
    (hb : p.body = some b) {f : Fac} {s : CState} (hty : TypedStore f (declAnn Γ p b) s.env.store)
    {x : Core.CoreIdent} {m : LMonoTy} (hd : declAnn Γ p b x = some m)
    (hv : (s.env.store x).isSome) (hold : ∀ z, x ≠ oldIdent z) {ty : LMonoTy}
    (hx : tys[x.name]? = some ty) :
    ValStore.ann (T := Core.CoreLParams) (s.checkStore (heapStore s.env.store s.heap)) x =
      some ty := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hv
  have hvt := hty x v m hv hd
  simp only [IsOfTy, Imperative.HasVal.valueOfTy, LTy.toMonoType?, Option.some.injEq] at hvt
  unfold declAnn at hd
  obtain ⟨t, ht, hm⟩ := Option.bind_eq_some_iff.1 hd
  obtain ⟨vs, m0⟩ := t
  cases vs with
  | cons _ _ => simp [eraseTy, LTy.toMonoType?] at hm
  | nil =>
    simp only [eraseTy, LTy.toMonoType?, Option.some.injEq] at hm
    have hty' := frameTys_declTyOf hfr hb ht
      (m := m) (by simp [TypeCheck.eraseTy, LTy.toMonoType?, eraseMono_elab, hm])
    rw [hx] at hty'
    cases hty'
    rw [ValStore.ann, CState.checkStore, Stamps.bind_of_ne hold, heapStore, hv, Option.some_or,
      Option.map_some, hvt.2]

end

end Cortex.Sem
