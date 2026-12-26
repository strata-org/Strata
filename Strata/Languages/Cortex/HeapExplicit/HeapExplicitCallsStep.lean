/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsRel
import all Strata.Languages.Cortex.Semantics
import all Strata.Languages.Cortex.SafeRefsProps
import all Strata.Languages.Cortex.Module
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicit
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitProps
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitSim
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitNew
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsProc
import Strata.Languages.Core.IdentifiersProps

/-! # Steps of the input simulated by the output's within a block

A check of the input runs as itself in the output, and keeps both states.

## Key results

- `check_step`: a check of the input is simulated by itself.
-/

namespace Cortex.HeapExplicit

open Imperative Lambda Cortex.Sem

public section

/-- A check of the input, run in its state `s`, which binds no `$heap`, is simulated from a state
`s'` with the same factory, a store that agrees off the heap's names, and the input's heap in
`$heap`: the output runs it and keeps its state, with an event of the same value. -/
theorem check_step {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {c : IRCmd}
    (hc : ChkCmd Γ c) {s s₁ s' : CState} {evs : Trace Core.Expression}
    (h : EvalIRCmd (Program.unordered Γ).ctx s c s₁ evs)
    (hf : s'.env.factory = s.env.factory) (hσ : OffHeap s.env.store s'.env.store)
    (hn : s.env.store (ident heapVar) = none) (hh : s'.env.store (ident heapVar) = some s.heap)
    (hT : StampsOff s.times s'.times) :
    s₁.exn = s.exn ∧ s₁ = s ∧ ∃ evs', EvalIRCmd (Program.unordered Γ').ctx s' c s' evs' ∧
      HTrace evs evs' := by
  obtain ⟨l, e, md, hce, he, hu⟩ := hc
  obtain ⟨-, het, hee⟩ := ctx_erase hrun
  have he' : ExprHeapRead (eraseExpr (Program.unordered Γ).ctx e) := by
    rwa [show eraseExpr (Program.unordered Γ).ctx = eraseExpr Γ by
      exact ctx_eraseExpr _]
  have hev : Core.Expression.eval s'.env.factory s'.env.store
      (eraseExpr (Program.unordered Γ).ctx e) = Core.Expression.eval s.env.factory
        (heapStore s.env.store s.heap) (eraseExpr (Program.unordered Γ).ctx e) := by
    rw [hf]
    refine LExpr.denoteEval_congr (T := Core.CoreLParams) (M := s.env.factory) _ fun x ty hx => ?_
    rcases he' x ty hx with hx' | rfl
    · have hne : x.name ≠ readHeapVar := fun hn => hx' (hn ▸ pfx_isPrefixOf "")
      simp only [heapStore, hσ x hx', hne, ite_false, Option.or_none]
    · simp only [heapStore, hn, hh, Option.none_or]; rfl
  have hev₀ : (∀ x ∈ HasFvars.getFvars (P := Core.Expression)
      (eraseExpr (Program.unordered Γ).ctx e), ¬ x.name = readHeapVar) →
      Core.Expression.eval s'.env.factory s'.env.store (eraseExpr (Program.unordered Γ).ctx e) =
        Core.Expression.eval s.env.factory s.env.store (eraseExpr (Program.unordered Γ).ctx e) := by
    intro hno
    rw [hf]
    refine LExpr.denoteEval_congr (T := Core.CoreLParams) (M := s.env.factory) _ fun x ty hx => ?_
    rcases he' x ty hx with hx' | rfl
    · exact hσ x hx'
    · refine (hno (ident heapVar) ?_ (by simp [ident, heapVar, readHeapVar])).elim
      simp only [HasFvars.getFvars]
      rw [Lambda.getVars_eq_freeVars_idents]
      exact List.mem_map.2 ⟨_, hx, rfl⟩
  rcases hce with rfl | rfl <;> cases h with
  | baseHeap hr _ _ _ _ hrh =>
    obtain ⟨x, hx, hx'⟩ :=
      LocExpr.stateName_mem_hfvs_of_hasRead_rd (UnorderedProgram.sfReads_readsHeap _) e _
        (by simpa [cmdHasRead] using hr)
    obtain ⟨t, ht⟩ := LocExpr.hfvs_freeVars_lower (Program.unordered Γ).ctx e _ hx
    simp only [eraseCmd, Imperative.Cmd.readsHeap, List.any_eq_false] at hrh
    refine absurd ?_ (hrh x (by
      simp only [eraseExpr, HasFvars.getFvars]
      rw [Lambda.getVars_eq_freeVars_idents]
      exact List.mem_map.2 ⟨_, ht, rfl⟩))
    exact StateName.readsHeap hx'
  | baseState hbs _ hr =>
    obtain ⟨_, hb, rfl⟩ := evalCState_iff.1 hbs
    simp only [eraseCmd] at hb
    cases hb
    have hr' := hr
    simp only [eraseCmd, Imperative.Cmd.readsHeap, List.any_eq_false, Bool.or_eq_true,
      beq_iff_eq, not_or] at hr
    refine ⟨rfl, rfl, _, EvalIRCmd.base (by
      simp only [eraseCmd, hee]
      first | exact .eval_assert | exact .eval_check | exact .eval_assume)
      (fun _ _ h hne => absurd h hne)
      (fun _ _ _ h => nomatch h) (by simpa [eraseCmd, hee] using hr')
      (.inr (heapIdent_ne_none hh)), ?_⟩
    exact .keep ⟨rfl, rfl, trivial, hf, rfl, hev₀ fun x hx => (hr x hx).1⟩ .nil
  | check hr hb =>
    have hoff := offHeap_heapStore (h := s.heap) (h' := s'.heap) hσ
    rw [heapStore_bound hh] at hoff
    have hhp : s'.env.store heapIdent = heapStore s.env.store s.heap heapIdent := by
      rw [heapIdent_eq, hh]
      simp only [heapStore, hn, Option.none_or]; simp [heapVar, readHeapVar, ident]
    obtain ⟨evs', h', ht⟩ := StampsOff.check hT hoff hhp hb hr fun l' e' md' hc x ty hx => by
      have he₁ : e' = eraseExpr (Program.unordered Γ).ctx e := by
        simp only [eraseCmd] at hc
        rcases hc with h | h | h | h <;> cases h <;> rfl
      subst he₁
      rw [ctx_eraseExpr] at hx
      exact ChkCmd.stamp he hu x ty hx
    have hcmd : eraseCmd (Program.unordered Γ').ctx = eraseCmd (Program.unordered Γ).ctx := by
      funext c; simp only [eraseCmd, eraseRhs, hee, het]
    refine ⟨rfl, rfl, evs', .check (σ := s'.times.bind s'.env.store) (by rw [hcmd]; exact hr) ?_,
      ht⟩
    rw [hcmd, hf, heapStore_bound hh]
    exact h'

/-- Every name `σ` binds, `σ'` binds to a value of the same type. -/
@[expose] def KeepsTy (f : Fac) (σ σ' : Store) : Prop :=
  ∀ y u t, σ y = some u → IsOfTy f u t → ∃ u', σ' y = some u' ∧ IsOfTy f u' t

/-- Each variable that `rv` lists, at the first type `rv` gives it, has a type with a safety fact
(`hasSafeT`), and holds a value of that type where `σ` binds it. -/
@[expose] def RefsHold (f : Fac) (rv : List (String × LMonoTy)) (σ : Store) : Prop :=
  ∀ y m, rv.lookup y = some m → hasSafeT m = true ∧
    ∀ v, σ (ident y) = some v → IsOfTy f v m

/-- A store that keeps the types of `σ`, and binds the variables of `rv` that `σ` does not bind
only to values of the types `rv` gives them, holds such values in the variables of `rv` when `σ`
does. -/
theorem RefsHold.keeps {f : Fac} {rv : List (String × LMonoTy)} {σ σ' : Store}
    (hr : RefsHold f rv σ) (hk : KeepsTy f σ σ')
    (hn : ∀ y m, rv.lookup y = some m → σ (ident y) = none → ∀ v, σ' (ident y) = some v →
      IsOfTy f v m) :
    RefsHold f rv σ' := by
  intro y m hy
  refine ⟨(hr y m hy).1, fun v hv => ?_⟩
  cases hσ : σ (ident y) with
  | none => exact hn y m hy hσ v hv
  | some u =>
    obtain ⟨u', hu', ht⟩ := hk _ u _ hσ ((hr y m hy).2 u hσ)
    exact Option.some.inj (hu'.symm.trans hv) ▸ ht

/-- An update to a value of the type of the value held keeps the types of the store. -/
theorem updateState_keepsTy {f : Fac} {σ σ' : Store} {x : Core.Expression.Ident} {v : SemValue}
    (hu : UpdateState Core.Expression σ x v σ')
    (ht : HasVal.valueOfStoredTy (P := Core.Expression) f σ x v) : KeepsTy f σ σ' := by
  intro y u t hy hut
  cases hu with
  | update hold hsome hrest =>
  by_cases hyx : y = x
  · subst hyx
    obtain ⟨prev, ty, hp, h1, h2⟩ := ht
    cases hp.symm.trans hy
    exact ⟨_, hsome, h2.1, hut.2.trans (h1.2.symm.trans h2.2)⟩
  · exact ⟨u, (hrest y (Ne.symm hyx)).trans hy, hut⟩

/-- A store with the same bindings keeps its types. -/
theorem KeepsTy.refl (f : Fac) (σ : Store) : KeepsTy f σ σ := fun _ u _ hy ht => ⟨u, hy, ht⟩

/-- An `init` initializes its variable to a value of its declared type. -/
theorem evalCmdE_init {f : Fac} {σ σ' : Store} {x : Core.Expression.Ident} {t : LTy}
    {e : ExprOrNondet Core.Expression} {md : MetaData Core.Expression} {evs : Trace Core.Expression}
    (h : EvalCmdE Core.Expression f σ (.init x t e md) σ' evs) :
    ∃ v, InitState Core.Expression σ x v σ' ∧ HasVal.valueOfTy (P := Core.Expression) f v t := by
  cases h with
  | eval_init _ hi hty _ => exact ⟨_, hi, hty⟩
  | eval_init_unconstrained hi hty _ => exact ⟨_, hi, hty⟩

/-- A `set` updates its variable to a value of the type of the value it holds. -/
theorem evalCmdE_set {f : Fac} {σ σ' : Store} {x : Core.Expression.Ident}
    {e : ExprOrNondet Core.Expression} {md : MetaData Core.Expression} {evs : Trace Core.Expression}
    (h : EvalCmdE Core.Expression f σ (.set x e md) σ' evs) :
    ∃ v, UpdateState Core.Expression σ x v σ' ∧
      HasVal.valueOfStoredTy (P := Core.Expression) f σ x v := by
  cases h with
  | eval_set _ hu hty _ => exact ⟨_, hu, hty⟩
  | eval_set_nondet hu hty _ => exact ⟨_, hu, hty⟩

/-- An initialization or an update of `x` leaves the other names and binds `x`. -/
theorem written_only {σ σ' : Store} {x : Core.Expression.Ident} {v : SemValue}
    (h : InitState Core.Expression σ x v σ' ∨ UpdateState Core.Expression σ x v σ') :
    σ' x = some v ∧ ∀ y, y ≠ x → σ' y = σ y := by
  rcases h with h | h
  · cases h with
    | init _ hs hr => exact ⟨hs, fun y hy => hr y (Ne.symm hy)⟩
  · cases h with
    | update _ hs hr => exact ⟨hs, fun y hy => hr y (Ne.symm hy)⟩

/-- The view of a state unviewed is the state's store. -/
theorem CState.unview_view (s : CState) : s.unview s.view = s.env.store := by
  funext x
  by_cases hx : x = heapIdent
  · simp [CState.unview, hx]
  · simp [CState.unview, CState.view, hx]

/-- A step taken in the view that keeps the types of its stores keeps those of the state's. -/
theorem keepsTy_unview {f : Fac} {s : CState} {σ' : Store}
    (h : ∀ y u t, s.view y = some u → IsOfTy f u t → ∃ u', σ' y = some u' ∧ IsOfTy f u' t) :
    KeepsTy f s.env.store (s.unview σ') := by
  intro y u t hy ht
  by_cases hyh : y = heapIdent
  · subst hyh
    exact ⟨u, by simp only [CState.unview, ↓reduceIte]; exact hy, ht⟩
  · obtain ⟨u', hu', ht'⟩ := h y u t (by simpa [CState.view, hyh] using hy) ht
    exact ⟨u', by simp [CState.unview, hyh, hu'], ht'⟩

/-- An initialization in the view of a state of a variable that is not the heap's is one in the
state's store, unviewed. -/
theorem initState_unview {s : CState} {σ' : Store} {x : Core.Expression.Ident} {v : SemValue}
    (hx : x ≠ heapIdent) (h : InitState Core.Expression s.view x v σ') :
    InitState Core.Expression s.env.store x v (s.unview σ') := by
  cases h with
  | init hn hs hr =>
    refine .init ?_ ?_ fun y hy => ?_
    · simpa [CState.view, hx] using hn
    · simp [CState.unview, hx, hs]
    · by_cases hyh : y = heapIdent
      · simp [CState.unview, hyh]
      · simp [CState.unview, hyh, hr y hy, CState.view]

/-- An update in the view of a state of a variable that is not the heap's is one in the state's
store, unviewed. -/
theorem updateState_unview {s : CState} {σ' : Store} {x : Core.Expression.Ident} {v : SemValue}
    (hx : x ≠ heapIdent) (h : UpdateState Core.Expression s.view x v σ') :
    UpdateState Core.Expression s.env.store x v (s.unview σ') := by
  cases h with
  | update hold hs hr =>
    obtain ⟨old, hold'⟩ : ∃ old, s.env.store x = some old := by
      simp only [CState.view, hx, ↓reduceIte] at hold
      exact ⟨_, hold⟩
    refine .update hold' ?_ fun y hy => ?_
    · simp [CState.unview, hx, hs]
    · by_cases hyh : y = heapIdent
      · simp [CState.unview, hyh]
      · simp [CState.unview, hyh, hr y hy, CState.view]

/-- The facts of `SRel` that a command of a block keeps, but `StateRel` and safety: a base
command, a field read, a field write or a type test that names no variable with the prefix
`$heap`, and that declares a variable of `rv` only at a type that erases to the type `rv` gives
it, keeps the heap a heap, the variables of `rv` at the types `rv` gives them, the store free of
the heap's names, and the factory. -/
theorem local_facts {Γ : UnorderedProgram} {rv : List (String × LMonoTy)} {c : IRCmd}
    {s s₁ : CState}
    {evs : Trace Core.Expression} (h : EvalIRCmd (Program.unordered Γ).ctx s c s₁ evs)
    (hl : (∃ b, c = .cmd b ∧ NoLocWrite b) ∨ (∃ e r w md, c = .writeField e r w md) ∨
      (∃ x e t md, c = .instanceOf x e t md) ∨
      (∃ x a i t md, c = .readElem x a i t md) ∨ (∃ a i v t md, c = .writeElem a i v t md) ∨
      (∃ x a md, c = .arrayLength x a md) ∨ ∃ l md, c = .snapshot l md)
    (hoff : CmdOff Γ c)
    (hinit : ∀ x t e md, c = .cmd (.init x t e md) → ∀ m, rv.lookup x.name = some m →
      safeMono? Γ t = some m)
    (hh : IsOfTy s.env.factory s.heap heapTy) (hr : RefsHold s.env.factory rv s.env.store)
    (hn : ∀ y : Core.Expression.Ident, pfx.isPrefixOf y.name → s.env.store y = none) :
    s₁.env.factory = s.env.factory ∧ IsOfTy s.env.factory s₁.heap heapTy ∧
      RefsHold s.env.factory rv s₁.env.store ∧
      ∀ y : Core.Expression.Ident, pfx.isPrefixOf y.name → s₁.env.store y = none := by
  have hx : ∀ x, x.name ∈ assignedNames c → ∀ y : Core.Expression.Ident, pfx.isPrefixOf y.name →
      y ≠ x := fun x hx y hy e => hoff.assigned _ hx (e ▸ hy)
  have hw : ∀ (σ' : Store) x v, x.name ∈ assignedNames c →
      (InitState Core.Expression s.env.store x v σ' ∨
        UpdateState Core.Expression s.env.store x v σ') →
      KeepsTy s.env.factory s.env.store σ' →
      (s.env.store x = none → ∀ m, rv.lookup x.name = some m → IsOfTy s.env.factory v m) →
      RefsHold s.env.factory rv σ' ∧
        ∀ y : Core.Expression.Ident, pfx.isPrefixOf y.name → σ' y = none := by
    intro σ' x v hxa hwr hk hv
    obtain ⟨hs, hrest⟩ := written_only hwr
    refine ⟨hr.keeps hk fun y m hy hnone u hu => ?_, fun y hy => ?_⟩
    · by_cases hyx : ident y = x
      · subst hyx
        exact Option.some.inj (hs.symm.trans hu) ▸ hv hnone m hy
      · exact absurd ((hrest _ hyx).symm.trans hu) (by rw [hnone]; exact nofun)
    · exact (hrest y (hx x hxa y hy)).trans (hn y hy)
  rcases hl with ⟨b, rfl, hnl⟩ | ⟨e, r, w, md, rfl⟩ | ⟨x, e, t, md, rfl⟩ |
    ⟨x, a, i, t, md, rfl⟩ | ⟨a, i, v, t, md, rfl⟩ | ⟨x, a, md, rfl⟩ | ⟨l, md, rfl⟩
  · cases h with
    | check => exact ⟨rfl, hh, hr, hn⟩
    | setLoc hn _ => exact (hnl _ _ _ rfl hn).elim
    | baseHeap _ _ hev _ _ =>
    have hxh : ∀ x : Core.Expression.Ident, x.name ∈ assignedNames (IRCmd.cmd b) →
        x ≠ heapIdent :=
      fun x hxa hxe => hoff.assigned x.name hxa (by rw [hxe, heapIdent_eq]; exact pfx_heapVar)
    have hk : KeepsTy s.env.factory s.env.store _ :=
      keepsTy_unview fun y u t hy ht => evalCmdE_keepsTy hev hy ht
    cases b with
      | init x t e md =>
        simp only [eraseCmd] at hev
        obtain ⟨v, hi, hty⟩ := evalCmdE_init hev
        refine ⟨rfl, hh, hw _ x v (by simp [assignedNames])
          (.inl (initState_unview (hxh x (by simp [assignedNames])) hi)) hk fun _ m hxr => ?_⟩
        obtain ⟨hm, -⟩ := safeMono?_some (hinit _ t _ md rfl m hxr)
        rw [show eraseTy (Program.unordered Γ).ctx t = eraseTy Γ t by
          cases t; simp only [eraseTy, ctx_eraseMono], hm] at hty
        exact hty
      | set x e md =>
        obtain ⟨x, rfl⟩ := hnl.set_var
        simp only [eraseCmd] at hev
        obtain ⟨v, hu, -⟩ := evalCmdE_set hev
        have hxa : x.name ∈ assignedNames (IRCmd.cmd (.set (.var x) e md)) := by
          simp [assignedNames, Location.assigned]
        refine ⟨rfl, hh, hw _ x v hxa (.inr (updateState_unview (hxh x hxa) hu)) hk
          fun hnone _ => ?_⟩
        obtain ⟨⟨_, hold⟩, -, -⟩ := Imperative.UpdateState.inv _ hu
        simp only [CState.view, hxh x hxa, ↓reduceIte] at hold
        rw [hnone] at hold; cases hold
      | _ =>
        simp only [eraseCmd] at hev
        cases hev <;> exact ⟨rfl, hh, by rw [CState.unview_view]; exact hr,
          by rw [CState.unview_view]; exact hn⟩
    | baseState hbs _ =>
    obtain ⟨_, hb, rfl⟩ := evalCState_iff.1 hbs
    have hk : KeepsTy s.env.factory s.env.store _ := fun y u t hy ht => evalCmdE_keepsTy hb hy ht
    cases b with
    | init x t e md =>
      simp only [eraseCmd] at hb
      obtain ⟨v, hi, hty⟩ := evalCmdE_init hb
      refine ⟨rfl, hh, hw _ x v (by simp [assignedNames]) (.inl hi) hk fun _ m hxr => ?_⟩
      obtain ⟨hm, -⟩ := safeMono?_some (hinit _ t _ md rfl m hxr)
      rw [show eraseTy (Program.unordered Γ).ctx t = eraseTy Γ t by
        cases t; simp only [eraseTy, ctx_eraseMono], hm] at hty
      exact hty
    | set x e md =>
      obtain ⟨x, rfl⟩ := hnl.set_var
      simp only [eraseCmd] at hb
      obtain ⟨v, hu, -⟩ := evalCmdE_set hb
      refine ⟨rfl, hh, hw _ x v (by simp [assignedNames, Location.assigned]) (.inr hu) hk
        fun hnone _ _ => ?_⟩
      obtain ⟨⟨_, hold⟩, -, -⟩ := Imperative.UpdateState.inv _ hu
      rw [hnone] at hold; cases hold
    | _ =>
      simp only [eraseCmd] at hb
      cases hb <;> exact ⟨rfl, hh, hr, hn⟩
  · obtain ⟨ro, w, d, h', -, -, -, -, -, -, hwr, -, rfl, -⟩ := EvalIRCmd.writeField_inv h
    exact ⟨rfl, write_isHeap hwr, hr, hn⟩
  · cases h with
    | instanceOf _ _ _ hst hu =>
    refine ⟨rfl, hh, hw _ x _ (by simp [assignedNames]) (.inr hu) (updateState_keepsTy hu hst)
      fun hnone _ _ => ?_⟩
    cases hu with
    | update hold _ _ => rw [hnone] at hold; cases hold
  · cases h with
    | readElem _ _ _ _ _ _ _ hst hu =>
    refine ⟨rfl, hh, hw _ x _ (by simp [assignedNames]) (.inr hu) (updateState_keepsTy hu hst)
      fun hnone _ _ => ?_⟩
    cases hu with
    | update hold _ _ => rw [hnone] at hold; cases hold
  · cases h with
    | writeElem _ _ _ _ _ _ _ _ hwt hwr => exact ⟨rfl, writeElem_isHeap hwt hwr, hr, hn⟩
  · cases h with
    | arrayLength _ _ _ hst hu =>
    refine ⟨rfl, hh, hw _ x _ (by simp [assignedNames]) (.inr hu) (updateState_keepsTy hu hst)
      fun hnone _ _ => ?_⟩
    cases hu with
    | update hold _ _ => rw [hnone] at hold; cases hold
  · cases h
    exact ⟨rfl, hh, hr, hn⟩

/-- A variable without the prefix `$heap` names no such variable once erased. -/
theorem fvar_off {Γ : UnorderedProgram} {x : Core.Expression.Ident} (hx : ¬ pfx.isPrefixOf x.name) :
    ExprOffHeap (eraseExpr Γ (mkFvar x.name)) := by
  intro y ty hy
  simp only [eraseExpr, mkFvar, LocExpr.lower, Location.lower, LExpr.freeVars_read_identifier,
    List.mem_singleton, Prod.mk.injEq] at hy
  rw [hy.1]; exact hx

/-- A variable that names no time stamp of a variable with the prefix `$heap` names none once
erased. -/
theorem fvar_unres {Γ : UnorderedProgram} {x : Core.Expression.Ident}
    (hx : (stampVar? x.name).any pfx.isPrefixOf = false) :
    ExprUnres (eraseExpr Γ (mkFvar x.name)) := by
  intro y ty hy
  simp only [eraseExpr, mkFvar, LocExpr.lower, Location.lower, LExpr.freeVars_read_identifier,
    List.mem_singleton, Prod.mk.injEq] at hy
  rw [hy.1]; exact hx

/-- A name without the prefixes `$heap` and `old ` is not reserved (`reservedName`). -/
theorem reservedName_of_noOld {y : String} (hp : ¬ pfx.isPrefixOf y)
    (ho : Core.CoreIdent.oldStr.isPrefixOf y = false) : reservedName y = false := by
  have h := stampVar?_of_ne_oldIdent (ne_oldIdent_of_noOld (y := ⟨y, ()⟩) ho)
  simp only at h
  simp [reservedName, hp, h]

/-- A constraint check on a variable that is not reserved (`reservedName`) is a check. -/
theorem checkOfVar_chk {Γ : UnorderedProgram} (hp : PredOff Γ) {assert : Bool} {t : String}
    {x : Core.Expression.Ident} {md : MD} (hx : reservedName x.name = false) :
    ∀ c ∈ checkOf (Program.unordered Γ).ctx assert t (mkFvar x.name) md, ChkCmd Γ (.cmd c) :=
  have hx' := reservedName_eq_false hx
  checkOf_chk hp (fvar_off (by simp [hx'.1])) rfl (fvar_unres hx'.2.2)

/-- The assumption at a read into a variable that is not reserved (`reservedName`) is a check. -/
theorem readCheckOfVar_chk {Γ : UnorderedProgram} (hp : PredOff Γ) {t : String}
    {x : Core.Expression.Ident} {md : MD} (hx : reservedName x.name = false) :
    ∀ c ∈ readCheckOf (Program.unordered Γ).ctx t (mkFvar x.name) md, ChkCmd Γ (.cmd c) := by
  intro c hc
  obtain ⟨u, -, hc⟩ := mem_readCheckOf hc
  exact checkOfVar_chk hp hx c hc

/-- The check of a cast into a variable that is not reserved (`reservedName`) is a check. -/
theorem castCheckOfVar_chk {Γ : UnorderedProgram} (hp : PredOff Γ) {t : String}
    {x : Core.Expression.Ident} {md : MD} (hx : reservedName x.name = false) (mode : CastMode) :
    ∀ c ∈ castCheckOf (Program.unordered Γ).ctx mode t (mkFvar x.name) md, ChkCmd Γ (.cmd c) := by
  cases mode
  · exact checkOfVar_chk hp hx
  · exact readCheckOfVar_chk hp hx

/-- The check of the constrained type of a variable that is not reserved (`reservedName`) is a
check. -/
theorem checkVar_chk {Γ : UnorderedProgram} (hp : PredOff Γ) {vars : List (String × String)}
    {assert : Bool} {x : Core.Expression.Ident} {md : MD} (hx : reservedName x.name = false) :
    ∀ c ∈ checkVar (Program.unordered Γ).ctx vars assert x md, ChkCmd Γ (.cmd c) := by
  intro c hc
  simp only [checkVar] at hc
  split at hc
  · exact checkOfVar_chk hp hx c hc
  · cases hc

/-- The assumption after a nondeterministic write of a variable that is not reserved
(`reservedName`) is a check. -/
theorem havocCheck_chk {Γ : UnorderedProgram} (hp : PredOff Γ) {vars : List (String × String)}
    {x : Core.Expression.Ident} {md : MD} (hx : reservedName x.name = false) :
    ∀ c ∈ havocCheck (Program.unordered Γ).ctx vars x md, ChkCmd Γ (.cmd c) := by
  intro c hc
  simp only [havocCheck] at hc
  split at hc
  · exact readCheckOfVar_chk hp hx c hc
  · cases hc

/-- The checked form of a command of a block that stays in it is a base command, a field write, a
type test, an element read or write, an array length or a snapshot, naming no variable with the
prefix `$heap`, followed by checks. -/
theorem checked_local {Γ : UnorderedProgram} (hp : PredOff Γ) (hclosed : ConstraintsClosed Γ)
    {vars : List (String × String)}
    {rv : List (String × LMonoTy)} {c₀ c : IRCmd} {tail cs : List IRCmd} (hk : LocalCmd c₀)
    (hoff : CmdOff Γ c₀) (hcs : lowerCmd Γ rv c₀ = .ok cs)
    (hck : checkedCmd (Program.unordered Γ).ctx vars c₀ = c :: tail) :
    CmdOff Γ c ∧ (∀ c' ∈ tail, ChkCmd Γ c') ∧
      ((∃ b, c = .cmd b ∧ NoLocWrite b) ∨ (∃ e r w md, c = .writeField e r w md) ∨
        (∃ x e t md, c = .instanceOf x e t md) ∨
      (∃ x a i t md, c = .readElem x a i t md) ∨ (∃ a i v t md, c = .writeElem a i v t md) ∨
      (∃ x a md, c = .arrayLength x a md) ∨ ∃ l md, c = .snapshot l md) ∧
      ∀ x t e md, c = .cmd (.init x t e md) → c₀ = c := by
  have hchk : ∀ (l : List (Cmd CortexExpression)), (∀ c ∈ l, ChkCmd Γ (.cmd c)) →
      ∀ c' ∈ l.map IRCmd.cmd, ChkCmd Γ c' := fun l hl c' hc' => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'; exact hl c hc
  have hoa : ∀ y ∈ assignedNames c₀, reservedName y = false := fun y hy =>
    reservedName_of_noOld (hoff.assigned y hy) (hoff.oldAssigned y hy)
  cases c₀ with
  | cmd b =>
    cases b with
    | init x t e md =>
      have hx : reservedName x.name = false := hoa _ (by simp [assignedNames])
      cases e <;> simp only [checkedCmd, checkedBaseCmd, List.map_cons, List.cons.injEq] at hck <;>
        obtain ⟨rfl, rfl⟩ := hck <;>
        exact ⟨hoff, hchk _ (by first | exact checkVar_chk hp hx | exact havocCheck_chk hp hx),
          .inl ⟨_, rfl, fun _ _ _ h => nomatch h⟩, fun _ _ _ _ _ => rfl⟩
    | set l e md =>
      cases l with
      | var x =>
        have hx : reservedName x.name = false := hoa _ (by simp [assignedNames, Location.assigned])
        by_cases hfr : (IRCmd.cmd (.set (.var x) e md)).fieldRead? = none
        · rw [checkedCmd_cmd_of_fieldRead_none hfr (NoLocWrite.setVar _ _ _)] at hck
          cases e <;> simp only [checkedBaseCmd, List.map_cons, List.cons.injEq] at hck <;>
            obtain ⟨rfl, rfl⟩ := hck <;>
            exact ⟨hoff, hchk _ (by first | exact checkVar_chk hp hx | exact havocCheck_chk hp hx),
              .inl ⟨_, rfl, NoLocWrite.setVar _ _ _⟩, fun _ _ _ _ h => nomatch h⟩
        · cases e with
          | nondet => exact absurd rfl hfr
          | det p =>
            cases p <;> try exact absurd rfl hfr
            rename_i m loc ty
            cases loc <;> try exact absurd rfl hfr
            simp only [checkedCmd] at hck
            split at hck
            · obtain ⟨rfl, rfl⟩ := List.cons.inj hck
              refine ⟨hoff, hchk _ fun c hc => ?_, .inl ⟨_, rfl, NoLocWrite.setVar _ _ _⟩,
                fun _ _ _ _ h => nomatch h⟩
              rcases List.mem_append.mp hc with hc | hc
              · exact readCheckOfVar_chk hp hx c hc
              · split at hc
                · cases hc
                · exact checkVar_chk hp hx c hc
            · obtain ⟨rfl, rfl⟩ := List.cons.inj hck
              exact ⟨hoff, nofun, .inl ⟨_, rfl, NoLocWrite.setVar _ _ _⟩,
                fun _ _ _ _ h => nomatch h⟩
      | field o r =>
        cases e with
        | det w => exact hk.elim
        | nondet => simp [lowerCmd] at hcs
      | elem a i => simp [lowerCmd] at hcs
      | stateAt a l => simp [lowerCmd] at hcs
    | _ =>
      simp only [checkedCmd, checkedBaseCmd, List.map_cons, List.map_nil, List.cons.injEq] at hck
      obtain ⟨rfl, rfl⟩ := hck
      exact ⟨hoff, nofun, .inl ⟨_, rfl, fun _ _ _ h => nomatch h⟩,
        fun _ _ _ _ h => nomatch h⟩
  | cast x t e m md =>
    have hx : reservedName x.name = false := hoa _ (by simp [assignedNames])
    simp only [checkedCmd, List.cons.injEq] at hck
    obtain ⟨rfl, rfl⟩ := hck
    refine ⟨⟨fun e' he' => hoff.vars e' (by simpa [IRCmd.exprs, Location.exprs] using he'),
      fun h => (h trivial).elim,
      fun y hy => hoff.assigned y (by simpa [assignedNames, Location.assigned] using hy),
      fun _ e' he' => hoff.timePure id e' (by simpa [IRCmd.exprs, Location.exprs] using he'),
          fun h => (h trivial).elim, hoff.sfOK,
          fun _ _ _ h => (by rcases h with h | h | h | h <;> cases h),
          fun y hy => hoff.oldAssigned y (by simpa [assignedNames, Location.assigned] using hy),
          fun h => (h trivial).elim, fun h => (h trivial).elim, fun h => h.elim⟩,
      hchk _ fun c hc => ?_,
      .inl ⟨_, rfl, NoLocWrite.setVar _ _ _⟩, fun _ _ _ _ h => nomatch h⟩
    rcases List.mem_append.mp hc with hc | hc
    · exact castCheckOfVar_chk hp hx m c hc
    · split at hc
      · cases hc
      · exact checkVar_chk hp hx c hc
  | instanceOf x o t md =>
    have hx : reservedName x.name = false := hoa _ (by simp [assignedNames])
    simp only [checkedCmd] at hck
    split at hck
    · rename_i q hq
      simp only [List.cons.injEq] at hck
      obtain ⟨rfl, rfl⟩ := hck
      have hqoff : ExprOffHeap (eraseExpr Γ q) := fun y ty hy =>
        lowerCmd_instanceOf_off hcs hq (y, ty) hy
      obtain ⟨n, -, hq⟩ := Option.bind_eq_some_iff.mp hq
      have hqo : q.timePure = true := pred_timePure (fun c hc => (hclosed c hc).2.2.1) hq
        (hoff.timePure id _ (by simp [IRCmd.exprs]))
      refine ⟨⟨fun e' he' => ?_, fun h => (h trivial).elim,
        fun y hy => hoff.assigned y (by simpa [assignedNames, Location.assigned] using hy),
        fun _ e' he' => ?_, fun h => (h trivial).elim, hoff.sfOK,
        fun _ _ _ h => (by rcases h with h | h | h | h <;> cases h),
        fun y hy => hoff.oldAssigned y (by simpa [assignedNames, Location.assigned] using hy),
        fun h => (h trivial).elim, fun h => (h trivial).elim, fun h => h.elim⟩,
        hchk _ (checkVar_chk hp hx), .inl ⟨_, rfl, NoLocWrite.setVar _ _ _⟩,
        fun _ _ _ _ h => nomatch h⟩
      all_goals simp only [IRCmd.exprs, Location.exprs, List.nil_append, List.mem_singleton] at he'
      all_goals subst he'
      · exact LocExpr.fvs_off_of_offHeap hqo hqoff
      · exact hqo
    · simp only [List.cons.injEq] at hck
      obtain ⟨rfl, rfl⟩ := hck
      exact ⟨hoff, nofun, .inr (.inr (.inl ⟨_, _, _, _, rfl⟩)), fun _ _ _ _ h => nomatch h⟩
  | readElem x a i t md =>
    obtain ⟨_, m⟩ := t
    have hx : reservedName x.name = false := hoa _ (by simp [assignedNames])
    simp only [checkedCmd, List.cons.injEq] at hck
    obtain ⟨rfl, rfl⟩ := hck
    refine ⟨hoff, hchk _ fun c hc => ?_, .inr (.inr (.inr (.inl ⟨_, _, _, _, _, rfl⟩))),
      fun _ _ _ _ h => nomatch h⟩
    rcases List.mem_append.mp hc with hc | hc
    · exact readCheckOfVar_chk hp hx c hc
    · split at hc
      · cases hc
      · exact checkVar_chk hp hx c hc
  | writeElem a i v t md =>
    obtain ⟨_, m⟩ := t
    simp only [checkedCmd, List.cons.injEq] at hck
    obtain ⟨rfl, rfl⟩ := hck
    exact ⟨hoff, nofun, .inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, _, rfl⟩)))),
      fun _ _ _ _ h => nomatch h⟩
  | arrayLength x a md =>
    have hx : reservedName x.name = false := hoa _ (by simp [assignedNames])
    simp only [checkedCmd, List.cons.injEq] at hck
    obtain ⟨rfl, rfl⟩ := hck
    exact ⟨hoff, hchk _ (checkVar_chk hp hx), .inr (.inr (.inr (.inr (.inr (.inl
      ⟨_, _, _, rfl⟩))))), fun _ _ _ _ h => nomatch h⟩
  | new | call | virtualCall | throw | newArray => exact hk.elim
  | instanceOfComponent => cases hcs
  | snapshot l md =>
    simp only [checkedCmd, List.cons.injEq] at hck
    obtain ⟨rfl, rfl⟩ := hck
    exact ⟨hoff, nofun, .inr (.inr (.inr (.inr (.inr (.inr ⟨_, _, rfl⟩))))),
      fun _ _ _ _ h => nomatch h⟩

/-- A command that ends normally from a state with no exception keeps the state safe. -/
theorem step_safe {Γ : UnorderedProgram} {f : Fac}
    (hm : HeapApiModel (Program.unordered Γ).ctx f) (cfg : CFG Label IBlock) (t : Label)
    (tr : TransferCmd Label CortexExpression) {s s₁ : CState} {c : IRCmd}
    {evs : Trace Core.Expression}
    (h : EvalIRCmd (Program.unordered Γ).ctx s c s₁ evs) (hn : s₁.exn = s.exn)
    (hse : s.exn = none)
    (hs : s.Safe (Program.unordered Γ).ctx f) : s₁.Safe (Program.unordered Γ).ctx f :=
  (trace_safe hm (.step _ _ _ _ _ (stepCmd (cfg := cfg) (t := t) (cs := []) (tr := tr) h hn hse)
    (.refl _)) hs hse).1

/-- A command that ends normally from a state with no exception keeps the fields of the
allocated objects within their constraints. -/
theorem step_constrained {Γ : UnorderedProgram} {f : Fac}
    (hm : HeapApiModel (Program.unordered Γ).ctx f) (hrt : RefTagModel (Program.unordered Γ).ctx f)
    (cfg : CFG Label IBlock) (t : Label) (tr : TransferCmd Label CortexExpression) {s s₁ : CState}
    {c : IRCmd} {evs : Trace Core.Expression}
    (h : EvalIRCmd (Program.unordered Γ).ctx s c s₁ evs) (hn : s₁.exn = s.exn)
    (hse : s.exn = none) (hf : s.env.factory = f)
    (hs : HeapConstrained (Program.unordered Γ).ctx f s.heap) :
    HeapConstrained (Program.unordered Γ).ctx f s₁.heap :=
  trace_constrained hm hrt (.step _ _ _ _ _ (stepCmd (cfg := cfg) (t := t) (cs := []) (tr := tr) h
    hn hse) (.refl _)) hf hs

/-- A command that ends normally from a state with no exception keeps the heap's allocated objects
finitely many. -/
theorem step_finite {Γ : UnorderedProgram} {f : Fac}
    (hm : HeapApiModel (Program.unordered Γ).ctx f)
    (cfg : CFG Label IBlock) (t : Label) (tr : TransferCmd Label CortexExpression) {s s₁ : CState}
    {c : IRCmd} {evs : Trace Core.Expression}
    (h : EvalIRCmd (Program.unordered Γ).ctx s c s₁ evs) (hn : s₁.exn = s.exn)
    (hse : s.exn = none) (hf : s.env.factory = f) (hs : FiniteAlloc f s.heap) :
    FiniteAlloc f s₁.heap :=
  trace_finite hm (.step _ _ _ _ _ (stepCmd (cfg := cfg) (t := t) (cs := []) (tr := tr) h
    hn hse) (.refl _)) hf hs

/-- A store that keeps the types of `σ`, and binds the declared variables that `σ` does not bind
only to values of their types, is typed when `σ` is. -/
theorem TypedStore.keeps {f : Fac} {ann : Core.Expression.Ident → Option LMonoTy} {σ σ' : Store}
    (ht : TypedStore f ann σ) (hk : KeepsTy f σ σ')
    (hn : ∀ y v m, σ y = none → σ' y = some v → ann y = some m → IsOfTy f v m) :
    TypedStore f ann σ' := by
  intro y v m hv hm
  cases hσ : σ y with
  | none => exact hn y v m hσ hv hm
  | some u =>
    obtain ⟨u', hu', hut⟩ := hk y u m hσ (ht y u m hσ hm)
    exact Option.some.inj (hu'.symm.trans hv) ▸ hut

/-- A base command, a field read, a field write or a type test keeps the types of the store, and
binds a variable it did not bind only by an `init`, to a value of the `init`'s type. -/
theorem local_writes {Γ : UnorderedProgram} {c : IRCmd} {s s₁ : CState}
    {evs : Trace Core.Expression}
    (hoff : CmdOff Γ c) (h : EvalIRCmd (Program.unordered Γ).ctx s c s₁ evs)
    (hl : (∃ b, c = .cmd b ∧ NoLocWrite b) ∨ (∃ e r w md, c = .writeField e r w md) ∨
      (∃ x e t md, c = .instanceOf x e t md) ∨
      (∃ x a i t md, c = .readElem x a i t md) ∨ (∃ a i v t md, c = .writeElem a i v t md) ∨
      (∃ x a md, c = .arrayLength x a md) ∨ ∃ l md, c = .snapshot l md) :
    KeepsTy s.env.factory s.env.store s₁.env.store ∧
      ∀ y v, s.env.store y = none → s₁.env.store y = some v → ∃ t e md,
        c = .cmd (.init y t e md) ∧
        HasVal.valueOfTy (P := Core.Expression) s.env.factory v
          (eraseTy (Program.unordered Γ).ctx t) := by
  have hupd : ∀ (σ' : Store) x v, UpdateState Core.Expression s.env.store x v σ' →
      ∀ y u, s.env.store y = none → σ' y = some u → False := by
    intro σ' x v hu y u hnone hy
    cases hu with
    | update hold _ hrest =>
    by_cases hyx : x = y
    · subst hyx; rw [hnone] at hold; cases hold
    · rw [hrest y hyx, hnone] at hy; cases hy
  rcases hl with ⟨b, rfl, -⟩ | ⟨e, r, w, md, rfl⟩ | ⟨x, e, t, md, rfl⟩ |
    ⟨x, a, i, t, md, rfl⟩ | ⟨a, i, v, t, md, rfl⟩ | ⟨x, a, md, rfl⟩ | ⟨l, md, rfl⟩
  · cases h with
    | check =>
      exact ⟨KeepsTy.refl _ _, fun y u hnone hy => absurd hy (by rw [hnone]; exact nofun)⟩
    | setLoc _ hl =>
      have hst : s₁.env.store = s.env.store := by
        rcases EvalCLoc.state_eq hl with h | ⟨_, h⟩ <;> rw [h]
      rw [hst]
      exact ⟨KeepsTy.refl _ _, fun y v hnone hy => absurd hy (by rw [hnone]; exact nofun)⟩
    | baseHeap _ _ hev _ _ =>
    have hxh : ∀ x : Core.Expression.Ident, x.name ∈ assignedNames (IRCmd.cmd b) →
        x ≠ heapIdent :=
      fun x hxa hxe => hoff.assigned x.name hxa (by rw [hxe, heapIdent_eq]; exact pfx_heapVar)
    refine ⟨keepsTy_unview fun y u t hy ht => evalCmdE_keepsTy hev hy ht,
      fun y u hnone hy => ?_⟩
    simp only at hy
    cases b with
      | init x t e md =>
        simp only [eraseCmd] at hev
        obtain ⟨v, hi, hty⟩ := evalCmdE_init hev
        obtain ⟨hs, hrest⟩ := written_only (.inl (initState_unview (hxh x (by simp [assignedNames])) hi))
        by_cases hyx : y = x
        · subst hyx
          exact ⟨t, e, md, rfl, Option.some.inj (hs.symm.trans hy) ▸ hty⟩
        · rw [hrest y hyx, hnone] at hy
          cases hy
      | set x e md =>
        cases x with
        | var x =>
          simp only [eraseCmd] at hev
          obtain ⟨v, hu, -⟩ := evalCmdE_set hev
          have hxa : x.name ∈ assignedNames (IRCmd.cmd (.set (.var x) e md)) := by
            simp [assignedNames, Location.assigned]
          exact (hupd _ _ _ (updateState_unview (hxh x hxa) hu) y u hnone hy).elim
        | _ =>
          simp only [eraseCmd] at hev
          cases hev <;> exact absurd hy (by rw [CState.unview_view, hnone]; exact nofun)
      | _ =>
        simp only [eraseCmd] at hev
        cases hev <;> exact absurd hy (by rw [CState.unview_view, hnone]; exact nofun)
    | baseState hbs _ =>
    obtain ⟨_, hb, rfl⟩ := evalCState_iff.1 hbs
    refine ⟨fun y u t hy ht => evalCmdE_keepsTy hb hy ht, fun y u hnone hy => ?_⟩
    simp only at hy
    cases b with
    | init x t e md =>
      simp only [eraseCmd] at hb
      obtain ⟨v, hi, hty⟩ := evalCmdE_init hb
      obtain ⟨hs, hrest⟩ := written_only (.inl hi)
      by_cases hyx : y = x
      · subst hyx
        exact ⟨t, e, md, rfl, Option.some.inj (hs.symm.trans hy) ▸ hty⟩
      · rw [hrest y hyx, hnone] at hy
        cases hy
    | set x e md =>
      cases x with
      | var x =>
        simp only [eraseCmd] at hb
        obtain ⟨v, hu, -⟩ := evalCmdE_set hb
        exact (hupd _ _ _ hu y u hnone hy).elim
      | _ =>
        simp only [eraseCmd] at hb
        cases hb <;> exact absurd hy (by rw [hnone]; exact nofun)
    | _ =>
      simp only [eraseCmd] at hb
      cases hb <;> exact absurd hy (by rw [hnone]; exact nofun)
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, rfl, -⟩ := EvalIRCmd.writeField_inv h
    exact ⟨KeepsTy.refl _ _, fun y u hnone hy => absurd hy (by rw [hnone]; exact nofun)⟩
  · cases h with
    | instanceOf _ _ _ hst hu =>
    exact ⟨updateState_keepsTy hu hst, fun y u hnone hy => (hupd _ _ _ hu y u hnone hy).elim⟩
  · cases h with
    | readElem _ _ _ _ _ _ _ hst hu =>
    exact ⟨updateState_keepsTy hu hst, fun y u hnone hy => (hupd _ _ _ hu y u hnone hy).elim⟩
  · cases h with
    | writeElem =>
      exact ⟨KeepsTy.refl _ _, fun y u hnone hy => absurd hy (by rw [hnone]; exact nofun)⟩
  · cases h with
    | arrayLength _ _ _ hst hu =>
    exact ⟨updateState_keepsTy hu hst, fun y u hnone hy => (hupd _ _ _ hu y u hnone hy).elim⟩
  · cases h
    exact ⟨KeepsTy.refl _ _, fun y u hnone hy => absurd hy (by rw [hnone]; exact nofun)⟩

/-- A value of the erased type of a declaration whose erasure is the monotype `m` is a value of
`m`. -/
theorem valueOfTy_mono {Γ : UnorderedProgram} {f : Fac} {v : SemValue} {t : LTy} {m : LMonoTy}
    (hv : HasVal.valueOfTy (P := Core.Expression) f v (eraseTy (Program.unordered Γ).ctx t))
    (hm : (eraseTy (Program.unordered Γ).ctx t).toMonoType? = some m) : IsOfTy f v m := by
  revert hv hm
  generalize eraseTy (Program.unordered Γ).ctx t = et
  intro hv hm
  match et, hm with
  | .forAll [] m', hm => cases hm; exact hv

/-- A command of the input that stays in its block, the head `c` of the checked command `c₀`
followed by the checks `tail`, is simulated by the head `pre` of the checked lowering of `c₀`
from a related state; after the input's checks, the output's `post` runs from the state the
output reached and keeps it. -/
theorem local_step {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') (hp : PredOff Γ)
    {f : Fac} (hwf : WellFormedSemanticEval (P := Core.Expression) f)
    (hm : HeapApiModel (Program.unordered Γ).ctx f) (hrt : RefTagModel (Program.unordered Γ).ctx f)
    (cfg : CFG Label IBlock) (t : Label) (tr : TransferCmd Label CortexExpression)
    {vars vars' : List (String × String)} (hv : VarsAgree vars' vars)
    {ts : List (String × LMonoTy)} (hpfx : ∀ p ∈ ts, pfx.isPrefixOf p.1)
    {rv : List (String × LMonoTy)}
    {c₀ c : IRCmd} {tail cs : List IRCmd} (hk : LocalCmd c₀) (hoff : CmdOff Γ c₀)
    (hcs : lowerCmd Γ rv c₀ = .ok cs) (htc : ∀ p ∈ temps Γ c₀, p ∈ ts)
    (hck : checkedCmd (Program.unordered Γ).ctx vars c₀ = c :: tail)
    (hinit : ∀ x t e md, c₀ = .cmd (.init x t e md) → ∀ m, rv.lookup x.name = some m →
      safeMono? Γ t = some m)
    {ann : Core.Expression.Ident → Option LMonoTy}
    (hinitTy : ∀ x t e md, c₀ = .cmd (.init x t e md) → ∀ m, ann x = some m →
      (eraseTy (Program.unordered Γ).ctx t).toMonoType? = some m)
    {s s₁ s' : CState} {evs : Trace Core.Expression}
    (h : EvalIRCmd (Program.unordered Γ).ctx s c s₁ evs) (hse : s.exn = none)
    (hs : SRel Γ f ann ts rv s s') :
    s₁.exn = s.exn ∧ (∀ c' ∈ tail, ChkCmd Γ c') ∧ ∃ pre post s₁' evs',
      cs.flatMap (checkedCmd (Program.unordered Γ').ctx vars') = pre ++ tail ++ post ∧
      RunsNormally (Program.unordered Γ').ctx s' pre s₁' evs' ∧
      HTrace evs evs' ∧ SRel Γ f ann ts rv s₁ s₁' ∧
      PostOK Γ' post s₁' := by
  obtain ⟨hcoff, htail, hform, hinit'⟩ :=
    checked_local hp (run_constraintsClosed hrun) hk hoff hcs hck
  obtain ⟨hf, hss, hcl⟩ := hs.safe
  subst hf
  obtain ⟨ho, pre, post, s₁', evs', evp, hl, hr, ht, hs₁, hrp, htp⟩ :=
    lowered_simulates hrun hv hpfx hk hoff hcoff hcs hck htc h hwf.var
      hm hs.refs hs.heapTy hcl hss (hs.noHeap _ pfx_heapVar) hs.rel
  obtain ⟨hf₁, hh₁, hr₁, hn₁⟩ := local_facts h hform hcoff
    (fun x t e md he hx => hinit x t e md ((hinit' x t e md he).trans he) hx)
    hs.heapTy hs.refs hs.noHeap
  have hsafe₁ := step_safe hm cfg t tr h ho hse hs.safe
  obtain ⟨hk, hnew⟩ := local_writes hcoff h hform
  have hty₁ : TypedStore s.env.factory ann s₁.env.store :=
    TypedStore.keeps hs.typed hk fun y v m hnone hv hm => by
      obtain ⟨t, e, md, hc, hvt⟩ := hnew y v hnone hv
      exact valueOfTy_mono hvt (hinitTy y t e md ((hinit' y t e md hc).trans hc) m hm)
  refine ⟨ho, htail, pre, post, s₁', evs', hl, hr, ht, ⟨hs₁, hsafe₁, ?_, ?_, ?_, hn₁,
    step_constrained hm hrt cfg t tr h ho hse rfl hs.constrained,
    step_finite hm cfg t tr h ho hse rfl hs.finite⟩, evp, ?_,
    htp⟩
  · rw [← hf₁]; exact hsafe₁.1 ▸ hh₁
  · rw [← hf₁]; exact hsafe₁.1 ▸ hr₁
  · rw [← hf₁]; exact hsafe₁.1 ▸ hty₁
  · exact hrp

/-- A field write of the input, after its checks, is simulated by the write of its lowering onto
`$heap` (`writeSet`), with its checks, from a related state, to a related state. -/
theorem write_step {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {f : Fac}
    (hwf : WellFormedSemanticEval (P := Core.Expression) f)
    (hm : HeapApiModel (Program.unordered Γ).ctx f) (cfg : CFG Label IBlock) (t : Label)
    (tr : TransferCmd Label CortexExpression) (vars' : List (String × String))
    {ts : List (String × LMonoTy)} {rv : List (String × LMonoTy)} {o e : Expr} {r : FieldRef}
    {md : MD} {d : FieldDecl} (hoff : CmdOff Γ (.writeField o r e md))
    (hd : Γ.findField? r = some d) {ann : Core.Expression.Ident → Option LMonoTy}
    {s s₁ s' : CState} {evs : Trace Core.Expression}
    (h : EvalIRCmd (Program.unordered Γ).ctx s (.writeField o r e md) s₁ evs)
    (hse : s.exn = none) (hs : SRel Γ f ann ts rv s s') :
    s₁.exn = s.exn ∧ ∃ s₁' evs', RunsNormally (Program.unordered Γ').ctx s'
        (checkedCmd (Program.unordered Γ').ctx vars' (writeSet Γ r d o e md)) s₁' evs' ∧
      HTrace evs evs' ∧ SRel Γ f ann ts rv s₁ s₁' := by
  obtain ⟨hf, -, -⟩ := hs.safe
  subst hf
  obtain ⟨⟨σ', f'⟩, hp, e'⟩ := s'
  obtain rfl : f' = s.env.factory := hs.rel.factory
  obtain rfl : e' = s.exn := hs.rel.exn
  obtain ⟨ho, s₁', evs', hr, ht, hs₁⟩ := writeField_case hrun hoff hd h hwf.var hm hs.rel
  have hsafe₁ := step_safe hm cfg t tr h ho hse hs.safe
  obtain ⟨_, _, d', _, -, ha, -, -, hd', hty, hwr, hcc, rfl, -⟩ := EvalIRCmd.writeField_inv h
  have hva := allocated_isRef ha
  exact ⟨rfl, s₁', evs', hr, ht, hs₁, hsafe₁, write_isHeap hwr, hs.refs, hs.typed, hs.noHeap,
    heapConstrained_write hm hd' hs.heapTy hva.1 hty hwr hcc hs.constrained,
    hs.finite.of_sub fun o ho ha' => (hm.writeKeepsAllocated _ _ (findField?_mem hd') _ _ _ _ o
      hs.heapTy hva.1 hty ho hwr).symm.trans ha'⟩

/-- An allocation of the input, after its checks, is simulated by its lowering without them, with
its checks, from a related state, to a related state, when its initializers read neither the
variable it writes nor a name with the prefix `$heap`. -/
theorem new_step {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {f : Fac}
    (hwf : WellFormedSemanticEval (P := Core.Expression) f)
    (hm : HeapApiModel (Program.unordered Γ).ctx f) (cfg : CFG Label IBlock) (t : Label)
    (tr : TransferCmd Label CortexExpression) (vars' : List (String × String))
    {ts : List (String × LMonoTy)} (hpfx : ∀ p ∈ ts, pfx.isPrefixOf p.1)
    {rv : List (String × LMonoTy)}
    {x : Core.Expression.Ident} {c : TypeName} {inits : List (FieldRef × Expr)}
    {md : MD} {cs : List IRCmd}
    (hcs : lowerCmd Γ rv (.new x c inits md) = .ok ((newChecks Γ c inits md).map .cmd ++ cs))
    (hx : ¬ pfx.isPrefixOf x.name)
    (hinit : ∀ rd ∈ newFields Γ c, ∀ e, inits.lookup rd.1 = some e →
      ∀ y ty, (y, ty) ∈ (eraseExpr Γ e).freeVars → ¬ pfx.isPrefixOf y.name ∧ y ≠ x)
    {ann : Core.Expression.Ident → Option LMonoTy}
    {s s₁ s' : CState} {evs : Trace Core.Expression}
    (h : EvalIRCmd (Program.unordered Γ).ctx s (.new x c inits md) s₁ evs)
    (hse : s.exn = none) (hs : SRel Γ f ann ts rv s s') :
    s₁.exn = s.exn ∧ ∃ s₁' evs', RunsNormally (Program.unordered Γ').ctx s'
        (cs.flatMap (checkedCmd (Program.unordered Γ').ctx vars')) s₁' evs' ∧
      HTrace evs evs' ∧ SRel Γ f ann ts rv s₁ s₁' := by
  obtain ⟨hf, hss, hcl⟩ := hs.safe
  subst hf
  cases h with
  | @new _ _ _ _ _ cd v h₁ h₂ σin hcd hn hnw hst hu hov =>
  have h' := EvalIRCmd.new (Γ := (Program.unordered Γ).ctx) (md := md) hcd hn hnw hst hu hov
  obtain ⟨s₁', evs', hr, ht, hs₁⟩ := new_simulates hrun vars' hpfx h' hcs hx hinit
    hwf hm hcl hs.constrained hs.finite hss hs.rel
  have hsafe₁ := step_safe hm cfg t tr h' rfl hse hs.safe
  have hal := allocated_typed hn.2.1
  have hnb : ∀ (y : Core.Expression.Ident) v, s.env.store y = none → σin y = some v → False := by
    intro y v hnone hv
    cases hu with
    | update hold _ hrest =>
    by_cases hyx : x = y
    · subst hyx; rw [hnone] at hold; cases hold
    · rw [hrest y hyx, hnone] at hv; cases hv
  refine ⟨rfl, s₁', evs', hr, ht, hs₁, hsafe₁, (newWrites_alloc hm hal.2 hal.1 hnw).1,
    RefsHold.keeps hs.refs (updateState_keepsTy hu hst) fun y _ _ hnone v hv => ?_,
    TypedStore.keeps hs.typed (updateState_keepsTy hu hst) fun y v _ hnone hv _ =>
      (hnb y v hnone hv).elim, fun y hy => ?_, heapConstrained_new hm hn hnw hov hs.constrained,
    (finiteAlloc_newObj hs.finite hn).of_sub fun o ho ha' =>
      ((newWrites_alloc hm hal.2 hal.1 hnw).2 o ho).1 ha'⟩
  · cases hu with
    | update hold _ hrest =>
    by_cases hyx : ident y = x
    · subst hyx; rw [hnone] at hold; cases hold
    · exact absurd ((hrest _ (Ne.symm hyx)).symm.trans hv) (by rw [hnone]; exact nofun)
  · cases hu with
    | update _ _ hrest =>
    exact (hrest y fun e => hx (e ▸ hy)).trans (hs.noHeap y hy)

/-- An allocation of an array of the input, in a state related to the output's, ends normally,
and its lowering runs from the output's state to a related one. -/
theorem newArray_step {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {f : Fac}
    (hwf : WellFormedSemanticEval (P := Core.Expression) f)
    (hm : HeapApiModel (Program.unordered Γ).ctx f) (hrt : RefTagModel (Program.unordered Γ).ctx f)
    (cfg : CFG Label IBlock) (t : Label)
    (tr : DetTransferCmd Label CortexExpression) (vars' : List (String × String))
    {ts : List (String × LMonoTy)} (hpfx : ∀ p ∈ ts, pfx.isPrefixOf p.1)
    (hlt : (lenVar, .int) ∈ ts) {rv : List (String × LMonoTy)}
    {x : Core.Expression.Ident} {ety : Core.Expression.Ty} {n : Expr} {md : MD}
    {cs : List IRCmd} (hcs : lowerCmd Γ rv (.newArray x ety n md) = .ok cs)
    (hx : ¬ pfx.isPrefixOf x.name) (hxo : Core.CoreIdent.oldStr.isPrefixOf x.name = false)
    (hno : ExprOffHeap (eraseExpr Γ n))
    {ann : Core.Expression.Ident → Option LMonoTy}
    {s s₁ s' : CState} {evs : Trace Core.Expression}
    (h : EvalIRCmd (Program.unordered Γ).ctx s (.newArray x ety n md) s₁ evs)
    (hse : s.exn = none) (hs : SRel Γ f ann ts rv s s') :
    s₁.exn = s.exn ∧ ∃ s₁' evs', RunsNormally (Program.unordered Γ').ctx s'
        (cs.flatMap (checkedCmd (Program.unordered Γ').ctx vars')) s₁' evs' ∧
      HTrace evs evs' ∧ SRel Γ f ann ts rv s₁ s₁' := by
  obtain ⟨hf, hss, hcl⟩ := hs.safe
  subst hf
  cases h with
  | @newArray _ _ _ _ _ ty nv v h₂ σin hty hat hinh hlen hnti hna hst hu =>
  have he := EvalIRCmd.newArray (Γ := (Program.unordered Γ).ctx) (md := md) hty hat hinh hlen hnti
    hna hst hu
  obtain ⟨s₁', evs', hr, ht, hs₁⟩ := newArray_simulates hrun vars' hlt hpfx he hcs hx hxo hno
    hwf hm hrt hs.constrained hs.finite hss hs.rel
  have hsafe₁ := step_safe hm cfg t tr he rfl hse hs.safe
  have hal := allocated_typed hna.2.1
  have hnb : ∀ (y : Core.Expression.Ident) v, s.env.store y = none → σin y = some v → False := by
    intro y v hnone hv
    cases hu with
    | update hold _ hrest =>
    by_cases hyx : x = y
    · subst hyx; rw [hnone] at hold; cases hold
    · rw [hrest y hyx, hnone] at hv; cases hv
  refine ⟨rfl, s₁', evs', hr, ht, hs₁, hsafe₁, hal.1,
    RefsHold.keeps hs.refs (updateState_keepsTy hu hst) fun y _ _ hnone v hv => ?_,
    TypedStore.keeps hs.typed (updateState_keepsTy hu hst) fun y v _ hnone hv _ =>
      (hnb y v hnone hv).elim, fun y hy => ?_,
    heapConstrained_newArr hm hrt hat hna hs.constrained, finiteAlloc_newArr hs.finite hna⟩
  · cases hu with
    | update hold _ hrest =>
    by_cases hyx : ident y = x
    · subst hyx; rw [hnone] at hold; cases hold
    · exact absurd ((hrest _ (Ne.symm hyx)).symm.trans hv) (by rw [hnone]; exact nofun)
  · cases hu with
    | update _ _ hrest =>
    exact (hrest y fun e => hx (e ▸ hy)).trans (hs.noHeap y hy)

end -- public section

end Cortex.HeapExplicit
