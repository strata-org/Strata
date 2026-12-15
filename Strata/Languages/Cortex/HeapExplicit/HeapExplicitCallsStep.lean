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
    (hn : s.env.store (ident heapVar) = none) (hh : s'.env.store (ident heapVar) = some s.heap) :
    s₁.exn = s.exn ∧ s₁ = s ∧ ∃ evs', EvalIRCmd (Program.unordered Γ').ctx s' c s' evs' ∧
      HTrace evs evs' := by
  obtain ⟨l, e, md, hce, he⟩ := hc
  obtain ⟨-, -, hee⟩ := ctx_erase hrun
  have he' : ExprHeapRead (eraseExpr (Program.unordered Γ).ctx e) := by
    rwa [show eraseExpr (Program.unordered Γ).ctx = eraseExpr Γ by
      funext e; unfold eraseExpr; rw [ctx_eraseMono]]
  have hev : Core.Expression.eval s'.env.factory s'.env.store
      (eraseExpr (Program.unordered Γ).ctx e) = Core.Expression.eval s.env.factory
        (heapStore s.env.store s.heap) (eraseExpr (Program.unordered Γ).ctx e) := by
    rw [hf]
    refine LExpr.denoteEval_congr (T := Core.CoreLParams) (M := s.env.factory) _ fun x ty hx => ?_
    rcases he' x ty hx with hx' | rfl
    · have hne : x.name ≠ readHeapVar := fun hn => hx' (hn ▸ pfx_isPrefixOf "")
      simp only [heapStore, hσ x hx', hne, ite_false, Option.or_none]
    · simp only [heapStore, hn, hh, Option.none_or]; rfl
  have hev₀ : (∀ x ∈ HasFvars.getFvars (P := Core.Expression) e, ¬ x.name = readHeapVar) →
      Core.Expression.eval s'.env.factory s'.env.store (eraseExpr (Program.unordered Γ).ctx e) =
        Core.Expression.eval s.env.factory s.env.store (eraseExpr (Program.unordered Γ).ctx e) := by
    intro hno
    rw [hf]
    refine LExpr.denoteEval_congr (T := Core.CoreLParams) (M := s.env.factory) _ fun x ty hx => ?_
    rcases he' x ty hx with hx' | rfl
    · exact hσ x hx'
    · simp only [eraseExpr, LExpr.freeVars_replaceUserProvidedType, List.mem_map,
        Prod.mk.injEq] at hx
      obtain ⟨⟨y, ty'⟩, hy, hyx, -⟩ := hx
      refine (hno y ?_ (by simp only at hyx; rw [hyx]; rfl)).elim
      simp only [HasFvars.getFvars, Lambda.getVars_eq_freeVars_idents, List.mem_map]
      exact ⟨(y, ty'), hy, rfl⟩
  rcases hce with rfl | rfl <;> cases h with
  | baseState hbs _ hr =>
    obtain ⟨_, hb, rfl⟩ := evalCState_iff.1 hbs
    simp only [eraseCmd, mapBaseCmd] at hb
    cases hb
    refine ⟨rfl, rfl, _, check_runs _ hh (by
      simp only [eraseCmd, mapBaseCmd, hee]
      first | exact .eval_assert | exact .eval_assume), ?_⟩
    exact .keep ⟨rfl, rfl, trivial, hf, rfl, hev₀ (by simpa [Imperative.Cmd.readsHeap] using hr)⟩
      .nil
  | check _ hb =>
    simp only [eraseCmd, mapBaseCmd] at hb
    cases hb
    refine ⟨rfl, rfl, _, check_runs _ hh (by
      simp only [eraseCmd, mapBaseCmd, hee]
      first | exact .eval_assert | exact .eval_assume), ?_⟩
    exact .keep ⟨rfl, rfl, trivial, hf, rfl, hev⟩ .nil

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
    {e : ExprOrNondet Core.Expression} {md : MD} {evs : Trace Core.Expression}
    (h : EvalCmdE Core.Expression f σ (.init x t e md) σ' evs) :
    ∃ v, InitState Core.Expression σ x v σ' ∧ HasVal.valueOfTy (P := Core.Expression) f v t := by
  cases h with
  | eval_init _ hi hty _ => exact ⟨_, hi, hty⟩
  | eval_init_unconstrained hi hty _ => exact ⟨_, hi, hty⟩

/-- A `set` updates its variable to a value of the type of the value it holds. -/
theorem evalCmdE_set {f : Fac} {σ σ' : Store} {x : Core.Expression.Ident}
    {e : ExprOrNondet Core.Expression} {md : MD} {evs : Trace Core.Expression}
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

/-- The facts of `SRel` that a command of a block keeps, but `StateRel` and safety: a base
command, a field read, a field write or a type test that names no variable with the prefix
`$heap`, and that declares a variable of `rv` only at a type that erases to the type `rv` gives
it, keeps the heap a heap, the variables of `rv` at the types `rv` gives them, the store free of
the heap's names, and the factory. -/
theorem local_facts {Γ : UnorderedProgram} {rv : List (String × LMonoTy)} {c : IRCmd}
    {s s₁ : CState}
    {evs : Trace Core.Expression} (h : EvalIRCmd (Program.unordered Γ).ctx s c s₁ evs)
    (hl : (∃ b, c = .cmd b) ∨ (∃ x e r md, c = .readField x e r md) ∨
      (∃ e r w md, c = .writeField e r w md) ∨ (∃ x e t md, c = .instanceOf x e t md) ∨
      (∃ x a i t md, c = .readElem x a i t md) ∨ (∃ a i v t md, c = .writeElem a i v t md) ∨
      ∃ x a md, c = .arrayLength x a md)
    (hoff : CmdOff Γ c)
    (hinit : ∀ x t e md, c = .cmd (.init x t e md) → ∀ m, rv.lookup x.name = some m →
      safeMono? Γ t = some m)
    (hh : IsOfTy s.env.factory s.heap heapTy) (hr : RefsHold s.env.factory rv s.env.store)
    (hn : ∀ y : Core.Expression.Ident, pfx.isPrefixOf y.name → s.env.store y = none) :
    s₁.env.factory = s.env.factory ∧ IsOfTy s.env.factory s₁.heap heapTy ∧
      RefsHold s.env.factory rv s₁.env.store ∧
      ∀ y : Core.Expression.Ident, pfx.isPrefixOf y.name → s₁.env.store y = none := by
  have hx : ∀ x, x.name ∈ assignedNames c → ∀ y : Core.Expression.Ident, pfx.isPrefixOf y.name →
      y ≠ x := fun x hx y hy e => hoff.2 _ hx (e ▸ hy)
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
  rcases hl with ⟨b, rfl⟩ | ⟨x, e, r, md, rfl⟩ | ⟨e, r, w, md, rfl⟩ | ⟨x, e, t, md, rfl⟩ |
    ⟨x, a, i, t, md, rfl⟩ | ⟨a, i, v, t, md, rfl⟩ | ⟨x, a, md, rfl⟩
  · cases h with
    | check => exact ⟨rfl, hh, hr, hn⟩
    | baseState hbs _ _ =>
    obtain ⟨_, hb, rfl⟩ := evalCState_iff.1 hbs
    have hk : KeepsTy s.env.factory s.env.store _ := fun y u t hy ht => evalCmdE_keepsTy hb hy ht
    cases b with
    | init x t e md =>
      simp only [eraseCmd, mapBaseCmd] at hb
      obtain ⟨v, hi, hty⟩ := evalCmdE_init hb
      refine ⟨rfl, hh, hw _ x v (by simp [assignedNames]) (.inl hi) hk fun _ m hxr => ?_⟩
      obtain ⟨hm, -⟩ := safeMono?_some (hinit _ t _ md rfl m hxr)
      rw [show eraseTy (Program.unordered Γ).ctx t = eraseTy Γ t by
        cases t; simp only [eraseTy, ctx_eraseMono], hm] at hty
      exact hty
    | set x e md =>
      simp only [eraseCmd, mapBaseCmd] at hb
      obtain ⟨v, hu, -⟩ := evalCmdE_set hb
      refine ⟨rfl, hh, hw _ x v (by simp [assignedNames]) (.inr hu) hk fun hnone _ _ => ?_⟩
      cases hu with
      | update hold _ _ => rw [hnone] at hold; cases hold
    | _ =>
      simp only [eraseCmd, mapBaseCmd] at hb
      cases hb <;> exact ⟨rfl, hh, hr, hn⟩
  · cases h with
    | readField _ _ _ _ hst hu =>
    refine ⟨rfl, hh, hw _ x _ (by simp [assignedNames]) (.inr hu) (updateState_keepsTy hu hst)
      fun hnone _ _ => ?_⟩
    cases hu with
    | update hold _ _ => rw [hnone] at hold; cases hold
  · cases h with
    | writeField _ _ _ _ _ _ hwr => exact ⟨rfl, write_isHeap hwr, hr, hn⟩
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

/-- A variable without the prefix `$heap` names no such variable once erased. -/
theorem fvar_off {Γ : UnorderedProgram} {x : Core.Expression.Ident} (hx : ¬ pfx.isPrefixOf x.name) :
    ExprOffHeap (eraseExpr Γ (mkFvar x.name)) := by
  intro y ty hy
  simp only [eraseExpr, mkFvar, LExpr.replaceUserProvidedType, LExpr.freeVars, List.mem_singleton,
    Prod.mk.injEq] at hy
  rw [hy.1]; exact hx

/-- The check of the constrained type of a variable without the prefix `$heap` names no such
variable. -/
theorem checkVar_chk {Γ : UnorderedProgram} (hp : PredOff Γ) {vars : List (String × String)}
    {assert : Bool} {x : Core.Expression.Ident} {md : MD} (hx : ¬ pfx.isPrefixOf x.name) :
    ∀ c ∈ checkVar (Program.unordered Γ).ctx vars assert x md, ChkCmd Γ (.cmd c) := by
  intro c hc
  simp only [checkVar] at hc
  split at hc
  · exact checkOf_chk hp (fvar_off hx) c hc
  · cases hc

/-- The checked form of a command of a block that stays in it, whose head the relation runs, is a
command of a base command, a field read, a field write or a type test, naming no variable with
the prefix `$heap`, followed by checks. The relation has no step for the `opaque` command, so this
says nothing about one. -/
theorem checked_local {Γ : UnorderedProgram} (hp : PredOff Γ) {vars : List (String × String)}
    {rv : List (String × LMonoTy)} {c₀ c : IRCmd} {tail cs : List IRCmd} (hk : LocalCmd c₀)
    (hoff : CmdOff Γ c₀) (hcs : lowerCmd Γ rv c₀ = .ok cs)
    (hck : checkedCmd (Program.unordered Γ).ctx vars c₀ = c :: tail)
    {s s₁ : CState} {evs : Trace Core.Expression}
    (h : EvalIRCmd (Program.unordered Γ).ctx s c s₁ evs) :
    CmdOff Γ c ∧ (∀ c' ∈ tail, ChkCmd Γ c') ∧
      ((∃ b, c = .cmd b) ∨ (∃ x e r md, c = .readField x e r md) ∨
        (∃ e r w md, c = .writeField e r w md) ∨ (∃ x e t md, c = .instanceOf x e t md) ∨
      (∃ x a i t md, c = .readElem x a i t md) ∨ (∃ a i v t md, c = .writeElem a i v t md) ∨
      ∃ x a md, c = .arrayLength x a md) ∧
      ∀ x t e md, c = .cmd (.init x t e md) → c₀ = c := by
  have hchk : ∀ (l : List (Cmd Core.Expression)), (∀ c ∈ l, ChkCmd Γ (.cmd c)) →
      ∀ c' ∈ l.map IRCmd.cmd, ChkCmd Γ c' := fun l hl c' hc' => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'; exact hl c hc
  obtain ⟨hoe, hoa⟩ := hoff
  cases c₀ with
  | cmd b =>
    cases b with
    | init x t e md =>
      have hx : ¬ pfx.isPrefixOf x.name := hoa _ (by simp [assignedNames])
      cases e <;> simp only [checkedCmd, checkedBaseCmd, List.map_cons, List.cons.injEq] at hck <;>
        obtain ⟨rfl, rfl⟩ := hck <;>
        exact ⟨⟨hoe, hoa⟩, hchk _ (checkVar_chk hp hx), .inl ⟨_, rfl⟩, fun _ _ _ _ _ => rfl⟩
    | set x e md =>
      have hx : ¬ pfx.isPrefixOf x.name := hoa _ (by simp [assignedNames])
      cases e <;> simp only [checkedCmd, checkedBaseCmd, List.map_cons, List.cons.injEq] at hck <;>
        obtain ⟨rfl, rfl⟩ := hck <;>
        exact ⟨⟨hoe, hoa⟩, hchk _ (checkVar_chk hp hx), .inl ⟨_, rfl⟩, fun _ _ _ _ h => nomatch h⟩
    | _ =>
      simp only [checkedCmd, checkedBaseCmd, List.map_cons, List.map_nil, List.cons.injEq] at hck
      obtain ⟨rfl, rfl⟩ := hck
      exact ⟨⟨hoe, hoa⟩, nofun, .inl ⟨_, rfl⟩, fun _ _ _ _ h => nomatch h⟩
  | cast x t e m md =>
    have hx : ¬ pfx.isPrefixOf x.name := hoa _ (by simp [assignedNames])
    simp only [checkedCmd, List.cons.injEq] at hck
    obtain ⟨rfl, rfl⟩ := hck
    refine ⟨⟨fun e' he' => hoe e' (by simpa [IRCmd.exprs] using he'), fun y hy => hoa y
      (by simpa [assignedNames] using hy)⟩, hchk _ fun c hc => ?_, .inl ⟨_, rfl⟩,
      fun _ _ _ _ h => nomatch h⟩
    rcases List.mem_append.mp hc with hc | hc
    · exact checkOf_chk hp (fvar_off hx) c hc
    · split at hc
      · cases hc
      · exact checkVar_chk hp hx c hc
  | instanceOf x o t md =>
    have hx : ¬ pfx.isPrefixOf x.name := hoa _ (by simp [assignedNames])
    simp only [checkedCmd] at hck
    split at hck
    · rename_i q hq
      simp only [List.cons.injEq] at hck
      obtain ⟨rfl, rfl⟩ := hck
      refine ⟨⟨fun e' he' => ?_, fun y hy => hoa y (by simpa [assignedNames] using hy)⟩,
        hchk _ (checkVar_chk hp hx), .inl ⟨_, rfl⟩, fun _ _ _ _ h => nomatch h⟩
      simp only [IRCmd.exprs, List.mem_singleton] at he'
      subst he'
      obtain ⟨n, -, hq⟩ := Option.bind_eq_some_iff.mp hq
      exact hp.2 n o false _ hq (hoe o (by simp [IRCmd.exprs]))
    · simp only [List.cons.injEq] at hck
      obtain ⟨rfl, rfl⟩ := hck
      exact ⟨⟨hoe, hoa⟩, nofun, .inr (.inr (.inr (.inl ⟨_, _, _, _, rfl⟩))),
        fun _ _ _ _ h => nomatch h⟩
  | readField x o r md =>
    have hx : ¬ pfx.isPrefixOf x.name := hoa _ (by simp [assignedNames])
    simp only [checkedCmd] at hck
    split at hck
    · simp only [List.cons.injEq] at hck
      obtain ⟨rfl, rfl⟩ := hck
      refine ⟨⟨hoe, hoa⟩, hchk _ fun c hc => ?_, .inr (.inl ⟨_, _, _, _, rfl⟩),
        fun _ _ _ _ h => nomatch h⟩
      rcases List.mem_append.mp hc with hc | hc
      · exact checkOf_chk hp (fvar_off hx) c hc
      · split at hc
        · cases hc
        · exact checkVar_chk hp hx c hc
    · simp only [List.cons.injEq] at hck
      obtain ⟨rfl, rfl⟩ := hck
      exact ⟨⟨hoe, hoa⟩, nofun, .inr (.inl ⟨_, _, _, _, rfl⟩), fun _ _ _ _ h => nomatch h⟩
  | readElem x a i t md =>
    obtain ⟨_, m⟩ := t
    have hx : ¬ pfx.isPrefixOf x.name := hoa _ (by simp [assignedNames])
    simp only [checkedCmd, List.cons.injEq] at hck
    obtain ⟨rfl, rfl⟩ := hck
    refine ⟨⟨hoe, hoa⟩, hchk _ fun c hc => ?_, .inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, _, rfl⟩)))),
      fun _ _ _ _ h => nomatch h⟩
    rcases List.mem_append.mp hc with hc | hc
    · exact checkOf_chk hp (fvar_off hx) c hc
    · split at hc
      · cases hc
      · exact checkVar_chk hp hx c hc
  | writeElem a i v t md =>
    obtain ⟨_, m⟩ := t
    simp only [checkedCmd, List.cons.injEq] at hck
    obtain ⟨rfl, rfl⟩ := hck
    exact ⟨⟨hoe, hoa⟩, nofun, .inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, _, rfl⟩))))),
      fun _ _ _ _ h => nomatch h⟩
  | arrayLength x a md =>
    have hx : ¬ pfx.isPrefixOf x.name := hoa _ (by simp [assignedNames])
    simp only [checkedCmd, List.cons.injEq] at hck
    obtain ⟨rfl, rfl⟩ := hck
    exact ⟨⟨hoe, hoa⟩, hchk _ (checkVar_chk hp hx), .inr (.inr (.inr (.inr (.inr (.inr
      ⟨_, _, _, rfl⟩))))), fun _ _ _ _ h => nomatch h⟩
  | writeField | new | call | virtualCall | throw | newArray => exact hk.elim
  | instanceOfComponent => cases hcs
  | «opaque» =>
    obtain ⟨rfl, -⟩ := List.cons.inj hck
    cases h

/-- A command that ends normally from a state with no exception keeps the state safe. -/
theorem step_safe {Γ : UnorderedProgram} {f : Fac}
    (hm : HeapApiModel (Program.unordered Γ).ctx f) (cfg : CFG Label IBlock) (t : Label)
    (tr : TransferCmd Label Core.Expression) {s s₁ : CState} {c : IRCmd}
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
    (cfg : CFG Label IBlock) (t : Label) (tr : TransferCmd Label Core.Expression) {s s₁ : CState}
    {c : IRCmd} {evs : Trace Core.Expression}
    (h : EvalIRCmd (Program.unordered Γ).ctx s c s₁ evs) (hn : s₁.exn = s.exn)
    (hse : s.exn = none) (hf : s.env.factory = f)
    (hs : HeapConstrained (Program.unordered Γ).ctx f s.heap) :
    HeapConstrained (Program.unordered Γ).ctx f s₁.heap :=
  trace_constrained hm hrt (.step _ _ _ _ _ (stepCmd (cfg := cfg) (t := t) (cs := []) (tr := tr) h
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
    (h : EvalIRCmd (Program.unordered Γ).ctx s c s₁ evs)
    (hl : (∃ b, c = .cmd b) ∨ (∃ x e r md, c = .readField x e r md) ∨
      (∃ e r w md, c = .writeField e r w md) ∨ (∃ x e t md, c = .instanceOf x e t md) ∨
      (∃ x a i t md, c = .readElem x a i t md) ∨ (∃ a i v t md, c = .writeElem a i v t md) ∨
      ∃ x a md, c = .arrayLength x a md) :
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
  rcases hl with ⟨b, rfl⟩ | ⟨x, e, r, md, rfl⟩ | ⟨e, r, w, md, rfl⟩ | ⟨x, e, t, md, rfl⟩ |
    ⟨x, a, i, t, md, rfl⟩ | ⟨a, i, v, t, md, rfl⟩ | ⟨x, a, md, rfl⟩
  · cases h with
    | check =>
      exact ⟨KeepsTy.refl _ _, fun y u hnone hy => absurd hy (by rw [hnone]; exact nofun)⟩
    | baseState hbs _ _ =>
    obtain ⟨_, hb, rfl⟩ := evalCState_iff.1 hbs
    refine ⟨fun y u t hy ht => evalCmdE_keepsTy hb hy ht, fun y u hnone hy => ?_⟩
    simp only at hy
    cases b with
    | init x t e md =>
      simp only [eraseCmd, mapBaseCmd] at hb
      obtain ⟨v, hi, hty⟩ := evalCmdE_init hb
      obtain ⟨hs, hrest⟩ := written_only (.inl hi)
      by_cases hyx : y = x
      · subst hyx
        exact ⟨t, e, md, rfl, Option.some.inj (hs.symm.trans hy) ▸ hty⟩
      · rw [hrest y hyx, hnone] at hy
        cases hy
    | set x e md =>
      simp only [eraseCmd, mapBaseCmd] at hb
      obtain ⟨v, hu, -⟩ := evalCmdE_set hb
      exact (hupd _ _ _ hu y u hnone hy).elim
    | _ =>
      simp only [eraseCmd, mapBaseCmd] at hb
      cases hb <;> exact absurd hy (by rw [hnone]; exact nofun)
  · cases h with
    | readField _ _ _ _ hst hu =>
    exact ⟨updateState_keepsTy hu hst, fun y u hnone hy => (hupd _ _ _ hu y u hnone hy).elim⟩
  · cases h with
    | writeField =>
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
    (cfg : CFG Label IBlock) (t : Label) (tr : TransferCmd Label Core.Expression)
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
  obtain ⟨hcoff, htail, hform, hinit'⟩ := checked_local hp hk hoff hcs hck h
  obtain ⟨hf, hss, hcl⟩ := hs.safe
  subst hf
  obtain ⟨ho, pre, post, s₁', evs', evp, hl, hr, ht, hs₁, hrp, htp⟩ :=
    lowered_simulates hrun hv hpfx hk hoff hcoff hcs hck htc h hwf.var
      hm hs.refs hs.heapTy hcl hss (hs.noHeap _ pfx_heapVar) hs.rel
  obtain ⟨hf₁, hh₁, hr₁, hn₁⟩ := local_facts h hform hcoff
    (fun x t e md he hx => hinit x t e md ((hinit' x t e md he).trans he) hx)
    hs.heapTy hs.refs hs.noHeap
  have hsafe₁ := step_safe hm cfg t tr h ho hse hs.safe
  obtain ⟨hk, hnew⟩ := local_writes h hform
  have hty₁ : TypedStore s.env.factory ann s₁.env.store :=
    TypedStore.keeps hs.typed hk fun y v m hnone hv hm => by
      obtain ⟨t, e, md, hc, hvt⟩ := hnew y v hnone hv
      exact valueOfTy_mono hvt (hinitTy y t e md ((hinit' y t e md hc).trans hc) m hm)
  refine ⟨ho, htail, pre, post, s₁', evs', hl, hr, ht, ⟨hs₁, hsafe₁, ?_, ?_, ?_, hn₁,
    step_constrained hm hrt cfg t tr h ho hse rfl hs.constrained⟩, evp, ?_,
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
    (tr : TransferCmd Label Core.Expression) (vars' : List (String × String))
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
  cases h with
  | writeField _ ha _ _ hd' hty hwr hcc =>
  have hva := allocated_isRef ha
  exact ⟨rfl, s₁', evs', hr, ht, hs₁, hsafe₁, write_isHeap hwr, hs.refs, hs.typed, hs.noHeap,
    heapConstrained_write hm hd' hs.heapTy hva.1 hty hwr hcc hs.constrained⟩

/-- An allocation of the input, after its checks, is simulated by its lowering without them, with
its checks, from a related state, to a related state, when its initializers read neither the
variable it writes nor a name with the prefix `$heap`. -/
theorem new_step {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') {f : Fac}
    (hwf : WellFormedSemanticEval (P := Core.Expression) f)
    (hm : HeapApiModel (Program.unordered Γ).ctx f) (cfg : CFG Label IBlock) (t : Label)
    (tr : TransferCmd Label Core.Expression) (vars' : List (String × String))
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
    hwf hm hcl hs.constrained hss hs.rel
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
      (hnb y v hnone hv).elim, fun y hy => ?_, heapConstrained_new hm hn hnw hov hs.constrained⟩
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
    (tr : DetTransferCmd Label Core.Expression) (vars' : List (String × String))
    {ts : List (String × LMonoTy)} (hpfx : ∀ p ∈ ts, pfx.isPrefixOf p.1)
    (hlt : (lenVar, .int) ∈ ts) {rv : List (String × LMonoTy)}
    {x : Core.Expression.Ident} {ety : Core.Expression.Ty} {n : Expr} {md : MD}
    {cs : List IRCmd} (hcs : lowerCmd Γ rv (.newArray x ety n md) = .ok cs)
    (hx : ¬ pfx.isPrefixOf x.name) (hno : ExprOffHeap (eraseExpr Γ n))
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
  obtain ⟨s₁', evs', hr, ht, hs₁⟩ := newArray_simulates hrun vars' hlt hpfx he hcs hx hno
    hwf hm hrt hs.constrained hss hs.rel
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
    heapConstrained_newArr hm hrt hat hna hs.constrained⟩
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
