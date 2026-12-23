/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.LowerOld
public import Strata.Languages.Cortex.CopyAssignedInputsSim
import all Strata.Languages.Cortex.LowerOld
import all Strata.Languages.Cortex.Semantics
import all Strata.Languages.Cortex.Location
import Strata.Languages.Cortex.SemanticsProps
import all Strata.Languages.Cortex.CopyAssignedInputsSim
import all Strata.Languages.Cortex.Module
import Strata.DL.Lambda.LExprWFProps
import all Strata.DL.Lambda.LExpr

/-! # Facts about the lowering of snapshots

The names of the ghosts and the flags of `LowerOld.lowerSnapshots`, the erasure of a condition
whose reads at snapshots are guarded by their flags (`erase_renameLabels`), and the facts a body
without a refusal (`snapRefusal?`) has.

## Key theorems

- `ghost_inj`, `ghost_ne_flag`, `flag_inj`: the ghosts and the flags of labels without `$` are
  distinct.
- `erase_renameLabels`: the erasure of `renameLabels rs e` substitutes the guarded reads for the
  names at the snapshots of `rs` in the erasure of `e`.
- `SnapOK.of`: the facts of a body without a refusal.
-/

namespace Cortex.LowerOld

open Imperative Lambda Cortex.Sem
open CopyAssignedInputs (SameCond EvRel)
open Cortex.HeapExplicit (declAnn)

public section

/-! ## Names -/

theorem ghostStr_ghost (l : String) (x : Core.CoreIdent) : ghostStr (ghost l x).name = true := by
  simp [ghostStr, ghost, String.toList_append]

theorem ghostStr_flag (l : String) : ghostStr (flag l).name = true := by
  simp [ghostStr, flag, String.toList_append]

theorem ghostStr_oldIdent (x : Core.CoreIdent) : ghostStr (oldIdent x).name = false := by
  simp [ghostStr, oldIdent_toList]

theorem ghostStr_heap : ghostStr heapIdent.name = false := by decide

/-- The `old` name of a ghost is the name of its variable at its label. -/
theorem labelIdent_eq (l : String) (x : Core.CoreIdent) : labelIdent l x = oldIdent (ghost l x) := by
  simp [labelIdent, ghost]

/-- **The ghosts of labels without `$` are distinct.** -/
theorem ghost_inj {l l' : String} (hl : '$' ∉ l.toList) (hl' : '$' ∉ l'.toList)
    {x x' : Core.CoreIdent} (h : ghost l x = ghost l' x') : l = l' ∧ x = x' :=
  labelIdent_inj hl hl' (by rw [labelIdent_eq, labelIdent_eq, h])

/-- The flag of `l` is the ghost of the variable with the empty name. -/
theorem flag_eq (l : String) : flag l = ghost l ⟨"", ()⟩ := by
  simp [flag, ghost]

/-- **The flags of labels without `$` are distinct.** -/
theorem flag_inj {l l' : String} (hl : '$' ∉ l.toList) (hl' : '$' ∉ l'.toList)
    (h : flag l = flag l') : l = l' :=
  (ghost_inj hl hl' (by rw [← flag_eq, ← flag_eq, h])).1

/-- **A ghost of a variable with a nonempty name is no flag**, for labels without `$`. -/
theorem ghost_ne_flag {l l' : String} (hl : '$' ∉ l.toList) (hl' : '$' ∉ l'.toList)
    {x : Core.CoreIdent} (hx : x.name ≠ "") : ghost l x ≠ flag l' := fun h => by
  rw [flag_eq] at h
  exact hx (by rw [(ghost_inj hl hl' h).2])

/-- A name that is no ghost is no ghost and no flag. -/
theorem ne_ghost {y : Core.CoreIdent} (hy : ghostStr y.name = false) (l : String)
    (x : Core.CoreIdent) : y ≠ ghost l x := fun h => by
  rw [h, ghostStr_ghost] at hy; cases hy

theorem ne_flag {y : Core.CoreIdent} (hy : ghostStr y.name = false) (l : String) : y ≠ flag l :=
  fun h => by rw [h, ghostStr_flag] at hy; cases hy

/-! ## The erasure of the guarded reads -/

/-- The erasure of the read of `x` at the snapshot `l` guarded by its flag (`guardedRead`), with
the metadata `coreLoc`: `if @l$ then @l$x else x`. -/
def guardT (l : String) (x : Core.CoreIdent) : Core.Expression.Expr :=
  .ite Core.coreLoc (.read Core.coreLoc (flag l) none) (.read Core.coreLoc (ghost l x) none)
    (.read Core.coreLoc x none)

/-- The substitution of `renameLabels rs` in an erasure: a name `labelIdent l x` of a pair of `rs`
by its guarded read (`guardT`). -/
def lookG (rs : List (String × Core.CoreIdent)) (y : Core.CoreIdent) :
    Option Core.Expression.Expr :=
  (labelOf? y).bind fun r => if r ∈ rs then some (guardT r.1 r.2) else none

/-- The erasure of the read of a variable. -/
theorem erase_xread (Γ : UnorderedProgram) (x : Core.CoreIdent) :
    eraseExpr Γ (xread x) = .read Core.coreLoc x none := by
  simp [eraseExpr, xread, LocExpr.lower, Location.lower]

/-- The substitution by a lookup that substitutes nothing keeps an expression. -/
theorem substFvarsBy_none (e : Core.Expression.Expr) :
    e.substFvarsBy (fun _ => none) = e := by
  induction e <;> simp_all

/-- An expression that `renameLabels` keeps whole has its erasure, unsubstituted. -/
private theorem opaque_case (Γ : UnorderedProgram) (rs : List (String × Core.CoreIdent))
    (e : LocExpr) (he : renameLabels rs e = e) (ho : opaqueParts e = [e])
    (h : ∀ q ∈ opaqueParts e, ∀ y ∈ cfvs Γ q, lookG rs y = none) :
    eraseExpr Γ (renameLabels rs e) = (eraseExpr Γ e).substFvarsBy (lookG rs) := by
  rw [he, LExpr.substFvarsBy_congr (eraseExpr Γ e) (lookG rs) (fun _ => none) fun x hx =>
    h e (by rw [ho]; exact List.mem_singleton_self _) x (by
      simp only [cfvs, HasFvars.getFvars]; rw [Lambda.getVars_eq_freeVars_idents]; exact hx),
    substFvarsBy_none]

/-- **The erasure of the guarded reads.** The erasure of `renameLabels rs e` is the erasure of `e`
with each name `labelIdent l x` of a pair of `rs` substituted by its guarded read (`lookG`), for
an `e` whose parts that `renameLabels` keeps (`opaqueParts`) read no such name. -/
theorem erase_renameLabels (Γ : UnorderedProgram) (rs : List (String × Core.CoreIdent)) :
    ∀ e : LocExpr, (∀ q ∈ opaqueParts e, ∀ y ∈ cfvs Γ q, lookG rs y = none) →
      eraseExpr Γ (renameLabels rs e) = (eraseExpr Γ e).substFvarsBy (lookG rs)
  | .read m (.var n) ty, _ => by
    simp only [renameLabels, eraseExpr, LocExpr.lower, Location.lower, StateLabel.ident_current,
      LExpr.substFvarsBy_read_identifier]
    cases hl : labelOf? n with
    | none => simp [lookG, hl, LocExpr.lower, Location.lower]
    | some r =>
      by_cases hr : r ∈ rs
      · simp [lookG, hl, hr, guardedRead, guardT, xread, LocExpr.lower, Location.lower,
          LExpr.replaceMetadata1]
      · simp [lookG, hl, hr, LocExpr.lower, Location.lower]
  | .app m f e, h => by
    have hf := erase_renameLabels Γ rs f fun q hq => h q (by simp [opaqueParts, hq])
    have he := erase_renameLabels Γ rs e fun q hq => h q (by simp [opaqueParts, hq])
    simp only [eraseExpr] at hf he
    simp [renameLabels, eraseExpr, LocExpr.lower, hf, he]
  | .eq m a b, h => by
    have ha := erase_renameLabels Γ rs a fun q hq => h q (by simp [opaqueParts, hq])
    have hb := erase_renameLabels Γ rs b fun q hq => h q (by simp [opaqueParts, hq])
    simp only [eraseExpr] at ha hb
    simp [renameLabels, eraseExpr, LocExpr.lower, ha, hb]
  | .ite m c t e, h => by
    have hc := erase_renameLabels Γ rs c fun q hq => h q (by simp [opaqueParts, hq])
    have ht := erase_renameLabels Γ rs t fun q hq => h q (by simp [opaqueParts, hq])
    have he := erase_renameLabels Γ rs e fun q hq => h q (by simp [opaqueParts, hq])
    simp only [eraseExpr] at hc ht he
    simp [renameLabels, eraseExpr, LocExpr.lower, hc, ht, he]
  | .const m c, h | .op m o ty, h | .bvar m i, h | .abs m n ty e, h
  | .quant m k n ty tr e, h | .read m (.field r f) ty, h | .read m (.elem a i) ty, h
  | .read m (.stateAt e t) ty, h => opaque_case Γ rs _ rfl rfl h

/-! ## Stores that agree off a set of names -/

/-- `σ'` agrees with `σ` off the names of `G`. -/
@[expose] def Off (G : Core.CoreIdent → Prop) (σ σ' : Store) : Prop := ∀ y, ¬ G y → σ' y = σ y

/-- The ghost namespace (`ghostStr`). -/
@[expose] def GH (y : Core.CoreIdent) : Prop := ghostStr y.name = true

theorem not_GH {y : Core.CoreIdent} : ¬ GH y ↔ ghostStr y.name = false := by simp [GH]

/-- An erasure whose free names are off `G` has the same value in stores that agree off `G`. -/
theorem eval_off {G : Core.CoreIdent → Prop} {f : Fac} {σ σ' : Store} (hσ : Off G σ σ')
    {e : Core.Expression.Expr}
    (he : ∀ y ∈ Imperative.HasFvars.getFvars (P := Core.Expression) e, ¬ G y) :
    Core.Expression.eval f σ' e = Core.Expression.eval f σ e :=
  LExpr.denoteEval_congr (T := Core.CoreLParams) (M := f) _ fun x _ hx => hσ x (he x (by
    simp only [HasFvars.getFvars]; rw [Lambda.getVars_eq_freeVars_idents]
    exact List.mem_map.2 ⟨_, hx, rfl⟩))

/-- The update of the same name by the same value keeps the agreement. -/
theorem Off.update {G : Core.CoreIdent → Prop} {σ σ' : Store} (h : Off G σ σ')
    (x : Core.CoreIdent) (v : SemValue) : Off G (σ.update x v) (σ'.update x v) := fun y hy => by
  by_cases hyx : y = x
  · subst hyx; simp [SemanticStore.update]
  · simp only [SemanticStore.update, hyx, ↓reduceIte]; exact h y hy

/-- `heapStore` keeps the agreement. -/
theorem Off.heapStore {G : Core.CoreIdent → Prop} {σ σ' : Store} (h : Off G σ σ')
    (hp : SemValue) : Off G (Sem.heapStore σ hp) (Sem.heapStore σ' hp) := fun y hy => by
  simp only [Sem.heapStore, h y hy]

/-- `bindHeap` keeps the agreement. -/
theorem Off.bindHeap {G : Core.CoreIdent → Prop} {σ σ' : Store} (h : Off G σ σ')
    (hp : SemValue) : Off G (Sem.bindHeap σ hp) (Sem.bindHeap σ' hp) := fun y hy => by
  simp only [Sem.bindHeap, h y hy]

/-- The checks of the same erasure in stores that agree off `G` have events with conditions of the
same values, when the condition's free names are off `G`. -/
theorem evRel_check {G : Core.CoreIdent → Prop} {f : Fac} {σ σ' : Store} (hσ : Off G σ σ')
    {e : Core.Expression.Expr}
    (he : ∀ y ∈ Imperative.HasFvars.getFvars (P := Core.Expression) e, ¬ G y)
    (l : String) (md : MetaData Core.Expression)
    (mk : EventArg Core.Expression → Event Core.Expression)
    (hmk : mk = Event.assert ∨ mk = Event.check ∨ mk = Event.assume ∨ mk = Event.cover) :
    EvRel [mk { factory := f, store := σ, label := l, expr := e, metadata := md }]
      [mk { factory := f, store := σ', label := l, expr := e, metadata := md }] := by
  rcases hmk with rfl | rfl | rfl | rfl <;> exact .cons ⟨rfl, rfl, rfl, eval_off hσ he⟩ .nil

/-- **A base command runs in a store that agrees off `G`**, for a command whose expressions read
and whose writes name only names off `G`: to a store that agrees off `G`, with events whose
conditions have the same values; the two stores change at most at the same name off `G`, by
the same value. -/
theorem baseCmd_off {G : Core.CoreIdent → Prop} {Γ Γ' : UnorderedProgram}
    (he : eraseCmd Γ' = eraseCmd Γ) {f : Fac} {σ σ' σ₁ : Store} {c : Cmd CortexExpression}
    {evs : Trace Core.Expression} (h : EvalCmdE Core.Expression f σ (eraseCmd Γ c) σ₁ evs)
    (hσ : Off G σ σ')
    (hexp : ∀ e ∈ IRCmd.exprs (.cmd c), ∀ y ∈ cfvs Γ e, ¬ G y)
    (hupd : ∀ x ∈ IRCmd.updated (.cmd c), ¬ G x) (hdec : ∀ x ∈ IRCmd.declared (.cmd c), ¬ G x) :
    ∃ σ₁' evs', EvalCmdE Core.Expression f σ' (eraseCmd Γ' c) σ₁' evs' ∧ EvRel evs evs' ∧
      ((σ₁ = σ ∧ σ₁' = σ') ∨ ∃ x v, ¬ G x ∧ σ₁ = σ.update x v ∧ σ₁' = σ'.update x v) := by
  rw [he]
  have hev : ∀ e, e ∈ IRCmd.exprs (.cmd c) →
      Core.Expression.eval f σ' (eraseExpr Γ e) = Core.Expression.eval f σ (eraseExpr Γ e) :=
    fun e he => eval_off hσ (hexp e he)
  cases c with
  | init x ty e md =>
    have hx := hdec x (by simp [IRCmd.declared])
    cases e with
    | det e =>
      cases h with
      | eval_init hv hi hty hvar =>
        obtain ⟨hn, rfl⟩ := CopyAssignedInputs.initState_eq hi
        exact ⟨σ'.update x _, [], .eval_init ((hev e (by simp [IRCmd.exprs])).trans hv)
          (CopyAssignedInputs.initState_update _ ((hσ x hx).trans hn)) hty hvar, .nil,
          .inr ⟨x, _, hx, rfl, rfl⟩⟩
    | nondet =>
      cases h with
      | eval_init_unconstrained hi hty hvar =>
        obtain ⟨hn, rfl⟩ := CopyAssignedInputs.initState_eq hi
        exact ⟨σ'.update x _, [], .eval_init_unconstrained
          (CopyAssignedInputs.initState_update _ ((hσ x hx).trans hn)) hty hvar, .nil,
          .inr ⟨x, _, hx, rfl, rfl⟩⟩
  | set l e md =>
    cases l with
    | field _ _ | elem _ _ | stateAt _ _ =>
      cases h
      exact ⟨σ', _, .eval_assume, .cons ⟨rfl, rfl, rfl,
        LExpr.denoteEval_congr _ fun _ _ hx => by simp at hx⟩ .nil, .inl ⟨rfl, rfl⟩⟩
    | var x =>
      have hx := hupd x (by simp [IRCmd.updated, Location.assigned])
      cases e with
      | det e =>
        cases h with
        | eval_set hv hu hst hvar =>
          obtain ⟨hs, rfl⟩ := CopyAssignedInputs.updateState_eq hu
          obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hs
          exact ⟨σ'.update _ _, [], .eval_set
            ((hev e (by simp [IRCmd.exprs, Location.exprs])).trans hv)
            (CopyAssignedInputs.updateState_update _ ((hσ _ hx).trans hw))
            (CopyAssignedInputs.storedTy_at hst (hσ _ hx)) hvar, .nil, .inr ⟨_, _, hx, rfl, rfl⟩⟩
      | nondet =>
        cases h with
        | eval_set_nondet hu hst hvar =>
          obtain ⟨hs, rfl⟩ := CopyAssignedInputs.updateState_eq hu
          obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hs
          exact ⟨σ'.update _ _, [], .eval_set_nondet
            (CopyAssignedInputs.updateState_update _ ((hσ _ hx).trans hw))
            (CopyAssignedInputs.storedTy_at hst (hσ _ hx)) hvar, .nil, .inr ⟨_, _, hx, rfl, rfl⟩⟩
  | assert l e md =>
    cases h
    have hv := eval_off (f := f) hσ (hexp e (by simp [IRCmd.exprs]))
    exact ⟨σ', _, .eval_assert, .cons ⟨rfl, rfl, rfl, hv⟩ (.cons ⟨rfl, rfl, rfl, hv⟩ .nil),
      .inl ⟨rfl, rfl⟩⟩
  | check l e md =>
    cases h
    exact ⟨σ', _, .eval_check, evRel_check hσ (hexp e (by simp [IRCmd.exprs])) _ _ _
      (.inr (.inl rfl)), .inl ⟨rfl, rfl⟩⟩
  | assume l e md =>
    cases h
    exact ⟨σ', _, .eval_assume, evRel_check hσ (hexp e (by simp [IRCmd.exprs])) _ _ _
      (.inr (.inr (.inl rfl))), .inl ⟨rfl, rfl⟩⟩
  | cover l e md =>
    cases h
    exact ⟨σ', _, .eval_cover, evRel_check hσ (hexp e (by simp [IRCmd.exprs])) _ _ _
      (.inr (.inr (.inr rfl))), .inl ⟨rfl, rfl⟩⟩

/-! ## Calls in stores that agree off a set of names -/

theorem readValues_off {G : Core.CoreIdent → Prop} {f : Fac} {σ σ' : Store} (hσ : Off G σ σ') :
    ∀ {ys : List Core.Expression.Ident} {vs : List SemValue}, ReadValues f σ ys vs →
      (∀ y ∈ ys, ¬ G y) → ReadValues f σ' ys vs
  | _, _, .read_none, _ => .read_none
  | _, _, .read_some hx hv hr, hy =>
    .read_some ((hσ _ (hy _ (.head _))).trans hx) hv
      (readValues_off hσ hr fun y h => hy y (.tail _ h))

theorem storedTys_off {G : Core.CoreIdent → Prop} {f : Fac} {σ σ' : Store} (hσ : Off G σ σ') :
    ∀ {ys : List Core.Expression.Ident} {vs : List SemValue},
      List.Rel₂ (HasVal.valueOfStoredTy (P := Core.Expression) f σ) ys vs →
      (∀ y ∈ ys, ¬ G y) → List.Rel₂ (HasVal.valueOfStoredTy (P := Core.Expression) f σ') ys vs
  | _, _, .nil, _ => .nil
  | _, _, .cons h₁ hr, hy =>
    .cons (CopyAssignedInputs.storedTy_at h₁ (hσ _ (hy _ (.head _))))
      (storedTys_off hσ hr fun y h => hy y (.tail _ h))

/-- Updating names off `G` keeps the agreement off `G`, and keeps the other names of the second
store. -/
theorem updateStates_off {G : Core.CoreIdent → Prop} :
    ∀ {σ σ' σL : Store} {ys : List Core.Expression.Ident} {vs : List SemValue},
      Off G σ σ' → UpdateStates σ ys vs σL → (∀ y ∈ ys, ¬ G y) →
      ∃ σL', UpdateStates σ' ys vs σL' ∧ Off G σL σL' ∧ ∀ y, y ∉ ys → σL' y = σ' y
  | _, _, _, _, _, hσ, .update_none, _ => ⟨_, .update_none, hσ, fun _ _ => rfl⟩
  | σ, σ', _, x :: ys, v :: vs, hσ, .update_some hu hus, hy => by
    obtain ⟨hs, rfl⟩ := CopyAssignedInputs.updateState_eq hu
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hs
    have hx := hy _ (.head _)
    obtain ⟨σL', hus', hL, hk⟩ := updateStates_off (hσ.update x v) hus fun y h => hy y (.tail _ h)
    refine ⟨σL', .update_some (CopyAssignedInputs.updateState_update _ ((hσ x hx).trans hw)) hus',
      hL, fun y hyn => ?_⟩
    have hyx : y ≠ x := fun he => hyn (he ▸ .head _)
    rw [hk y fun hm => hyn (.tail _ hm)]
    simp [SemanticStore.update, hyx]

/-- Updates keep the names they do not update. -/
theorem updateStates_keep :
    ∀ {σ σL : Store} {ys : List Core.Expression.Ident} {vs : List SemValue},
      UpdateStates σ ys vs σL → ∀ y, y ∉ ys → σL y = σ y
  | _, _, _, _, .update_none, _, _ => rfl
  | _, _, x :: _, _, .update_some hu hus, y, hy => by
    obtain ⟨-, rfl⟩ := CopyAssignedInputs.updateState_eq hu
    rw [updateStates_keep hus y fun h => hy (.tail _ h)]
    have hyx : y ≠ x := fun he => hy (he ▸ .head _)
    simp [SemanticStore.update, hyx]

/-- Updates keep the names bound. -/
theorem updateStates_isSome :
    ∀ {σ σL : Store} {ys : List Core.Expression.Ident} {vs : List SemValue},
      UpdateStates σ ys vs σL → ∀ y, (σL y).isSome = (σ y).isSome
  | _, _, _, _, .update_none, _ => rfl
  | _, _, x :: _, _, .update_some hu hus, y => by
    obtain ⟨hs, rfl⟩ := CopyAssignedInputs.updateState_eq hu
    rw [updateStates_isSome hus y]
    by_cases hy : y = x
    · subst hy; simp [SemanticStore.update, hs]
    · simp [SemanticStore.update, hy]

theorem evalExpressions_off {G : Core.CoreIdent → Prop} {Γ₀ : UnorderedProgram} {f : Fac}
    {σ σ' : Store} (hσ : Off G σ σ') :
    ∀ {es : List Expr} {vs : List SemValue}, EvalExpressions f σ (es.map (eraseExpr Γ₀)) vs →
      (∀ e ∈ es, ∀ y ∈ cfvs Γ₀ e, ¬ G y) → EvalExpressions f σ' (es.map (eraseExpr Γ₀)) vs
  | [], _, h, _ => by cases h; exact .eval_none
  | e :: es, _, h, he => by
    cases h with
    | eval_some _ hv hr =>
      have hv' := (eval_off (f := f) hσ (he e (.head _))).trans hv
      refine .eval_some (fun x hx => ?_) hv' (evalExpressions_off hσ hr fun e h => he e (.tail _ h))
      obtain ⟨u, hu, -⟩ := LExpr.denoteEval_defines hv' x hx
      simp [hu]

theorem mem_outOnlyLhs {p : Procedure} {lhs : List Core.Expression.Ident} {y : Core.Expression.Ident}
    (h : y ∈ outOnlyLhs p lhs) : y ∈ lhs := by
  simp only [outOnlyLhs, List.mem_map, List.mem_filter] at h
  obtain ⟨⟨y', o⟩, ⟨hm, -⟩, rfl⟩ := h
  exact (List.of_mem_zip hm).1

/-- **A call frame from a store that agrees off `G`** is the same frame, for arguments, targets and
globals off `G`, in a program with the same erasure, for a callee with the same parameters and
globals. -/
theorem callFrame_off {G : Core.CoreIdent → Prop} {Γ₁ Γ₂ : UnorderedProgram}
    (he : eraseExpr Γ₂ = eraseExpr Γ₁) {f : Fac} {σ σ' σ₀ : Store} (hσ : Off G σ σ')
    {p p' : Procedure} {args : List Expr} {lhs : List Core.Expression.Ident}
    (h : CallFrame Γ₁ f σ p args lhs σ₀) (hin : p'.inputs = p.inputs)
    (hout : p'.outputs = p.outputs) (hcg : callGlobals Γ₂ p' = callGlobals Γ₁ p)
    (hg : ∀ y ∈ callGlobals Γ₁ p, ¬ G y) (hl : ∀ y ∈ lhs, ¬ G y)
    (ha : ∀ e ∈ args, ∀ y ∈ cfvs Γ₁ e, ¬ G y) :
    CallFrame Γ₂ f σ' p' args lhs σ₀ := by
  obtain ⟨gvals, ins, outs, σG, σI, hrg, hig, hev, hii, hro, hio⟩ := h
  have hch : chosenOutputs p' = chosenOutputs p := by simp only [chosenOutputs, hin, hout]
  have hoo : outOnlyLhs p' = outOnlyLhs p := by funext l; simp only [outOnlyLhs, hin, hout]
  refine ⟨gvals, ins, outs, σG, σI, by rw [hcg]; exact readValues_off hσ hrg hg,
    by rw [hcg]; exact hig, by rw [he]; exact evalExpressions_off hσ hev ha,
    by rw [hin]; exact hii,
    by rw [hoo]; exact readValues_off hσ hro fun y hy => hl y (mem_outOnlyLhs hy),
    by rw [hch]; exact hio⟩

/-- The globals copied back from callee stores that agree off `G`, into caller stores that agree
off `G`, for globals off `G`: the caller stores agree off `G`, and the second keeps the names
that are no global the call passes. -/
theorem globalsBack_off {G : Core.CoreIdent → Prop} {Γ₁ Γ₂ : UnorderedProgram} {f : Fac}
    {p p' : Procedure} (hcg : callGlobals Γ₂ p' = callGlobals Γ₁ p)
    (hg : ∀ y ∈ callGlobals Γ₁ p, ¬ G y) {σ σ' σE σE' σG : Store} (hσ : Off G σ σ')
    (hE : Off G σE σE') (h : GlobalsBack Γ₁ f p σ σE σG) :
    ∃ σG', GlobalsBack Γ₂ f p' σ' σE' σG' ∧ Off G σG σG' ∧
      ∀ y, y ∉ callGlobals Γ₁ p → σG' y = σ' y := by
  obtain ⟨gvals, hr, hu⟩ := h
  obtain ⟨σG', hu', hag, hk⟩ := updateStates_off hσ hu hg
  exact ⟨σG', ⟨gvals, by rw [hcg]; exact readValues_off hE hr hg, by rw [hcg]; exact hu'⟩, hag, hk⟩

/-! ## The facts of a body without a refusal -/

/-- The facts that a body `b` of `p` without a refusal of its snapshots (`snapRefusal?`) has. -/
structure SnapOK (Γ : UnorderedProgram) (p : Procedure) (b : Body) : Prop where
  labels : ∀ l ∈ snapLabels b, '$' ∉ l.toList
  handlers : b.handlers = []
  noEntry : snapEntry ∉ b.cfg.blocks.map (·.1)
  ent : ∀ x ∈ entryVars Γ p, ghostStr x.name = false
  cmds : ∀ lb ∈ b.cfg.blocks, ∀ c ∈ lb.2.cmds,
    cmdOK Γ p (snapLabels b) (entryVars Γ p) (snapReads Γ b (snapLabels b)) c = true
  guards : ∀ lb ∈ b.cfg.blocks, ∀ g ∈ lb.2.transfer.guards, ∀ y ∈ cfvs Γ g,
    nameOK (snapLabels b) y = true
  exits : ∀ c ∈ exitChecks Γ p,
    plainOK Γ (snapLabels b) (entryVars Γ p) (snapReads Γ b (snapLabels b)) (.cmd c) = true
  ensures : ∀ post ∈ p.ensures, ∀ y ∈ cfvs Γ post.cond, nameOK (snapLabels b) y = true
  reads : ∀ r ∈ snapReads Γ b (snapLabels b), readOK Γ p b (entryVars Γ p) r = true
  bool : snapReads Γ b (snapLabels b) ≠ [] → ghostTyOK Γ .bool = true

/-- **A body without a refusal has the facts of `SnapOK`.** -/
theorem SnapOK.of {Γ : UnorderedProgram} {p : Procedure} {b : Body}
    (h : snapRefusal? Γ p b = none) : SnapOK Γ p b := by
  simp only [snapRefusal?] at h
  split at h; · cases h
  rename_i h1
  split at h; · cases h
  rename_i h2
  split at h; · cases h
  rename_i h3
  split at h; · cases h
  rename_i h4
  split at h; · cases h
  rename_i h5
  split at h; · cases h
  rename_i h6
  split at h; · cases h
  rename_i h7
  split at h; · cases h
  rename_i h8
  simp only [List.all_eq_false, not_exists, not_and, Bool.not_eq_false,
    List.all_eq_true, Bool.and_eq_true,
    List.contains_iff_mem, List.isEmpty_iff, Bool.not_eq_eq_eq_not, Bool.not_true,
    Bool.not_eq_true, Bool.or_eq_true] at h1 h2 h3 h4 h5 h6 h7 h8
  simp only [not_imp, Classical.not_not, not_or, not_exists, not_and, Function.comp_apply,
    Bool.not_eq_false] at h5 h6
  exact ⟨h1, h2, h3, h4, fun lb hlb => (h5 lb hlb).1, fun lb hlb => (h5 lb hlb).2,
    h6.1, h6.2, h7, fun hne => h8 (by simpa using hne)⟩

/-! ## The constrained variables of a lowered body -/

/-- The step of `constrainedVars` on a command. -/
@[expose] def cvStep (Γ' : UnorderedProgram) (m : List (String × String)) (c : IRCmd) :
    List (String × String) :=
  match c with
  | .cmd (.init x t _ _) => addConstrainedVar Γ' m x t
  | _ => m

/-- An `init` at an unconstrained type adds no constrained variable. -/
theorem cvStep_unc {Γ' : UnorderedProgram} {m : List (String × String)} {x : Core.CoreIdent}
    {t : LTy} {e : ExprOrNondet CortexExpression} {md : MD} (h : constrainedName? Γ' t = none) :
    cvStep Γ' m (.cmd (.init x t e md)) = m := by
  simp only [cvStep, addConstrainedVar, h]

/-- The facts of a read at a snapshot that the lowering lowers (`readOK`). -/
theorem readOK_spec {Γ : UnorderedProgram} {p : Procedure} {b : Body}
    {ent : List Core.CoreIdent} {r : String × Core.CoreIdent} (h : readOK Γ p b ent r = true) :
    r.2.name ≠ "" ∧ r.2 ≠ heapIdent ∧ ghostStr r.2.name = false ∧
    (∃ m, declAnn Γ p b r.2 = some m ∧ refFree m = true ∧ ghostTyOK Γ m = true ∧
      monoArrayTys m = []) ∧
    (r.2 ∈ ent → r.2 ∈ b.used ∧ r.2 ∉ b.declared) ∧
    (r.2 ∉ ent → (procVars Γ p).lookup r.2.name = none ∧
      ∀ lb ∈ b.cfg.blocks, initBefore r.1 r.2 false lb.2.cmds = true) := by
  simp only [readOK, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨hn, hh⟩, -⟩, hg⟩, hm⟩, hb⟩ := h
  refine ⟨hn, hh, hg, ?_, fun hx => ?_, fun hx => ?_⟩
  · revert hm
    cases declAnn Γ p b r.2 with
    | none => nofun
    | some m =>
      simp only [Bool.and_eq_true, List.isEmpty_iff]
      exact fun ⟨⟨h1, h2⟩, h3⟩ => ⟨m, rfl, h1, h2, h3⟩
  · simpa [hx] using hb
  · simpa [hx, Option.isNone_iff_eq_none] using hb

/-- The ghost type of a variable read at a snapshot is its declared type. -/
theorem ghostMono_eq {Γ : UnorderedProgram} {p : Procedure} {b : Body} {x : Core.CoreIdent}
    {m : LMonoTy} (h : declAnn Γ p b x = some m) : ghostMono Γ p b x = m := by
  simp [ghostMono, h]

/-- The ghost type of a variable read at a snapshot is no constrained type. -/
theorem ghostMono_unc {Γ Γ' : UnorderedProgram} (hc : Γ'.constrained = Γ.constrained)
    {p : Procedure} {b : Body} (hok : SnapOK Γ p b) {r : String × Core.CoreIdent}
    (hr : r ∈ snapReads Γ b (snapLabels b)) :
    constrainedName? Γ' (.forAll [] (ghostMono Γ p b r.2)) = none := by
  obtain ⟨-, -, -, ⟨m, hm, -, hty, -⟩, -⟩ := readOK_spec (hok.reads r hr)
  rw [ghostMono_eq hm]
  simp only [ghostTyOK, Bool.and_eq_true, Option.isNone_iff_eq_none] at hty
  simpa [constrainedName?, hc] using hty.2

/-- The flags are of no constrained type, for a body with a read at a snapshot. -/
theorem bool_unc {Γ Γ' : UnorderedProgram} (hc : Γ'.constrained = Γ.constrained)
    {p : Procedure} {b : Body} (hok : SnapOK Γ p b)
    (hne : snapReads Γ b (snapLabels b) ≠ []) :
    constrainedName? Γ' (.forAll [] .bool) = none := by
  have hty := hok.bool hne
  simp only [ghostTyOK, Bool.and_eq_true, Option.isNone_iff_eq_none] at hty
  simpa [constrainedName?, hc] using hty.2

/-- Commands that declare only unconstrained variables add no constrained variable. -/
theorem foldl_cvStep_unc {Γ' : UnorderedProgram} :
    ∀ (L : List IRCmd), (∀ c ∈ L, ∀ x t e md, c = .cmd (.init x t e md) →
      constrainedName? Γ' t = none) → ∀ m, L.foldl (cvStep Γ') m = m
  | [], _, _ => rfl
  | c :: L, h, m => by
    rw [List.foldl_cons, show cvStep Γ' m c = m by
      unfold cvStep; split
      · next x t e md => exact cvStep_unc (x := x) (e := e) (md := md) (h _ (.head _) _ _ _ _ rfl)
      · rfl]
    exact foldl_cvStep_unc L (fun c hc => h c (.tail _ hc)) m

/-- The lowering of a command adds no constrained variable. -/
theorem foldl_cvStep_snapCmds {Γ Γ' : UnorderedProgram} (hc : Γ'.constrained = Γ.constrained)
    {p : Procedure} {b : Body} (hok : SnapOK Γ p b) (c : IRCmd) (m : List (String × String)) :
    (snapCmds (snapReads Γ b (snapLabels b)) (entryVars Γ p) (ghostMono Γ p b) c).foldl
      (cvStep Γ') m = cvStep Γ' m c := by
  cases c with
  | cmd c =>
    cases c with
    | init x t e md =>
      simp only [snapCmds, List.foldl_cons]
      split
      · rfl
      · refine foldl_cvStep_unc _ (fun c hmem x' t' e' md' he => ?_) _
        obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hmem
        cases he
        have hr' := List.mem_filter.1 hr
        rw [show x = r.2 from (beq_iff_eq.1 hr'.2).symm]
        exact ghostMono_unc hc hok hr'.1
    | _ => rfl
  | snapshot l md =>
    simp only [snapCmds]
    exact foldl_cvStep_unc _ (fun c hmem x t e md he => by
      rcases List.mem_append.1 hmem with hmem | hmem
      · obtain ⟨r, -, rfl⟩ := List.mem_map.1 hmem; cases he
      · split at hmem
        · rcases List.mem_singleton.1 hmem with rfl; cases he
        · cases hmem) _
  | _ => rfl

/-- **The lowering of a body keeps its constrained variables.** -/
theorem constrainedVars_snapBody {Γ Γ' : UnorderedProgram} (hc : Γ'.constrained = Γ.constrained)
    {p : Procedure} {b : Body} (hok : SnapOK Γ p b) (ps : List (Core.Expression.Ident × LTy)) :
    constrainedVars Γ' ps (some (snapBody Γ p b)) = constrainedVars Γ' ps (some b) := by
  have hcv : ∀ b : Body, constrainedVars Γ' ps (some b) = b.cfg.blocks.foldl
      (fun m lb => lb.2.cmds.foldl (cvStep Γ') m)
      (ps.foldl (fun m (x, t) => addConstrainedVar Γ' m x t) []) := fun b => by
    simp only [constrainedVars]; rfl
  rw [hcv, hcv]
  simp only [snapBody, List.foldl_cons, List.foldl_map]
  rw [foldl_cvStep_unc _ (fun c hmem x t e md he => ?_)]
  · congr 1; funext m lb
    rw [List.foldl_flatMap]
    congr 1; funext m c
    exact foldl_cvStep_snapCmds hc hok c m
  · simp only [snapDecls, List.mem_append, List.mem_map] at hmem
    rcases hmem with ⟨r, hr, rfl⟩ | ⟨l, hl, rfl⟩ <;> cases he
    · exact ghostMono_unc hc hok (List.mem_filter.1 hr).1
    · exact bool_unc hc hok fun hn => by simp [hn] at hl

end -- public section

end Cortex.LowerOld
