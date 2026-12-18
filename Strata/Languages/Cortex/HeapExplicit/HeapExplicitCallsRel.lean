/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.HeapExplicit.HeapExplicitNewArray
import all Strata.Languages.Cortex.Semantics
import all Strata.Languages.Cortex.SafeRefsProps
import all Strata.Languages.Cortex.Module
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicit
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitProps
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitSim
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitNew
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicitCallsProc

/-! # The simulation relation of configurations

The input's configurations are related to the output's through the running frame and its
lowering (`FrameRel`), the states (`SRel`), and the remaining commands of a block (`Rest`):
the output's remaining commands are the input's, each lowered with its checks, and after a
command whose lowering runs ahead of its checks, the output's assumption that follows the
input's checks (`PostOK`).

## Key definitions

- `ExprHeapRead`, `ChkCmd`, `PredOff`: an expression that names, of the names with the prefix
  `$heap`, only `$heap`; a check of a constraint; and the fact that the predicates of the
  relation's constrained types name only `$heap` of those names.
- `FrameRel`, `bodyTemps`, `SRel`, `Rest`, `PostOK`, `CfgRel`.
-/

namespace Cortex.HeapExplicit

open Imperative Lambda Cortex.Sem

public section

/-- Every free variable of the expression `e` is `$heap` or has no prefix `$heap`. -/
@[expose] def ExprHeapRead (e : CExpr) : Prop :=
  ∀ x ty, (x, ty) ∈ e.freeVars → ¬ pfx.isPrefixOf x.name ∨ x = ident heapVar

/-- A check: a check-only assertion (`check`) or an assumption whose erased condition names, of
the names with the prefix `$heap`, only `$heap` (`ExprHeapRead`), and no name of a time stamp of
such a name (`ExprUnres`). -/
@[expose] def ChkCmd (Γ : UnorderedProgram) (c : IRCmd) : Prop :=
  ∃ l e md, (c = .cmd (.check l e md) ∨ c = .cmd (.assume l e md)) ∧
    ExprHeapRead (eraseExpr Γ e) ∧ ExprUnres (eraseExpr Γ e)

/-- The variables of the erased condition of a check are not reserved (`reservedName`), or are
the heap variable. -/
theorem ChkCmd.reserved {Γ : UnorderedProgram} {e : Expr} (hh : ExprHeapRead (eraseExpr Γ e))
    (hu : ExprUnres (eraseExpr Γ e)) :
    ∀ x ty, (x, ty) ∈ (eraseExpr Γ e).freeVars → reservedName x.name = false ∨ x = heapIdent :=
  fun x ty hx => (hh x ty hx).elim (fun h => .inl (by simp [reservedName, h, hu x ty hx]))
    fun h => .inr (h.trans heapIdent_eq.symm)

/-- The variables of the erased condition of a check are `stampName`s. -/
theorem ChkCmd.stamp {Γ : UnorderedProgram} {e : Expr} (hh : ExprHeapRead (eraseExpr Γ e))
    (hu : ExprUnres (eraseExpr Γ e)) :
    ∀ x ty, (x, ty) ∈ (eraseExpr Γ e).freeVars → stampName x.name = true :=
  fun x ty hx => (ChkCmd.reserved hh hu x ty hx).elim (fun h => by simp [stampName, h])
    fun h => by subst h; simp [stampName, heapIdent, heapVar, readHeapVar]

/-- On an expression whose erasure names no variable with the prefix `$heap`, the predicate of a
constrained type of the relation (`semConstrained`) names, of those, only `$heap` once erased,
the predicate of a constrained type of `Γ` names none once erased, and the predicate of a
constrained type of the relation on an expression without a time binder has none. -/
@[expose] def PredOff (Γ : UnorderedProgram) : Prop :=
  (∀ (n : String) (e : Expr) (b : Bool) (p : Expr),
    pred (semConstrained (Program.unordered Γ).ctx) n e b = some p →
    ExprOffHeap (eraseExpr Γ e) → ExprHeapRead (eraseExpr Γ p)) ∧
  (∀ (n : String) (e : Expr) (b : Bool) (p : Expr), pred Γ.constrained n e b = some p →
    ExprOffHeap (eraseExpr Γ e) → ExprOffHeap (eraseExpr Γ p)) ∧
  (∀ (n : String) (e : Expr) (b : Bool) (p : Expr),
    pred (semConstrained (Program.unordered Γ).ctx) n e b = some p → e.timePure = true →
    p.timePure = true) ∧
  ∀ (n : String) (e : Expr) (b : Bool) (p : Expr),
    pred (semConstrained (Program.unordered Γ).ctx) n e b = some p → e.timePure = true →
    ExprUnres (eraseExpr Γ e) → ExprUnres (eraseExpr Γ p)

mutual
/-- A variable the erasure of a mapped expression reads is read by the expression, or by a
replacement `f` produces. -/
theorem LocExpr.hfvs_mapExpr {rd : ReadsOf} (f : Expr → Option Expr) (R : List Expr)
    (hf : ∀ e e', f e = some e' → e' ∈ R) :
    ∀ (e : Expr) (x : Core.CoreIdent), x ∈ LocExpr.hfvs (mapExpr f e) .current rd →
      x ∈ LocExpr.hfvs e .current rd ∨ ∃ r ∈ R, x ∈ LocExpr.hfvs r .current rd
  | .const m c, x, h => by
    rcases hfe : f (.const m c) with _ | e'
    · simp [mapExpr, hfe, LocExpr.hfvs] at h
    · simp only [mapExpr, hfe] at h
      exact .inr ⟨e', hf _ _ hfe, h⟩
  | .op m o ty, x, h => by
    rcases hfe : f (.op m o ty) with _ | e'
    · simp only [mapExpr, hfe] at h; exact .inl h
    · simp only [mapExpr, hfe] at h
      exact .inr ⟨e', hf _ _ hfe, h⟩
  | .bvar m i, x, h => by
    rcases hfe : f (.bvar m i) with _ | e'
    · simp [mapExpr, hfe, LocExpr.hfvs] at h
    · simp only [mapExpr, hfe] at h
      exact .inr ⟨e', hf _ _ hfe, h⟩
  | .read m l ty, x, h => by
    rcases hfe : f (.read m l ty) with _ | e'
    · simp only [mapExpr, hfe, LocExpr.hfvs] at h ⊢
      exact Location.hfvs_mapLocExprsIn f R hf l x h
    · simp only [mapExpr, hfe] at h
      exact .inr ⟨e', hf _ _ hfe, h⟩
  | .abs m n ty b, x, h => by
    rcases hfe : f (.abs m n ty b) with _ | e'
    · simp only [mapExpr, hfe, LocExpr.hfvs] at h ⊢
      exact LocExpr.hfvs_mapExpr f R hf b x h
    · simp only [mapExpr, hfe] at h
      exact .inr ⟨e', hf _ _ hfe, h⟩
  | .quant m k n ty tr b, x, h => by
    rcases hfe : f (.quant m k n ty tr b) with _ | e'
    · simp only [mapExpr, hfe, LocExpr.hfvs, List.mem_append] at h ⊢
      rcases h with (h | h) | h
      · exact (LocExpr.hfvs_mapExpr f R hf tr x h).imp_left fun h => .inl (.inl h)
      · exact .inl (.inl (.inr h))
      · exact (LocExpr.hfvs_mapExpr f R hf b x h).imp_left .inr
    · simp only [mapExpr, hfe] at h
      exact .inr ⟨e', hf _ _ hfe, h⟩
  | .app m a b, x, h => by
    rcases hfe : f (.app m a b) with _ | e'
    · simp only [mapExpr, hfe, LocExpr.hfvs, List.mem_append] at h ⊢
      rcases h with h | h
      · exact (LocExpr.hfvs_mapExpr f R hf a x h).imp_left .inl
      · exact (LocExpr.hfvs_mapExpr f R hf b x h).imp_left .inr
    · simp only [mapExpr, hfe] at h
      exact .inr ⟨e', hf _ _ hfe, h⟩
  | .ite m c t e, x, h => by
    rcases hfe : f (.ite m c t e) with _ | e'
    · simp only [mapExpr, hfe, LocExpr.hfvs, List.mem_append] at h ⊢
      rcases h with (h | h) | h
      · exact (LocExpr.hfvs_mapExpr f R hf c x h).imp_left (.inl ∘ .inl)
      · exact (LocExpr.hfvs_mapExpr f R hf t x h).imp_left (.inl ∘ .inr)
      · exact (LocExpr.hfvs_mapExpr f R hf e x h).imp_left .inr
    · simp only [mapExpr, hfe] at h
      exact .inr ⟨e', hf _ _ hfe, h⟩
  | .eq m a b, x, h => by
    rcases hfe : f (.eq m a b) with _ | e'
    · simp only [mapExpr, hfe, LocExpr.hfvs, List.mem_append] at h ⊢
      rcases h with h | h
      · exact (LocExpr.hfvs_mapExpr f R hf a x h).imp_left .inl
      · exact (LocExpr.hfvs_mapExpr f R hf b x h).imp_left .inr
    · simp only [mapExpr, hfe] at h
      exact .inr ⟨e', hf _ _ hfe, h⟩
/-- A variable the erasure of the read of a mapped location reads is read by the location, or by
a replacement `f` produces. -/
theorem Location.hfvs_mapLocExprsIn {rd : ReadsOf} (f : Expr → Option Expr) (R : List Expr)
    (hf : ∀ e e', f e = some e' → e' ∈ R) :
    ∀ (l : Location) (x : Core.CoreIdent), x ∈ Location.hfvs (mapLocExprsIn f l) .current rd →
      x ∈ Location.hfvs l .current rd ∨ ∃ r ∈ R, x ∈ LocExpr.hfvs r .current rd
  | .var y, x, h => .inl (by simpa [mapLocExprsIn] using h)
  | .field r fl, x, h => by
    simp only [mapLocExprsIn, Location.hfvs, List.mem_cons] at h ⊢
    rcases h with h | h
    · exact .inl (.inl h)
    · exact (LocExpr.hfvs_mapExpr f R hf r x h).imp_left .inr
  | .elem a i, x, h => by
    simp only [mapLocExprsIn, Location.hfvs, List.mem_cons, List.mem_append] at h ⊢
    rcases h with h | h | h
    · exact .inl (.inl h)
    · exact (LocExpr.hfvs_mapExpr f R hf a x h).imp_left (.inr ∘ .inl)
    · exact (LocExpr.hfvs_mapExpr f R hf i x h).imp_left (.inr ∘ .inr)
  | .stateAt e l, x, h => .inl (by simpa [mapLocExprsIn] using h)
end

/-- A variable the erasure of an expression with variables substituted reads is read by the
expression, or by a substituted expression. -/
theorem substFvars_hfvs {rd : ReadsOf} (σ : List (String × Expr)) (e : Expr) :
    ∀ x ∈ LocExpr.hfvs (substFvars σ e) .current rd,
      x ∈ LocExpr.hfvs e .current rd ∨ ∃ p ∈ σ, x ∈ LocExpr.hfvs p.2 .current rd := by
  intro x hx
  have hlk : ∀ (l : List (String × Expr)) (n : String) (e' : Expr), l.lookup n = some e' →
      ∃ p ∈ l, p.2 = e' := by
    intro l
    induction l with
    | nil => intro n e' h; simp [List.lookup] at h
    | cons q l ih =>
      intro n e' h
      simp only [List.lookup] at h
      split at h
      · exact ⟨q, .head _, Option.some.inj h⟩
      · obtain ⟨p, hp, he⟩ := ih n e' h
        exact ⟨p, .tail _ hp, he⟩
  rcases LocExpr.hfvs_mapExpr _ (σ.map (·.2)) (fun e e' h => by
      split at h
      · obtain ⟨p, hp, he⟩ := hlk σ _ _ h
        exact List.mem_map.2 ⟨p, hp, he⟩
      · cases h) e x hx with h | ⟨r, hr, hxr⟩
  · exact .inl h
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr
    exact .inr ⟨p, hp, hxr⟩

/-- The variables the erasure of a conjunction reads are those of its conjuncts, when the
conjunction `Bool.And` reads none. -/
theorem conjoin_hfvs {rd : ReadsOf} (hand : rd (.op "Bool.And") = [] := by rfl) :
    ∀ (es : List Expr) {p : Expr}, conjoin es = some p →
    ∀ x ∈ LocExpr.hfvs p .current rd, ∃ e ∈ es, x ∈ LocExpr.hfvs e .current rd
  | [], _, h => by cases h
  | e :: es, p, h => by
    simp only [conjoin, Option.some.injEq] at h
    subst h
    have hf : ∀ (acc : Expr) (l : List Expr), ∀ x ∈ LocExpr.hfvs (l.foldl mkAnd acc) .current rd,
        x ∈ LocExpr.hfvs acc .current rd ∨ ∃ e ∈ l, x ∈ LocExpr.hfvs e .current rd := by
      intro acc l
      induction l generalizing acc with
      | nil => intro x hx; exact .inl hx
      | cons a l ih =>
        intro x hx
        rcases ih _ x hx with h | ⟨e', he', hx'⟩
        · simp only [mkAnd, mkApp, List.foldl_cons, List.foldl_nil, LocExpr.hfvs,
            List.map_nil, List.nil_append, List.mem_append, hand] at h
          rcases h with h | h
          · exact .inl h
          · exact .inr ⟨a, .head _, h⟩
        · exact .inr ⟨e', .tail _ he', hx'⟩
    intro x hx
    rcases hf e es x hx with h | ⟨e', he', hx'⟩
    · exact ⟨e, .head _, h⟩
    · exact ⟨e', .tail _ he', hx'⟩
mutual
/-- A variable the erasure of a mapped expression without a time binder reads is read by the
expression, as a variable that `f` does not replace or as the heap, or by a replacement `f`
produces. -/
theorem LocExpr.hfvs_mapExpr' (f : Expr → Option Expr) (R : List Expr) (Pf : Core.CoreIdent → Prop)
    (hf : ∀ e e', f e = some e' → e' ∈ R)
    (hP : ∀ m y ty, f (.read m (.var y) ty) = none → Pf y) :
    ∀ (e : Expr) (x : Core.CoreIdent), e.timePure = true →
      x ∈ LocExpr.hfvs (mapExpr f e) →
      (x ∈ LocExpr.hfvs e ∧ (x = heapIdent ∨ Pf x)) ∨ ∃ r ∈ R, x ∈ LocExpr.hfvs r
  | .const m c, x, ho, h => by
    rcases hfe : f (.const m c) with _ | e'
    · simp [mapExpr, hfe, LocExpr.hfvs] at h
    · simp only [mapExpr, hfe] at h
      exact .inr ⟨e', hf _ _ hfe, h⟩
  | .op m o ty, x, ho, h => by
    rcases hfe : f (.op m o ty) with _ | e'
    · simp [mapExpr, hfe, LocExpr.hfvs] at h
    · simp only [mapExpr, hfe] at h
      exact .inr ⟨e', hf _ _ hfe, h⟩
  | .bvar m i, x, ho, h => by
    rcases hfe : f (.bvar m i) with _ | e'
    · simp [mapExpr, hfe, LocExpr.hfvs] at h
    · simp only [mapExpr, hfe] at h
      exact .inr ⟨e', hf _ _ hfe, h⟩
  | .read m l ty, x, ho, h => by
    rcases hfe : f (.read m l ty) with _ | e'
    · simp only [mapExpr, hfe, LocExpr.hfvs] at h ⊢
      exact Location.hfvs_mapLocExprsIn' f R Pf hf hP l (fun y hy => hP m y ty (hy ▸ hfe)) x ho h
    · simp only [mapExpr, hfe] at h
      exact .inr ⟨e', hf _ _ hfe, h⟩
  | .abs m n ty b, x, ho, h => by
    rcases hfe : f (.abs m n ty b) with _ | e'
    · simp only [mapExpr, hfe, LocExpr.hfvs] at h ⊢
      exact LocExpr.hfvs_mapExpr' f R Pf hf hP b x ho h
    · simp only [mapExpr, hfe] at h
      exact .inr ⟨e', hf _ _ hfe, h⟩
  | .quant m k n ty tr b, x, ho, h => by
    simp only [LocExpr.timePure, Bool.and_eq_true] at ho
    rcases hfe : f (.quant m k n ty tr b) with _ | e'
    · simp only [mapExpr, hfe, LocExpr.hfvs, List.mem_append, Cortex.noReads_apply, List.map_nil,
        List.append_nil] at h ⊢
      rcases h with h | h
      · exact (LocExpr.hfvs_mapExpr' f R Pf hf hP tr x ho.1 h).imp_left
          (fun hh => ⟨.inl hh.1, hh.2⟩)
      · exact (LocExpr.hfvs_mapExpr' f R Pf hf hP b x ho.2 h).imp_left
          (fun hh => ⟨.inr hh.1, hh.2⟩)
    · simp only [mapExpr, hfe] at h
      exact .inr ⟨e', hf _ _ hfe, h⟩
  | .app m a b, x, ho, h => by
    simp only [LocExpr.timePure, Bool.and_eq_true] at ho
    rcases hfe : f (.app m a b) with _ | e'
    · simp only [mapExpr, hfe, LocExpr.hfvs, List.mem_append] at h ⊢
      rcases h with h | h
      · exact (LocExpr.hfvs_mapExpr' f R Pf hf hP a x ho.1 h).imp_left
          (fun hh => ⟨.inl hh.1, hh.2⟩)
      · exact (LocExpr.hfvs_mapExpr' f R Pf hf hP b x ho.2 h).imp_left
          (fun hh => ⟨.inr hh.1, hh.2⟩)
    · simp only [mapExpr, hfe] at h
      exact .inr ⟨e', hf _ _ hfe, h⟩
  | .ite m c t e, x, ho, h => by
    simp only [LocExpr.timePure, Bool.and_eq_true] at ho
    rcases hfe : f (.ite m c t e) with _ | e'
    · simp only [mapExpr, hfe, LocExpr.hfvs, List.mem_append] at h ⊢
      rcases h with (h | h) | h
      · exact (LocExpr.hfvs_mapExpr' f R Pf hf hP c x ho.1.1 h).imp_left
          (fun hh => ⟨.inl (.inl hh.1), hh.2⟩)
      · exact (LocExpr.hfvs_mapExpr' f R Pf hf hP t x ho.1.2 h).imp_left
          (fun hh => ⟨.inl (.inr hh.1), hh.2⟩)
      · exact (LocExpr.hfvs_mapExpr' f R Pf hf hP e x ho.2 h).imp_left
          (fun hh => ⟨.inr hh.1, hh.2⟩)
    · simp only [mapExpr, hfe] at h
      exact .inr ⟨e', hf _ _ hfe, h⟩
  | .eq m a b, x, ho, h => by
    simp only [LocExpr.timePure, Bool.and_eq_true] at ho
    rcases hfe : f (.eq m a b) with _ | e'
    · simp only [mapExpr, hfe, LocExpr.hfvs, List.mem_append] at h ⊢
      rcases h with h | h
      · exact (LocExpr.hfvs_mapExpr' f R Pf hf hP a x ho.1 h).imp_left
          (fun hh => ⟨.inl hh.1, hh.2⟩)
      · exact (LocExpr.hfvs_mapExpr' f R Pf hf hP b x ho.2 h).imp_left
          (fun hh => ⟨.inr hh.1, hh.2⟩)
    · simp only [mapExpr, hfe] at h
      exact .inr ⟨e', hf _ _ hfe, h⟩
/-- A variable the erasure of the read of a mapped location without a time binder reads is read by
the location, as a variable that `f` does not replace or as the heap, or by a replacement `f`
produces. -/
theorem Location.hfvs_mapLocExprsIn' (f : Expr → Option Expr) (R : List Expr)
    (Pf : Core.CoreIdent → Prop) (hf : ∀ e e', f e = some e' → e' ∈ R)
    (hP : ∀ m y ty, f (.read m (.var y) ty) = none → Pf y) :
    ∀ (l : Location), (∀ y, l = .var y → Pf y) → ∀ (x : Core.CoreIdent),
      l.timePure = true → x ∈ Location.hfvs (mapLocExprsIn f l) →
      (x ∈ Location.hfvs l ∧ (x = heapIdent ∨ Pf x)) ∨ ∃ r ∈ R, x ∈ LocExpr.hfvs r
  | .var y, hl, x, _, h => by
    simp only [mapLocExprsIn, Location.hfvs, List.mem_singleton] at h ⊢
    subst h
    exact .inl ⟨rfl, .inr (hl _ rfl)⟩
  | .field r fl, _, x, ho, h => by
    simp only [mapLocExprsIn, Location.hfvs, List.mem_cons] at h ⊢
    rcases h with h | h
    · exact .inl ⟨.inl h, .inl h⟩
    · exact (LocExpr.hfvs_mapExpr' f R Pf hf hP r x ho h).imp_left
        (fun hh => ⟨.inr hh.1, hh.2⟩)
  | .elem a i, _, x, ho, h => by
    simp only [Location.timePure, Bool.and_eq_true] at ho
    simp only [mapLocExprsIn, Location.hfvs, List.mem_cons, List.mem_append] at h ⊢
    rcases h with h | h | h
    · exact .inl ⟨.inl h, .inl h⟩
    · exact (LocExpr.hfvs_mapExpr' f R Pf hf hP a x ho.1 h).imp_left
        (fun hh => ⟨.inr (.inl hh.1), hh.2⟩)
    · exact (LocExpr.hfvs_mapExpr' f R Pf hf hP i x ho.2 h).imp_left
        (fun hh => ⟨.inr (.inr hh.1), hh.2⟩)
  | .stateAt _ _, _, _, ho, _ => by simp [Location.timePure] at ho
end

/-- A variable the erasure of an expression without a time binder, with variables substituted, reads
is read by the expression, as the heap or as a variable `σ` does not replace, or by a substituted
expression. -/
theorem substFvars_hfvs' (σ : List (String × Expr)) (e : Expr) (ho : e.timePure = true) :
    ∀ x ∈ LocExpr.hfvs (substFvars σ e),
      (x ∈ LocExpr.hfvs e ∧ (x = heapIdent ∨ σ.lookup x.name = none)) ∨
        ∃ p ∈ σ, x ∈ LocExpr.hfvs p.2 := by
  intro x hx
  have hlk : ∀ (l : List (String × Expr)) (n : String) (e' : Expr), l.lookup n = some e' →
      ∃ p ∈ l, p.2 = e' := by
    intro l
    induction l with
    | nil => intro n e' h; simp [List.lookup] at h
    | cons q l ih =>
      intro n e' h
      simp only [List.lookup] at h
      split at h
      · exact ⟨q, .head _, Option.some.inj h⟩
      · obtain ⟨p, hp, he⟩ := ih n e' h
        exact ⟨p, .tail _ hp, he⟩
  rcases LocExpr.hfvs_mapExpr' _ (σ.map (·.2)) (fun y => σ.lookup y.name = none)
      (fun e e' h => by
        split at h
        · obtain ⟨p, hp, he⟩ := hlk σ _ _ h
          exact List.mem_map.2 ⟨p, hp, he⟩
        · cases h)
      (fun m y ty h => by simpa using h) e x ho hx with h | ⟨r, hr, hxr⟩
  · exact .inl h
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr
    exact .inr ⟨p, hp, hxr⟩


/-- The variables the erasure of a constraint conjoined with the allocation of the value of a class
(`compositeAllocT`) reads are the constraint's, `$heap`, and the binder. -/
theorem hfvs_classAlloc (a : Expr) (base : LTy) (b : String) :
    ∀ y ∈ LocExpr.hfvs (andT a (compositeAllocT base (mkFvar b))),
      y ∈ LocExpr.hfvs a ∨ y = ident heapVar ∨ y.name = b := by
  intro y hy
  have hop : LocExpr.hfvs ((Lambda.boolAndFunc (T := Core.CoreLParams)).opExprL (L := Location)) =
      [] := rfl
  simp only [andT, compositeAllocT, apiCall, LExpr.mkApp, mkFvar,
    hop,
    LocExpr.hfvs, Location.hfvs, StateLabel.ident_current, List.nil_append, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, noReads_apply, List.map_nil] at hy
  rcases hy with h | h | h <;>
    first | exact .inl h | exact .inr (.inl h) | exact .inr (.inr (by rw [h]))

/-- The predicates of the constrained types of the relation of a program the pass accepts name,
of the names with the prefix `$heap`, only `$heap`, and those of its constrained types none, on an
expression that names none. -/
theorem run_predOff {Γ Γ' : UnorderedProgram} (hrun : run Γ = .ok Γ') : PredOff Γ := by
  have hraw : ∀ (n : String) (e : Expr) (b : Bool) (p : Expr), pred Γ.constrained n e b = some p →
      ExprOffHeap (eraseExpr Γ e) → ExprOffHeap (eraseExpr Γ p) := by
    intro n e b p hp he x ty hx
    have hxp := LocExpr.freeVars_lower Γ p x ty hx
    obtain ⟨a, ha, hya⟩ := conjoin_hfvs
      (UnorderedProgram.sfReads_eq_nil_of_not_plain (run_sfNamesPlain hrun) (by decide)) _ hp x hxp
    obtain ⟨⟨fr, ae⟩, ha', rfl⟩ := List.mem_map.mp ha
    obtain ⟨c, hc, hae⟩ := atomsFuel_mem Γ.constrained e _ n _ (List.mem_filter.mp ha').1
    simp only at hae
    subst hae
    rcases substFvars_hfvs _ _ _ hya with h | ⟨q, hq, hx'⟩
    · have hcc := run_constraintsClosed hrun c hc
      exact hcc.1 x h ▸ hcc.2.1
    · simp only [List.mem_singleton] at hq
      subst hq
      obtain ⟨t, ht⟩ := LocExpr.hfvs_freeVars_lower Γ e x hx'
      exact he x t ht
  have hheap : ∀ y : Core.CoreIdent, y = heapIdent →
    (stampVar? y.name).any pfx.isPrefixOf = false := by
    rintro y rfl; rw [stampVar?_of_ne_oldIdent (ne_oldIdent_of_oldOf rfl)]; rfl
  have hunres : ∀ (n : String) (e : Expr) (b : Bool) (p : Expr),
      pred (semConstrained (Program.unordered Γ).ctx) n e b = some p → e.timePure = true →
      ExprUnres (eraseExpr Γ e) → ExprUnres (eraseExpr Γ p) := by
    intro n e b p hp ho he x ty hx
    have hpo := pred_timePure (fun _ h => timePure_semConstrained (run_constraintsClosed hrun) h)
      hp ho
    rcases LocExpr.hfvs_rd_sub_pure Γ.sfReads p x hpo (LocExpr.freeVars_lower Γ p x ty hx)
      with hxp | ⟨m, hxm⟩
    rotate_left
    · rw [stampVar?_of_ne_oldIdent (run_sfReadsNoOld hrun m x hxm)]; rfl
    obtain ⟨a, ha, hya⟩ := conjoin_hfvs rfl _ hp x hxp
    obtain ⟨⟨fr, ae⟩, ha', rfl⟩ := List.mem_map.mp ha
    obtain ⟨c, hc, hae⟩ := atomsFuel_mem _ e _ n _ (List.mem_filter.mp ha').1
    simp only at hae
    subst hae
    rcases substFvars_hfvs' _ _ (timePure_semConstrained (run_constraintsClosed hrun) hc) _ hya
      with ⟨h, hl⟩ | ⟨q, hq, hx'⟩
    · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
      have hoff : x ∈ LocExpr.hfvs c₀.constraint →
          (stampVar? x.name).any pfx.isPrefixOf = false := fun h =>
        (reservedName_eq_false (run_reserved_off hrun _ (List.mem_append_right _
          (List.mem_flatMap.2 ⟨c₀, hc₀, List.mem_map.2 ⟨x, List.mem_cons_of_mem _ h, rfl⟩⟩)))).2.2
      split at h
      · rename_i hk
        rcases hfvs_classAlloc _ _ _ _ h with h | h | h
        · exact hoff h
        · exact hheap x (h.trans heapIdent_eq.symm)
        · rcases hl with hl | hl
          · exact hheap x hl
          · simp [hk, List.lookup, h] at hl
      · exact hoff h
    · simp only [List.mem_singleton] at hq
      subst hq
      obtain ⟨t, ht⟩ := LocExpr.hfvs_freeVars_lower Γ e x (LocExpr.hfvs_noReads_sub _ e _ _ hx')
      exact he x t ht
  refine ⟨fun n e b p hp he x ty hx => ?_, hraw, fun _ _ _ _ hp he =>
    pred_timePure (fun _ h => timePure_semConstrained (run_constraintsClosed hrun) h) hp he, hunres⟩
  rcases LocExpr.hfvs_rd_sub Γ.sfReads p _ x (LocExpr.freeVars_lower Γ p x ty hx) with hxp | hxp
  rotate_left
  · exact (run_sfReadsOK hrun).callRead hxp
  obtain ⟨a, ha, hya⟩ := conjoin_hfvs rfl _ hp x hxp
  obtain ⟨⟨fr, ae⟩, ha', rfl⟩ := List.mem_map.mp ha
  obtain ⟨c, hc, hae⟩ := atomsFuel_mem _ e _ n _ (List.mem_filter.mp ha').1
  simp only at hae
  subst hae
  rcases substFvars_hfvs' _ _ (timePure_semConstrained (run_constraintsClosed hrun) hc) _ hya
    with ⟨h, hl⟩ | ⟨q, hq, hx'⟩
  · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
    have hoff : x ∈ LocExpr.hfvs c₀.constraint → ¬ pfx.isPrefixOf x.name := fun h =>
      run_names_off hrun _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨c₀, hc₀,
        List.mem_map.2 ⟨x, List.mem_cons_of_mem _ h, rfl⟩⟩))
    split at h
    · rename_i hk
      rcases hfvs_classAlloc _ _ _ _ h with h | h | h
      · exact .inl (hoff h)
      · exact .inr h
      · rcases hl with hl | hl
        · exact .inr (hl.trans (by simp [heapIdent, ident, heapVar, readHeapVar]))
        · simp [hk, List.lookup, h] at hl
    · exact .inl (hoff h)
  · simp only [List.mem_singleton] at hq
    subst hq
    obtain ⟨t, ht⟩ := LocExpr.hfvs_freeVars_lower Γ e x (LocExpr.hfvs_noReads_sub _ e _ _ hx')
    exact .inl (he x t ht)

/-- A constraint check on an expression whose erasure names no variable with the prefix
`$heap`, without a time binder, is a check that names none, when the predicates name none
(`PredOff`). -/
theorem checkOf_chk {Γ : UnorderedProgram} (hp : PredOff Γ) {assert : Bool} {t : String}
    {e : Expr} {md : MD} (he : ExprOffHeap (eraseExpr Γ e)) (hpe : e.timePure = true)
    (hu : ExprUnres (eraseExpr Γ e)) :
    ∀ c ∈ checkOf (Program.unordered Γ).ctx assert t e md, ChkCmd Γ (.cmd c) := by
  intro c hc
  simp only [checkOf] at hc
  split at hc
  · cases hc
  · rename_i q hq
    have hq' := hp.1 t e assert q hq he
    split at hc <;> simp only [List.mem_singleton] at hc <;> subst hc
    · exact ⟨_, _, _, .inl rfl, hq', hp.2.2.2 t e assert q hq hpe hu⟩
    · exact ⟨_, _, _, .inr rfl, hq', hp.2.2.2 t e assert q hq hpe hu⟩

/-- The temporaries of the lowering of the body `b`, with their types. -/
@[expose] def bodyTemps (Γ : UnorderedProgram) (b : Body) : List (String × LMonoTy) :=
  (b.cfg.blocks.flatMap fun (_, blk) => blk.cmds.flatMap (temps Γ)).eraseDups


/-- The output's frame `fr'` runs the lowering of the body of the input's frame `fr`, with the
inputs `refIns` assumed safe at entry and the parameters `refPars` with safety facts, at their
erased types: it has the input's `throws` clause and checks of a normal return, and constrained
variables that agree with the input's off the heap's names. The input's body names no variable
with the prefix `$heap`, and declares a variable that has a safety fact in the body
(`bodyRefVars`) only at a type that erases to the type the body gives it there. -/
structure FrameRel (Γ Γ' : UnorderedProgram)
    (refIns refPars : List (Core.Expression.Ident × LMonoTy)) (fr fr' : Fr) : Prop where
  lower : lowerBody Γ refIns refPars fr.body = .ok fr'.body
  throws : fr'.throws = fr.throws
  vars : VarsAgree fr'.vars fr.vars
  exits : fr'.exits = fr.exits
  exitsChk : ∀ c ∈ fr.exits, ChkCmd Γ (.cmd c)
  cmdsOff : ∀ lb ∈ fr.body.cfg.blocks, ∀ c ∈ lb.2.cmds, CmdOff Γ c
  gotoOff : ∀ lb ∈ fr.body.cfg.blocks, ∀ e lt lf md, lb.2.transfer = .condGoto e lt lf md →
    ExprOffHeap (eraseExpr Γ e)
  bindersOff : ∀ h ∈ fr.body.handlers, ¬ pfx.isPrefixOf h.binder.name
  initsTyped : ∀ lb ∈ fr.body.cfg.blocks, ∀ x t e md, IRCmd.cmd (.init x t e md) ∈ lb.2.cmds →
    ∀ m, (bodyRefVars Γ refPars fr.body).lookup x.name = some m → safeMono? Γ t = some m

/-- Every variable that the store `σ` binds and that `ann` gives a type holds a value of that
type. -/
@[expose] def TypedStore (f : Fac) (ann : Core.Expression.Ident → Option LMonoTy) (σ : Store) :
    Prop :=
  ∀ x v m, σ x = some v → ann x = some m → IsOfTy f v m

/-- The input's state `s` is related to the output's `s'` for the running body's temporaries `ts`,
variables with safety facts `rv` and declared types `ann`: `StateRel`, the input's state is safe
in the factory `f` and its heap is a heap, each variable of `rv` holds a value of the first type
`rv` gives it, one with a safety fact (`hasSafeT`), every declared variable holds a value of its
type, the input's store binds no name with the prefix `$heap`, and the fields of the objects of
the input's heap meet their constraints (`HeapConstrained`). -/
structure SRel (Γ : UnorderedProgram) (f : Fac) (ann : Core.Expression.Ident → Option LMonoTy)
    (ts : List (String × LMonoTy)) (rv : List (String × LMonoTy)) (s s' : CState) : Prop where
  rel : StateRel Γ ts s s'
  safe : s.Safe (Program.unordered Γ).ctx f
  heapTy : IsOfTy f s.heap heapTy
  refs : ∀ y m, rv.lookup y = some m → hasSafeT m = true ∧
    ∀ v, s.env.store (ident y) = some v → IsOfTy f v m
  typed : TypedStore f ann s.env.store
  noHeap : ∀ y : Core.Expression.Ident, pfx.isPrefixOf y.name → s.env.store y = none
  constrained : HeapConstrained (Program.unordered Γ).ctx f s.heap

/-- The output's commands `post` run from `s'` back to `s'`, their events assumptions that hold
and assertions. -/
@[expose] def PostOK (Γ' : UnorderedProgram) (post : List IRCmd) (s' : CState) : Prop :=
  ∃ evp, RunsNormally (Program.unordered Γ').ctx s' post s' evp ∧
    HTrace [] evp

/-- The command `c` is a call or a virtual call. -/
@[expose] def CallCmd (c : IRCmd) : Prop :=
  (∃ lhs n args md, c = .call lhs n args md) ∨
    ∃ lhs o m args md, c = .virtualCall lhs o m args md

/-- The remaining commands `rest` of the input's block and `rest'` of the output's: each command
of the input with its checks for the constrained variables `vars`, and its lowering with the
checks for `vars'`, a call followed by checks the output shares once the call steps, or once a call
of the unwrap of a nullable reference fails its precondition; each lowered command, allocation of
an object or an array, call and throw of the input satisfies `K`. A field write and an
allocation of an object follow their checks, which the output shares, and are related to their
lowerings without these checks. -/
inductive Rest (Γ Γ' : UnorderedProgram) (vars vars' : List (String × String))
    (ts : List (String × LMonoTy)) (rv : List (String × LMonoTy)) (K : IRCmd → Prop) :
    List IRCmd → List IRCmd → Prop where
  | nil : Rest Γ Γ' vars vars' ts rv K [] []
  | check {c rest rest'} : ChkCmd Γ c → Rest Γ Γ' vars vars' ts rv K rest rest' →
      Rest Γ Γ' vars vars' ts rv K (c :: rest) (c :: rest')
  | lowered {c₀ cs rest rest'} : K c₀ → LocalCmd c₀ → CmdOff Γ c₀ → (∀ p ∈ temps Γ c₀, p ∈ ts) →
      lowerCmd Γ rv c₀ = .ok cs → Rest Γ Γ' vars vars' ts rv K rest rest' →
      Rest Γ Γ' vars vars' ts rv K (checkedCmd (Program.unordered Γ).ctx vars c₀ ++ rest)
        (cs.flatMap (checkedCmd (Program.unordered Γ').ctx vars') ++ rest')
  | write {o r e md d rest rest'} : K (.writeField o r e md) → CmdOff Γ (.writeField o r e md) →
      Γ.findField? r = some d → Rest Γ Γ' vars vars' ts rv K rest rest' →
      Rest Γ Γ' vars vars' ts rv K (.writeField o r e md :: rest)
        (checkedCmd (Program.unordered Γ').ctx vars' (writeSet Γ r d o e md) ++ rest')
  | new {x c inits md cs rest rest'} : K (.new x c inits md) → ¬ pfx.isPrefixOf x.name →
      CmdOff Γ (.new x c inits md) →
      lowerCmd Γ rv (.new x c inits md) = .ok ((newChecks Γ c inits md).map .cmd ++ cs) →
      (∀ rd ∈ newFields Γ c, ∀ e, inits.lookup rd.1 = some e →
        ∀ y ty, (y, ty) ∈ (eraseExpr Γ e).freeVars → ¬ pfx.isPrefixOf y.name ∧ y ≠ x) →
      Rest Γ Γ' vars vars' ts rv K rest rest' →
      Rest Γ Γ' vars vars' ts rv K (.new x c inits md :: rest)
        (cs.flatMap (checkedCmd (Program.unordered Γ').ctx vars') ++ rest')
  | newArray {x ety n md cs rest rest'} : K (.newArray x ety n md) → ¬ pfx.isPrefixOf x.name →
      (lenVar, .int) ∈ ts → CmdOff Γ (.newArray x ety n md) →
      lowerCmd Γ rv (.newArray x ety n md) = .ok cs → Rest Γ Γ' vars vars' ts rv K rest rest' →
      Rest Γ Γ' vars vars' ts rv K (.newArray x ety n md :: rest)
        (cs.flatMap (checkedCmd (Program.unordered Γ').ctx vars') ++ rest')
  | call {c post post' rest rest'} : K c → CallCmd c → CmdOff Γ c → (∀ c ∈ post, ChkCmd Γ c) →
      (∀ s s₁ evs, EvalIRCmd (Program.unordered Γ).ctx s c s₁ evs → post' = post) →
      (∀ lhs args md, c = .call lhs nullableValueName args md → post' = post) →
      Rest Γ Γ' vars vars' ts rv K rest rest' →
      Rest Γ Γ' vars vars' ts rv K (c :: post ++ rest) (c :: post' ++ rest')
  | throw {e md rest rest'} : K (.throw e md) → CmdOff Γ (.throw e md) →
      Rest Γ Γ' vars vars' ts rv K rest rest' →
      Rest Γ Γ' vars vars' ts rv K (.throw e md :: rest) (.throw e md :: rest')


/-- The commands of the body `b`. -/
@[expose] def bodyCmds (b : Body) : List IRCmd := b.cfg.blocks.flatMap fun (_, blk) => blk.cmds

/-- The condition of a conditional jump names no variable with the prefix `$heap` once erased. -/
@[expose] def TrOff (Γ : UnorderedProgram) (tr : TransferCmd Label CortexExpression) : Prop :=
  ∀ e lt lf md, tr = .condGoto e lt lf md → ExprOffHeap (eraseExpr Γ e)

/-- The input's configuration `c` is related to the output's `c'` in the running frame `fr` and
its lowering `fr'`: the CFGs of the frames (`Fr.cfg`), the same block, related states (`SRel`)
whose input state records no exception but in a `raised` configuration, and in a block the
remaining commands related (`Rest`), after checks of the input that the output runs too (`tl`)
and before the output's commands `post` that follow them; the same exception, a safe object. -/
@[expose] def CfgRel (Γ Γ' : UnorderedProgram) (f : Fac)
    (refPars : List (Core.Expression.Ident × LMonoTy))
    (ann : Core.Expression.Ident → Option LMonoTy) (fr fr' : Fr) : CConfig → CConfig → Prop
  | .atBlock cfg t s, .atBlock cfg' t' s' => cfg = fr.cfg (Program.unordered Γ).ctx ∧
      cfg' = fr'.cfg (Program.unordered Γ').ctx ∧ t' = t ∧
      SRel Γ f ann (bodyTemps Γ fr.body) (bodyRefVars Γ refPars fr.body) s s' ∧ s.exn = none
  | .inBlock cfg t cs tr s, .inBlock cfg' t' cs' tr' s' =>
      cfg = fr.cfg (Program.unordered Γ).ctx ∧
      cfg' = fr'.cfg (Program.unordered Γ').ctx ∧ t' = t ∧
      tr' = tr ∧ TrOff Γ tr ∧
      SRel Γ f ann (bodyTemps Γ fr.body) (bodyRefVars Γ refPars fr.body) s s' ∧ s.exn = none ∧
      ∃ tl post rest rest', cs = tl ++ rest ∧ cs' = tl ++ post ++ rest' ∧
        (∀ c ∈ tl, ChkCmd Γ c) ∧ PostOK Γ' post s' ∧
        Rest Γ Γ' fr.vars fr'.vars (bodyTemps Γ fr.body) (bodyRefVars Γ refPars fr.body)
          (· ∈ bodyCmds fr.body) rest rest'
  | .returned s, .returned s' =>
      SRel Γ f ann (bodyTemps Γ fr.body) (bodyRefVars Γ refPars fr.body) s s' ∧ s.exn = none
  | .raised s v, .raised s' v' => v' = v ∧
      SRel Γ f ann (bodyTemps Γ fr.body) (bodyRefVars Γ refPars fr.body) s s' ∧
        SafeRef f s.heap v ∧ IsOfTy f v compositeTy
  | _, _ => False

end -- public section

end Cortex.HeapExplicit
