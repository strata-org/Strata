/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Analysis.WPPipelineSoundness.SimplifyTypingProc
import all Strata.Transform.Simplify
import all Strata.Transform.Simplify.Expr
import all Strata.DL.Lambda.LExprWF
import all Strata.DL.Lambda.Denote.Assumptions
import Strata.DL.Lambda.Denote.LExprAnnotated
import all Strata.DL.Lambda.Denote.LExprDenoteSubst
import Strata.Util.StringProps
import all Strata.DL.Lambda.Denote.CallOfLFuncDenote

/-! # Simplifying a lemma keeps it typed

`simplifyLemma` opens each leading universal quantifier of a lemma onto a fresh free variable
(`freshFor`, `underBinder`), simplifies what is left with `simplifyExpr`, and binds the variables
again. Over scopes declaring the opened variable at the binder's type, the opened body is typed,
so its simplification is (`CtxOK.simplifyExpr_typed`), and binding the variable again types the
result under the binder (`substFvarsLifting_typeCheck`).

Key theorems: `freshFor_not_mem`, `simplifyLemma_typed`. -/

public section

namespace Core.SimplifyTyping

open Lambda Imperative TypeSpec Simplify

/-- The candidate names of `freshFor` are distinct. -/
private theorem quantName_inj {a b : Nat}
    (h : (⟨s!"{quantVarPrefix}{a}", ()⟩ : CoreIdent) = ⟨s!"{quantVarPrefix}{b}", ()⟩) : a = b := by
  simp only [Lambda.Identifier.mk.injEq, and_true, String.append_right_inj] at h
  exact Nat.toString_injective (by simpa using h)

/-- The search of `freshFor` from candidate `n`, with `k` candidates left and every candidate
    before `n` used, ends at an unused name, when `k + n` is the number of used names. -/
private theorem freshFor_go_not_mem (used : List CoreIdent) :
    ∀ k n, k + n = used.length → (∀ m < n, (⟨s!"{quantVarPrefix}{m}", ()⟩ : CoreIdent) ∈ used) →
      freshFor.go used k n ∉ used
  | 0, n, hk, hused => fun hm => by
    simp only [freshFor.go] at hm
    have hsub : (List.range (n + 1)).map (fun m => (⟨s!"{quantVarPrefix}{m}", ()⟩ : CoreIdent))
        ⊆ used := fun y hy => by
      obtain ⟨m, hm', rfl⟩ := List.mem_map.1 hy
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 (List.mem_range.1 hm')) with h | rfl
      · exact hused m h
      · exact hm
    have hnd : ((List.range (n + 1)).map
        (fun m => (⟨s!"{quantVarPrefix}{m}", ()⟩ : CoreIdent))).Nodup :=
      List.Pairwise.map _ (fun _ _ hab h => hab (quantName_inj h)) List.nodup_range
    have hle := hnd.length_le_of_subset hsub
    simp only [List.length_map, List.length_range] at hle
    omega
  | k + 1, n, hk, hused => by
    simp only [freshFor.go]
    split
    · rename_i hc
      exact freshFor_go_not_mem used k (n + 1) (by omega) fun m hm => by
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hm) with h | rfl
        · exact hused m h
        · exact List.contains_iff_mem.1 hc
    · rename_i hc
      exact fun hm => hc (List.contains_iff_mem.2 hm)

/-- **`freshFor e` is not a free variable of `e`.** -/
theorem freshFor_not_mem (e : Expression.Expr) :
    freshFor e ∉ HasFvars.getFvars (P := Expression) e :=
  freshFor_go_not_mem _ _ 0 rfl fun _ h => absurd h (Nat.not_lt_zero _)

/-- An item `OK` over scopes is `OK` over scopes declaring its free variable alike. -/
private theorem itemOK_of_agree {C : LContext CoreLParams} {ts ts' : TypeScopes} {i : Item}
    (h : ItemOK C ts' i) (hagree : ∀ y ty, i = .fvar y ty → ts.find? y = ts'.find? y) :
    ItemOK C ts i := by
  cases i with
  | fvar y ty =>
    intro ann hann
    rw [hagree y ty rfl]
    exact h ann hann
  | _ => exact h

/-- In an expression typed with every annotated variable `x` at `aty`, every free variable is
    annotated, and `x` at `aty`. -/
private theorem fvarsAnnotated_of_items {Δ : List LMonoTy} {e : Expression.Expr} {τ : LMonoTy}
    {x : CoreIdent} {aty : LMonoTy} (hty : LExpr.HasTypeA Δ e τ)
    (h : ∀ ann, Item.fvar x (some ann) ∈ items e → ann = aty) :
    fvars_annotated_by [(x, aty)] e := by
  induction hty with
  | const | op | bvar => trivial
  | fvar =>
    rename_i y ty
    intro ty' hf
    simp only [Map.find?] at hf
    split at hf
    · rename_i hxy
      cases hf
      subst hxy
      exact h ty (List.mem_singleton_self _)
    · cases hf
  | abs _ ih => exact ih fun ann hm => h ann (by simp only [items, List.mem_append]; exact .inr hm)
  | quant _ _ ih1 ih2 =>
    exact ⟨ih1 fun ann hm => h ann (by simp only [items, List.mem_append]; exact .inl (.inr hm)),
      ih2 fun ann hm => h ann (by simp only [items, List.mem_append]; exact .inr hm)⟩
  | app _ _ ih1 ih2 | eq _ _ ih1 ih2 =>
    exact ⟨ih1 fun ann hm => h ann (by simp only [items, List.mem_append]; exact .inl hm),
      ih2 fun ann hm => h ann (by simp only [items, List.mem_append]; exact .inr hm)⟩
  | ite _ _ _ ih1 ih2 ih3 =>
    exact ⟨ih1 fun ann hm => h ann (by simp only [items, List.mem_append]; exact .inl (.inl hm)),
      ih2 fun ann hm => h ann (by simp only [items, List.mem_append]; exact .inl (.inr hm)),
      ih3 fun ann hm => h ann (by simp only [items, List.mem_append]; exact .inr hm)⟩

/-- **Simplifying under the leading universal quantifiers keeps a boolean typed** with ground
    annotations, from a `CtxOK` context. -/
private theorem simplifyLemma_go_typed {C : LContext CoreLParams} {base : Ctx} (hC : CtxOK C base) :
    ∀ (n : Nat) {ts : TypeScopes} {e : Expression.Expr}, ExprWellTyped C ts e .bool →
      OpsConsistent base.foldFactory e → annotTyVars e = [] →
      ExprWellTyped C ts (simplifyLemma.go base n e) .bool ∧
        annotTyVars (simplifyLemma.go base n e) = []
  | 0, _, _, he, ho, hg => hC.simplifyExpr_typed he ho hg
  | n + 1, ts, e, he, ho, hg => by
    cases e with
    | quant m k name ty tr body =>
      cases k with
      | exist => exact hC.simplifyExpr_typed he ho hg
      | all =>
        obtain ⟨aty, τtr, rfl, -, htr, hbody⟩ := HasTypeA.quant_inv_opt he.1
        have hit := (itemsOK_iff C ts _).2 ⟨he.2.1, he.2.2, hg⟩
        have hagt : aty.freeVars = [] := (hit (.binder aty) (by simp [items])).2
        simp only [simplifyLemma.go, underBinder]
        generalize hx : freshFor body = x
        have hxf : x ∉ HasFvars.getFvars (P := Expression) body := hx ▸ freshFor_not_mem body
        let ts' := ts.insert x (.forAll [] aty)
        have hts' : ∀ y, y ≠ x → ts'.find? y = ts.find? y := fun y hy =>
          Strata.Util.HMaps.find?_insert_ne _ _ _ _ hy
        have hx' : ts'.find? x = some (.forAll [] aty) := Strata.Util.HMaps.find?_insert_self _ _ _
        -- The opened body, typed over `ts'`.
        have hopen : ExprWellTyped C ts' (LExpr.varOpen 0 (x, some aty) body) .bool ∧
            annotTyVars (LExpr.varOpen 0 (x, some aty) body) = [] := by
          refine (itemsOK_iff C ts' _).1 ?_ |> fun h =>
            ⟨⟨varOpen_HasTypeA hbody, h.1, h.2.1⟩, h.2.2⟩
          intro i hi
          rcases items_substK 0 _ body i hi with hi | ⟨_, hi⟩
          · refine itemOK_of_agree (hit i (by simp [items, hi])) fun y ty hy => ?_
            subst hy
            exact hts' y fun he => hxf (he ▸ mem_getFvars_iff_items.2 ⟨ty, hi⟩)
          · simp only [items, List.mem_singleton] at hi
            subst hi
            exact fun ann hann => by cases hann; exact ⟨hx', hagt⟩
        obtain ⟨hty, hgt⟩ := simplifyLemma_go_typed hC n hopen.1
          (OpsConsistent_varOpen (by simp only [OpsConsistent] at ho; exact ho.2)) hopen.2
        split
        · exact ⟨he, hg⟩
        · generalize simplifyLemma.go base n (LExpr.varOpen 0 (x, some aty) body) = t at hty hgt
          have hitt := (itemsOK_iff C ts' t).2 ⟨hty.2.1, hty.2.2, hgt⟩
          have hann : fvars_annotated_by [(x, aty)] t := fvarsAnnotated_of_items hty.1
            fun ann hm => by
              have h1 := (hitt _ hm ann rfl).1
              rw [hx'] at h1
              cases h1
              rfl
          have hcl : LExpr.HasTypeA [aty]
              (LExpr.substFvarsLifting t [(x, .bvar coreLoc 0)]) .bool :=
            substFvarsLifting_typeCheck (tys := [aty]) (.cons (.bvar rfl) .nil) hann
              (HasTypeA_append_right hty.1 [aty])
          refine (itemsOK_iff C ts _).1 ?_ |> fun h => ⟨⟨.quant htr hcl, h.1, h.2.1⟩, h.2.2⟩
          intro i hi
          simp only [items, Option.toList_some, List.map_cons, List.map_nil, List.mem_append,
            List.mem_singleton] at hi
          rcases hi with (rfl | hi) | hi
          · exact hit _ (by simp [items])
          · exact hit _ (by simp [items, hi])
          · rcases items_substFvarsLifting t _ i hi with ⟨hi, hne⟩ | ⟨y, v, hy, hv⟩
            · refine itemOK_of_agree (hitt i hi) fun y ty hy => ?_
              refine (hts' y fun hyx => ?_).symm
              have h0 := hne y ty hy
              simp only [Map.find?, hyx, ↓reduceIte] at h0
              cases h0
            · simp only [Map.find?] at hy
              split at hy
              · cases hy; simp [items] at hv
              · cases hy
    | _ => exact hC.simplifyExpr_typed he ho hg

/-- **Simplifying a lemma keeps it a typed boolean with ground annotations**, from a `CtxOK`
    context, when it is operator-consistent over the fold factory. -/
theorem simplifyLemma_typed {C : LContext CoreLParams} {base : Ctx} (hC : CtxOK C base)
    {ts : TypeScopes} {e : Expression.Expr} (he : ExprWellTyped C ts e .bool)
    (ho : OpsConsistent base.foldFactory e) (hg : annotTyVars e = []) :
    ExprWellTyped C ts (simplifyLemma base e) .bool ∧ annotTyVars (simplifyLemma base e) = [] :=
  simplifyLemma_go_typed hC _ he ho hg

end Core.SimplifyTyping

end
