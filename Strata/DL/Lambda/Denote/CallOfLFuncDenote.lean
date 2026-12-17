/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import Strata.DL.Lambda.LExprWF
public import Strata.DL.Lambda.LExpr
import all Strata.DL.Lambda.LTyProps

import all Strata.DL.Lambda.Denote.LExprDenote
import all Strata.DL.Lambda.Denote.Assumptions
import all Strata.DL.Lambda.Denote.LExprDenoteSubst
import all Strata.DL.Lambda.Denote.LExprDenoteTySubst

/-!
## Factory Function Call Denotation

Properties of `callOfLFunc` (factory function applications). Proves that
denotation of a factory call equals `opInterp` applied to argument denotations.

- `callOfLFunc_denote` — denotation of a factory call equals `opInterp` applied to args
- `denote_app_chain` — denotation of an application spine is its head's denotation applied to
  the arguments' denotations
- `callOfLFunc_denoteOpen`, `denote_app_chainOpen`, `callOfLFunc_output_typeOpen`,
  `getLFuncCall_specOpen` — the same for expressions typed in a context `Δ`, under a
  bound-variable valuation of `Δ`
-/

namespace Lambda

/-- When a sort `s` decomposes as `mkArrow ret args` and as `mkArrow ret' args'`
with `args = args'`, then `applyArgs` agrees up to a cast on the return type. -/
theorem applyArgs_cast_eq
    {s : LSort} {ret ret' : LSort} {args args' : List LSort}
    (h₁ : s = LSort.mkArrow ret args)
    (h₂ : s = LSort.mkArrow ret' args')
    (h_args : args = args')
    (h_ret : ret = ret')
    -- (h_ret : SortDenote tcInterp ret = SortDenote tcInterp ret')
    (v : SortDenote tcInterp s)
    (da : HList (SortDenote tcInterp) args)
    : SortDenote.applyArgs tcInterp (cast (congrArg (SortDenote tcInterp) h₁) v) da
      = cast (congrArg (SortDenote tcInterp) h_ret.symm)
          (SortDenote.applyArgs tcInterp (cast (congrArg (SortDenote tcInterp) h₂) v) (HList.cast h_args da)) := by
  subst_vars; rfl

/-- A property of the leaf nodes of an expression: it holds of every bound variable, and of an
    inner node exactly when it holds of each of the node's children. Such a property is fixed by
    what it says of the `const`, `op` and `read` nodes. -/
structure LeafProp {T : LExprParams} (P : LExprM T → Prop) : Prop where
  bvar : ∀ m i, P (.bvar m i)
  abs : ∀ m n t b, P (.abs m n t b) = P b
  quant : ∀ m qk n t tr b, P (.quant m qk n t tr b) = (P tr ∧ P b)
  app : ∀ m a b, P (.app m a b) = (P a ∧ P b)
  ite : ∀ m c t e, P (.ite m c t e) = (P c ∧ P t ∧ P e)
  eq : ∀ m a b, P (.eq m a b) = (P a ∧ P b)

/-- Substituting for a bound variable expressions with a leaf property keeps the property. -/
theorem LeafProp.substK {T : LExprParams} {P : LExprM T → Prop} (hP : LeafProp P)
    {s : T.mono.base.Metadata → LExprM T} (hs : ∀ m, P (s m)) {k : Nat} {e : LExprM T}
    (h : P e) : P (LExpr.substK k s e) := by
  induction e generalizing k with
  | const | op | read => simpa only [LExpr.substK, LocShape.mapChildren_identifier] using h
  | bvar m i =>
    simp only [LExpr.substK]
    split
    · exact hs m
    · exact h
  | app _ _ _ ih1 ih2 | eq _ _ _ ih1 ih2 | quant _ _ _ _ _ _ ih1 ih2 =>
    simp only [LExpr.substK, hP.app, hP.eq, hP.quant] at h ⊢
    exact ⟨ih1 h.1, ih2 h.2⟩
  | abs _ _ _ _ ih => simp only [LExpr.substK, hP.abs] at h ⊢; exact ih h
  | ite _ _ _ _ ihc iht ihf =>
    simp only [LExpr.substK, hP.ite] at h ⊢
    exact ⟨ihc h.1, iht h.2.1, ihf h.2.2⟩

/-- `betaReduceK` keeps a leaf property, when the substituted expressions have it and lifting
    their bound variables keeps it. -/
theorem LeafProp.betaReduceK {T : LExprParams} {P : LExprM T → Prop} (hP : LeafProp P)
    (hlift : ∀ {e} d, P e → P (LExpr.liftBVars d e 0)) {s : T.mono.base.Metadata → LExprM T}
    (hs : ∀ m, P (s m)) {k : Nat} {e : LExprM T} (h : P e) :
    P (LExpr.betaReduceK k s e) := by
  induction e generalizing k with
  | const | op | read => simpa only [LExpr.betaReduceK, LocShape.mapChildren_identifier] using h
  | bvar m i =>
    simp only [LExpr.betaReduceK]
    split
    · exact hlift k (hs m)
    · split <;> exact hP.bvar ..
  | app _ _ _ ih1 ih2 | eq _ _ _ ih1 ih2 | quant _ _ _ _ _ _ ih1 ih2 =>
    simp only [LExpr.betaReduceK, hP.app, hP.eq, hP.quant] at h ⊢
    exact ⟨ih1 h.1, ih2 h.2⟩
  | abs _ _ _ _ ih => simp only [LExpr.betaReduceK, hP.abs] at h ⊢; exact ih h
  | ite _ _ _ _ ihc iht ihf =>
    simp only [LExpr.betaReduceK, hP.ite] at h ⊢
    exact ⟨ihc h.1, iht h.2.1, ihf h.2.2⟩

/-- `OpsConsistent F` is a leaf property. -/
theorem OpsConsistent.leafProp {T : LExprParams} {F : @Factory T} :
    LeafProp (OpsConsistent F) :=
  ⟨fun _ _ => trivial, fun _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ => rfl,
    fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- `fvars_annotated_by tyMap` is a leaf property. -/
theorem fvars_annotated_by.leafProp {T : LExprParams} [DecidableEq T.IDMeta]
    {tyMap : Map T.Identifier LMonoTy} : LeafProp (fvars_annotated_by tyMap) :=
  ⟨fun _ _ => trivial, fun _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ => rfl,
    fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- `OpsConsistent` is preserved by `substK` for arbitrary substitution,
provided the substituted expressions satisfy `OpsConsistent`. -/
theorem OpsConsistent_substK
    {F : @Factory T} {k : Nat}
    {s : T.mono.base.Metadata → LExprM T}
    {e : LExprM T}
    (h : OpsConsistent F e)
    (hs : ∀ m, OpsConsistent F (s m))
    : OpsConsistent F (LExpr.substK k s e) := OpsConsistent.leafProp.substK hs h

/-- `OpsConsistent` is preserved by `substK` when substituting a free variable. -/
theorem OpsConsistent_substK_fvar
    {F : @Factory T} {k : Nat}
    {x : Identifier T.IDMeta × Option T.mono.TypeType}
    {e : LExprM T}
    (h : OpsConsistent F e)
    : OpsConsistent F (LExpr.substK k (fun m => .read m x.fst x.snd) e) :=
  OpsConsistent_substK h (fun _ => trivial)

/-- `OpsConsistent` is preserved by `varOpen`. -/
theorem OpsConsistent_varOpen
    {F : @Factory T} {k : Nat}
    {x : Identifier T.IDMeta × Option T.mono.TypeType}
    {e : LExprM T}
    (h : OpsConsistent F e)
    : OpsConsistent F (LExpr.varOpen k x e) := by
  unfold LExpr.varOpen
  exact OpsConsistent_substK_fvar h

/-- Replacing a de Bruijn variable by a free variable preserves operator
    consistency: it rewrites only variable occurrences. -/
theorem OpsConsistentR_varOpen {T : LExprParams} {F : @Factory T}
    (x : IdentT LMonoTy T.IDMeta) :
    ∀ (k : Nat) (e : LExprM T),
      OpsConsistentR F e → OpsConsistentR F (LExpr.varOpen k x e) := by
  intro k e
  unfold LExpr.varOpen
  induction e generalizing k with
  | const _ _ => intro h; simpa using h
  | op _ _ _ => intro h; simpa using h
  | read _ _ _ => intro _; simp only [LExpr.substK_read, LocShape.mapChildren_identifier]; exact .read
  | bvar _ i =>
    intro _
    simp only [LExpr.substK]
    split
    · exact .read
    · exact .bvar
  | abs _ _ _ _ ih =>
    intro h
    simp only [LExpr.substK]
    exact .abs (ih (k + 1) (OpsConsistentR.abs_inv h))
  | quant _ _ _ _ _ _ ihtr ihb =>
    intro h
    simp only [LExpr.substK]
    obtain ⟨htr, hb⟩ := OpsConsistentR.quant_inv h
    exact .quant (ihtr (k + 1) htr) (ihb (k + 1) hb)
  | app _ _ _ ih1 ih2 =>
    intro h
    simp only [LExpr.substK]
    obtain ⟨h1, h2⟩ := OpsConsistentR.app_inv h
    exact .app (ih1 k h1) (ih2 k h2)
  | ite _ _ _ _ ihc iht ihf =>
    intro h
    simp only [LExpr.substK]
    obtain ⟨hc, ht, hf⟩ := OpsConsistentR.ite_inv h
    exact .ite (ihc k hc) (iht k ht) (ihf k hf)
  | eq _ _ _ ih1 ih2 =>
    intro h
    simp only [LExpr.substK]
    obtain ⟨h1, h2⟩ := OpsConsistentR.eq_inv h
    exact .eq (ih1 k h1) (ih2 k h2)

/-- `OpsConsistent` does not depend on the root metadata. -/
theorem OpsConsistent_replaceMetadata1 {F : @Factory T} (m : T.Metadata) {e : LExprM T}
    (h : OpsConsistent F e) : OpsConsistent F (LExpr.replaceMetadata1 m e) := by
  cases e with
  | op m' o ty =>
    -- `LFuncG.opTypeSubst` reads only the operator's type annotation.
    have hsub : ∀ fn : LFunc T, LFuncG.opTypeSubst fn (.op m o ty) = LFuncG.opTypeSubst fn (.op m' o
        ty) := by
      intro fn; unfold LFuncG.opTypeSubst; cases ty <;> rfl
    simp only [LExpr.replaceMetadata1]
    unfold OpsConsistent at h ⊢
    simp only [hsub]
    exact h
  | _ => exact h

/-- `fvars_annotated_by` does not depend on the root metadata. -/
theorem fvars_annotated_by_replaceMetadata1 {T : LExprParams} [DecidableEq T.IDMeta]
    {tyMap : Map T.Identifier LMonoTy} (m : T.Metadata) {e : LExprM T}
    (h : fvars_annotated_by tyMap e) : fvars_annotated_by tyMap (LExpr.replaceMetadata1 m e) := by
  cases e with
  | read _ _ ty => cases ty <;> exact h
  | _ => exact h

/-- `OpsConsistent` is preserved by `substFvars`, provided all substituted
values satisfy `OpsConsistent`. -/
theorem OpsConsistent_substFvars
    {F : @Factory T} [DecidableEq T.IDMeta]
    {e : LExprM T} {sm : Map T.Identifier (LExprM T)}
    (h : OpsConsistent F e)
    (hsm : ∀ k v, Map.find? sm k = some v → OpsConsistent F v)
    : OpsConsistent F (LExpr.substFvars e sm) := by
  unfold LExpr.substFvars
  split
  · exact h
  · -- non-empty case: substFvarsAux, induction on e
    rename_i hne
    suffices ∀ e, OpsConsistent F e →
        OpsConsistent F (LExpr.substFvars.substFvarsAux e sm) from this e h
    intro e' h'
    induction e' with
    | const => first | (simp only [LExpr.substFvars.substFvarsAux]; exact h') | (simp only [LExpr.substFvarsLifting.go]; exact h')
    | op => first | (simp only [LExpr.substFvars.substFvarsAux]; exact h') | (simp only [LExpr.substFvarsLifting.go]; exact h')
    | bvar => first | (simp only [LExpr.substFvars.substFvarsAux]; exact h') | (simp only [LExpr.substFvarsLifting.go]; exact h')
    | read m name ty =>
      simp only [LExpr.substFvars.substFvarsAux, LocShape.toVar?_identifier]
      split
      · next v hfind => exact OpsConsistent_replaceMetadata1 m (hsm name v hfind)
      · exact h'
    | app m e1 e2 ih1 ih2 =>
      simp only [LExpr.substFvars.substFvarsAux, OpsConsistent]
      exact ⟨ih1 h'.1, ih2 h'.2⟩
    | abs m name ty body ih =>
      simp only [LExpr.substFvars.substFvarsAux, OpsConsistent]
      exact ih h'
    | ite m c t f ihc iht ihf =>
      simp only [LExpr.substFvars.substFvarsAux, OpsConsistent]
      exact ⟨ihc h'.1, iht h'.2.1, ihf h'.2.2⟩
    | eq m e1 e2 ih1 ih2 =>
      simp only [LExpr.substFvars.substFvarsAux, OpsConsistent]
      exact ⟨ih1 h'.1, ih2 h'.2⟩
    | quant m qk name ty tr body ihtr ihbody =>
      simp only [LExpr.substFvars.substFvarsAux, OpsConsistent]
      exact ⟨ihtr h'.1, ihbody h'.2⟩

/-- `OpsConsistent` is preserved by `liftBVars`. -/
theorem OpsConsistent_liftBVars
    {F : @Factory T}
    {e : LExprM T} {n cutoff : Nat}
    (h : OpsConsistent F e)
    : OpsConsistent F (LExpr.liftBVars n e cutoff) := by
  induction e generalizing cutoff with
  | const => first | (simp only [LExpr.liftBVars]; exact h) | exact h
  | op => first | (simp only [LExpr.liftBVars]; exact h) | exact h
  | read => first | (simp only [LExpr.liftBVars, LocShape.mapChildren_identifier]; exact h) | exact h
  | bvar m i => simp only [LExpr.liftBVars]; split <;> trivial
  | app m e1 e2 ih1 ih2 =>
    simp only [LExpr.liftBVars, OpsConsistent]
    exact ⟨ih1 h.1, ih2 h.2⟩
  | abs m name ty body ih =>
    simp only [LExpr.liftBVars, OpsConsistent]
    exact ih h
  | ite m c t f ihc iht ihf =>
    simp only [LExpr.liftBVars, OpsConsistent]
    exact ⟨ihc h.1, iht h.2.1, ihf h.2.2⟩
  | eq m e1 e2 ih1 ih2 =>
    simp only [LExpr.liftBVars, OpsConsistent]
    exact ⟨ih1 h.1, ih2 h.2⟩
  | quant m qk name ty tr body ihtr ihbody =>
    simp only [LExpr.liftBVars, OpsConsistent]
    exact ⟨ihtr h.1, ihbody h.2⟩

/-- `OpsConsistent` is preserved by `betaReduceK` when the substituted expressions have it. -/
theorem OpsConsistent_betaReduceK {F : @Factory T} {k : Nat}
    {s : T.mono.base.Metadata → LExprM T} {e : LExprM T}
    (h : OpsConsistent F e) (hs : ∀ m, OpsConsistent F (s m))
    : OpsConsistent F (LExpr.betaReduceK k s e) :=
  OpsConsistent.leafProp.betaReduceK (fun _ => OpsConsistent_liftBVars) hs h

/-- `OpsConsistent` is preserved by `substFvarsLifting`, provided all substituted
values satisfy `OpsConsistent`. -/
theorem OpsConsistent_substFvarsLifting
    {F : @Factory T} [DecidableEq T.IDMeta]
    {e : LExprM T} {sm : Map T.Identifier (LExprM T)}
    (h : OpsConsistent F e)
    (hsm : ∀ k v, Map.find? sm k = some v → OpsConsistent F v)
    : OpsConsistent F (LExpr.substFvarsLifting e sm) := by
  unfold LExpr.substFvarsLifting
  split
  · exact h
  · rename_i hne
    suffices ∀ e depth, OpsConsistent F e →
        OpsConsistent F (LExpr.substFvarsLifting.go sm e depth) from this e 0 h
    intro e' depth h'
    induction e' generalizing depth with
    | const => first | (simp only [LExpr.substFvars.substFvarsAux]; exact h') | (simp only [LExpr.substFvarsLifting.go]; exact h')
    | op => first | (simp only [LExpr.substFvars.substFvarsAux]; exact h') | (simp only [LExpr.substFvarsLifting.go]; exact h')
    | bvar => first | (simp only [LExpr.substFvars.substFvarsAux]; exact h') | (simp only [LExpr.substFvarsLifting.go]; exact h')
    | read m name ty =>
      simp only [LExpr.substFvarsLifting.go, LocShape.toVar?_identifier]
      split
      · next v hfind => exact OpsConsistent_replaceMetadata1 m (OpsConsistent_liftBVars (hsm name v
          hfind))
      · exact h'
    | app m e1 e2 ih1 ih2 =>
      simp only [LExpr.substFvarsLifting.go, OpsConsistent]
      exact ⟨ih1 depth h'.1, ih2 depth h'.2⟩
    | abs m name ty body ih =>
      simp only [LExpr.substFvarsLifting.go, OpsConsistent]
      exact ih (depth + 1) h'
    | ite m c t f ihc iht ihf =>
      simp only [LExpr.substFvarsLifting.go, OpsConsistent]
      exact ⟨ihc depth h'.1, iht depth h'.2.1, ihf depth h'.2.2⟩
    | eq m e1 e2 ih1 ih2 =>
      simp only [LExpr.substFvarsLifting.go, OpsConsistent]
      exact ⟨ih1 depth h'.1, ih2 depth h'.2⟩
    | quant m qk name ty tr body ihtr ihbody =>
      simp only [LExpr.substFvarsLifting.go, OpsConsistent]
      exact ⟨ihtr (depth + 1) h'.1, ihbody (depth + 1) h'.2⟩

/-- Every element of the args list returned by `getLFuncCall.go` inherits `OpsConsistent`
from the input expression and accumulator. -/
private theorem getLFuncCall_go_OpsConsistent
    {F : @Factory T} {e : LExprM T} {acc : List (LExprM T)}
    (hOps : OpsConsistent F e)
    (hacc : ∀ a ∈ acc, OpsConsistent F a)
    : ∀ a ∈ (getLFuncCall.go e acc).2, OpsConsistent F a := by
  fun_induction getLFuncCall.go e acc with
  | case1 acc m m' e' arg1 arg2 ih =>
    -- e = .app m (.app m' e' arg1) arg2
    have hOps_inner : OpsConsistent F (.app m' e' arg1) := hOps.1
    have hOps_e' : OpsConsistent F e' := hOps_inner.1
    have hOps_arg1 : OpsConsistent F arg1 := hOps_inner.2
    have hOps_arg2 : OpsConsistent F arg2 := hOps.2
    have hacc' : ∀ a ∈ [arg1, arg2] ++ acc, OpsConsistent F a := by
      intro a ha
      simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at ha
      rcases ha with (rfl | rfl) | hmem
      · exact hOps_arg1
      · exact hOps_arg2
      · exact hacc a hmem
    exact ih hOps_e' hacc'
  | case2 acc m m' fn fnty arg1 =>
    intro a ha
    simp only [List.mem_cons, List.mem_nil_iff, or_false, List.mem_append] at ha
    rcases ha with rfl | hmem
    · exact hOps.2
    · exact hacc a hmem
  | case3 e acc => exact hacc

/-- Every argument of a `callOfLFunc` call inherits `OpsConsistent`. -/
theorem OpsConsistent_callOfLFunc_args
    {F : @Factory T} {e callee : LExprM T}
    {args : List (LExprM T)} {fn : LFunc T}
    (hOps : OpsConsistent F e)
    (hcall : FactoryG.callOfLFunc F e = some (callee, args, fn))
    : ∀ a ∈ args, OpsConsistent F a := by
  have hgl := callOfLFunc_getLFuncCall hcall
  have hargs : args = (getLFuncCall.go e []).2 := by
    simp only [getLFuncCall] at hgl; rw [hgl]
  rw [hargs]
  exact getLFuncCall_go_OpsConsistent hOps (by simp)

/-! ## `fvars_annotated_by` preservation -/

/-- `fvars_annotated_by` is preserved by `substFvars`, provided all substituted
values satisfy `fvars_annotated_by`. -/
theorem fvars_annotated_by_substFvars {T : LExprParams} [DecidableEq T.IDMeta]
    {tyMap : Map T.Identifier LMonoTy}
    {e : LExprM T} {sm : Map T.Identifier (LExprM T)}
    (h : fvars_annotated_by tyMap e)
    (hsm : ∀ k v, Map.find? sm k = some v → fvars_annotated_by tyMap v)
    : fvars_annotated_by tyMap (LExpr.substFvars e sm) := by
  unfold LExpr.substFvars
  split
  · exact h
  · rename_i hne
    suffices ∀ e, fvars_annotated_by tyMap e →
        fvars_annotated_by tyMap (LExpr.substFvars.substFvarsAux e sm) from this e h
    intro e' h'
    induction e' with
    | const => first | (simp only [LExpr.substFvars.substFvarsAux]; exact h') | (simp only [LExpr.substFvarsLifting.go]; exact h')
    | op => first | (simp only [LExpr.substFvars.substFvarsAux]; exact h') | (simp only [LExpr.substFvarsLifting.go]; exact h')
    | bvar => first | (simp only [LExpr.substFvars.substFvarsAux]; exact h') | (simp only [LExpr.substFvarsLifting.go]; exact h')
    | read m name ty =>
      simp only [LExpr.substFvars.substFvarsAux, LocShape.toVar?_identifier]
      split
      · next v hfind => exact fvars_annotated_by_replaceMetadata1 m (hsm name v hfind)
      · exact h'
    | app m e1 e2 ih1 ih2 =>
      simp only [LExpr.substFvars.substFvarsAux, fvars_annotated_by]
      exact ⟨ih1 h'.1, ih2 h'.2⟩
    | abs m name ty body ih =>
      simp only [LExpr.substFvars.substFvarsAux, fvars_annotated_by]
      exact ih h'
    | ite m c t f ihc iht ihf =>
      simp only [LExpr.substFvars.substFvarsAux, fvars_annotated_by]
      exact ⟨ihc h'.1, iht h'.2.1, ihf h'.2.2⟩
    | eq m e1 e2 ih1 ih2 =>
      simp only [LExpr.substFvars.substFvarsAux, fvars_annotated_by]
      exact ⟨ih1 h'.1, ih2 h'.2⟩
    | quant m qk name ty tr body ihtr ihbody =>
      simp only [LExpr.substFvars.substFvarsAux, fvars_annotated_by]
      exact ⟨ihtr h'.1, ihbody h'.2⟩

/-- `fvars_annotated_by` is preserved by `liftBVars`. -/
theorem fvars_annotated_by_liftBVars {T : LExprParams} [DecidableEq T.IDMeta]
    {tyMap : Map T.Identifier LMonoTy}
    {e : LExprM T} {n cutoff : Nat}
    (h : fvars_annotated_by tyMap e)
    : fvars_annotated_by tyMap (LExpr.liftBVars n e cutoff) := by
  induction e generalizing cutoff with
  | const => first | (simp only [LExpr.liftBVars]; exact h) | exact h
  | op => first | (simp only [LExpr.liftBVars]; exact h) | exact h
  | read => first | (simp only [LExpr.liftBVars, LocShape.mapChildren_identifier]; exact h) | exact h
  | bvar m i => simp only [LExpr.liftBVars]; split <;> trivial
  | app m e1 e2 ih1 ih2 =>
    simp only [LExpr.liftBVars, fvars_annotated_by]
    exact ⟨ih1 h.1, ih2 h.2⟩
  | abs m name ty body ih =>
    simp only [LExpr.liftBVars, fvars_annotated_by]
    exact ih h
  | ite m c t f ihc iht ihf =>
    simp only [LExpr.liftBVars, fvars_annotated_by]
    exact ⟨ihc h.1, iht h.2.1, ihf h.2.2⟩
  | eq m e1 e2 ih1 ih2 =>
    simp only [LExpr.liftBVars, fvars_annotated_by]
    exact ⟨ih1 h.1, ih2 h.2⟩
  | quant m qk name ty tr body ihtr ihbody =>
    simp only [LExpr.liftBVars, fvars_annotated_by]
    exact ⟨ihtr h.1, ihbody h.2⟩

/-- `fvars_annotated_by` is preserved by `betaReduceK` when the substituted expressions have it. -/
theorem fvars_annotated_by_betaReduceK {T : LExprParams} [DecidableEq T.IDMeta]
    {tyMap : Map T.Identifier LMonoTy} {k : Nat}
    {s : T.mono.base.Metadata → LExprM T} {e : LExprM T}
    (h : fvars_annotated_by tyMap e) (hs : ∀ m, fvars_annotated_by tyMap (s m))
    : fvars_annotated_by tyMap (LExpr.betaReduceK k s e) :=
  fvars_annotated_by.leafProp.betaReduceK (fun _ => fvars_annotated_by_liftBVars) hs h

/-- `fvars_annotated_by` is preserved by `substFvarsLifting`, provided all substituted
values satisfy `fvars_annotated_by`. -/
theorem fvars_annotated_by_substFvarsLifting {T : LExprParams} [DecidableEq T.IDMeta]
    {tyMap : Map T.Identifier LMonoTy}
    {e : LExprM T} {sm : Map T.Identifier (LExprM T)}
    (h : fvars_annotated_by tyMap e)
    (hsm : ∀ k v, Map.find? sm k = some v → fvars_annotated_by tyMap v)
    : fvars_annotated_by tyMap (LExpr.substFvarsLifting e sm) := by
  unfold LExpr.substFvarsLifting
  split
  · exact h
  · rename_i hne
    suffices ∀ e depth, fvars_annotated_by tyMap e →
        fvars_annotated_by tyMap (LExpr.substFvarsLifting.go sm e depth) from this e 0 h
    intro e' depth h'
    induction e' generalizing depth with
    | const => first | (simp only [LExpr.substFvars.substFvarsAux]; exact h') | (simp only [LExpr.substFvarsLifting.go]; exact h')
    | op => first | (simp only [LExpr.substFvars.substFvarsAux]; exact h') | (simp only [LExpr.substFvarsLifting.go]; exact h')
    | bvar => first | (simp only [LExpr.substFvars.substFvarsAux]; exact h') | (simp only [LExpr.substFvarsLifting.go]; exact h')
    | read m name ty =>
      simp only [LExpr.substFvarsLifting.go, LocShape.toVar?_identifier]
      split
      · next v hfind => exact fvars_annotated_by_replaceMetadata1 m (fvars_annotated_by_liftBVars
          (hsm name v hfind))
      · exact h'
    | app m e1 e2 ih1 ih2 =>
      simp only [LExpr.substFvarsLifting.go, fvars_annotated_by]
      exact ⟨ih1 depth h'.1, ih2 depth h'.2⟩
    | abs m name ty body ih =>
      simp only [LExpr.substFvarsLifting.go, fvars_annotated_by]
      exact ih (depth + 1) h'
    | ite m c t f ihc iht ihf =>
      simp only [LExpr.substFvarsLifting.go, fvars_annotated_by]
      exact ⟨ihc depth h'.1, iht depth h'.2.1, ihf depth h'.2.2⟩
    | eq m e1 e2 ih1 ih2 =>
      simp only [LExpr.substFvarsLifting.go, fvars_annotated_by]
      exact ⟨ih1 depth h'.1, ih2 depth h'.2⟩
    | quant m qk name ty tr body ihtr ihbody =>
      simp only [LExpr.substFvarsLifting.go, fvars_annotated_by]
      exact ⟨ihtr (depth + 1) h'.1, ihbody (depth + 1) h'.2⟩

/-- Every element of the args list returned by `getLFuncCall.go` inherits
`fvars_annotated_by` from the input expression and accumulator. -/
private theorem getLFuncCall_go_fvars_annotated {T : LExprParams} [DecidableEq T.IDMeta]
    {tyMap : Map T.Identifier LMonoTy}
    {e : LExprM T} {acc : List (LExprM T)}
    (hAnnot : fvars_annotated_by tyMap e)
    (hacc : ∀ a ∈ acc, fvars_annotated_by tyMap a)
    : ∀ a ∈ (getLFuncCall.go e acc).2, fvars_annotated_by tyMap a := by
  fun_induction getLFuncCall.go e acc with
  | case1 acc m m' e' arg1 arg2 ih =>
    have hAnnot_inner : fvars_annotated_by tyMap (.app m' e' arg1) := hAnnot.1
    have hAnnot_arg1 : fvars_annotated_by tyMap arg1 := hAnnot_inner.2
    have hAnnot_arg2 : fvars_annotated_by tyMap arg2 := hAnnot.2
    have hacc' : ∀ a ∈ [arg1, arg2] ++ acc, fvars_annotated_by tyMap a := by
      intro a ha
      simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at ha
      rcases ha with (rfl | rfl) | hmem
      · exact hAnnot_arg1
      · exact hAnnot_arg2
      · exact hacc a hmem
    exact ih hAnnot_inner.1 hacc'
  | case2 acc m m' fn fnty arg1 =>
    intro a ha
    simp only [List.mem_cons, List.mem_nil_iff, or_false, List.mem_append] at ha
    rcases ha with rfl | hmem
    · exact hAnnot.2
    · exact hacc a hmem
  | case3 e acc => exact hacc

/-- Every argument of a `callOfLFunc` call inherits `fvars_annotated_by`. -/
theorem fvars_annotated_by_callOfLFunc_args {T : LExprParams} [DecidableEq T.IDMeta]
    {tyMap : Map T.Identifier LMonoTy}
    {F : @Factory T} {e callee : LExprM T}
    {args : List (LExprM T)} {fn : LFunc T}
    (hAnnot : fvars_annotated_by tyMap e)
    (hcall : FactoryG.callOfLFunc F e = some (callee, args, fn))
    : ∀ a ∈ args, fvars_annotated_by tyMap a := by
  have hgl := callOfLFunc_getLFuncCall hcall
  have hargs : args = (getLFuncCall.go e []).2 := by
    simp only [getLFuncCall] at hgl; rw [hgl]
  rw [hargs]
  exact getLFuncCall_go_fvars_annotated hAnnot (by simp)

/-! ## `getLFuncCall` typing and denotation -/

/-- If `e`, applied to the arguments `acc`, is well typed at `τ` in the context `Δ`, the head
`op` and the arguments `allArgs` of the application spine of `e` applied to `acc` are well typed
in `Δ`: the arguments at some types `opArgTys`, `op` at the arrow from them to `τ`. -/
private theorem getLFuncCall_go_specOpen
    {T : LExprParams} {Δ : List LMonoTy}
    {e : LExprM T} {τ : LMonoTy}
    {acc : List (LExprM T)} {accTys : List LMonoTy}
    (h_e : LExpr.HasTypeA Δ e (LMonoTy.mkArrow' τ accTys))
    (h_acc : List.Rel₂ (LExpr.HasTypeA Δ) acc accTys)
    : let (op, allArgs) := getLFuncCall.go e acc
      ∃ opArgTys,
        List.Rel₂ (LExpr.HasTypeA Δ) allArgs opArgTys ∧
        LExpr.HasTypeA Δ op (LMonoTy.mkArrow' τ opArgTys) := by
  fun_induction getLFuncCall.go e acc generalizing τ accTys
  · -- case 1: .app _ (.app _ e' arg1) arg2 → go e' ([arg1, arg2] ++ acc)
    rename_i ih
    have ⟨aty2, h_inner, h_arg2⟩ := HasTypeA.app_inv h_e
    have ⟨aty1, h_e', h_arg1⟩ := HasTypeA.app_inv h_inner
    rw [← LMonoTy.mkArrow'_cons, ← LMonoTy.mkArrow'_cons] at h_e'
    exact ih h_e' (.cons h_arg1 (.cons h_arg2 h_acc))
  · -- case 2: .app _ (.op m fn fnty) arg1 → (.op m fn fnty, [arg1] ++ acc)
    have ⟨aty, h_fn, h_arg⟩ := HasTypeA.app_inv h_e
    exact ⟨aty :: accTys, .cons h_arg h_acc, LMonoTy.mkArrow'_cons .. ▸ h_fn⟩
  · -- case 3: other → (e, acc)
    exact ⟨accTys, h_acc, h_e⟩

/-- If `e` is well typed at `τ` in the context `Δ`, the head `op` and the arguments `args` of
its application spine (`getLFuncCall`) are well typed in `Δ`: the arguments at some types
`argTys`, `op` at the arrow from them to `τ`. -/
theorem getLFuncCall_specOpen
    {T : LExprParams} {Δ : List LMonoTy}
    {e : LExprM T} {τ : LMonoTy}
    (h : LExpr.HasTypeA Δ e τ)
    : let (op, args) := getLFuncCall e
      ∃ argTys,
        List.Rel₂ (LExpr.HasTypeA Δ) args argTys ∧
        LExpr.HasTypeA Δ op (LMonoTy.mkArrow' τ argTys) := by
  have h' : LExpr.HasTypeA Δ e (LMonoTy.mkArrow' τ []) := by rw [LMonoTy.mkArrow'_nil]; exact h
  exact getLFuncCall_go_specOpen h' .nil

theorem getLFuncCall_spec
    {T : LExprParams}
    {e : LExprM T} {τ : LMonoTy}
    (h : LExpr.HasTypeA [] e τ)
    : let (op, args) := getLFuncCall e
      ∃ argTys,
        List.Rel₂ (LExpr.HasTypeA []) args argTys ∧
        LExpr.HasTypeA [] op (LMonoTy.mkArrow' τ argTys) :=
  getLFuncCall_specOpen h

/-! ## `callOfLFunc` output type and denotation -/

variable {T : LExprParams}
variable (tcInterp : TyConstrInterp)
variable (opInterp : OpInterp tcInterp)
variable (fvarVal : FreeVarVal T tcInterp)
variable (vt : TyVarVal)

private theorem applyArgs_cons {ret : LSort} {s : LSort} {ss : List LSort}
    (f : SortDenote tcInterp (LSort.mkArrow ret (s :: ss)))
    (x : SortDenote tcInterp s) (xs : HList (SortDenote tcInterp) ss)
    : SortDenote.applyArgs tcInterp f (.cons x xs) = SortDenote.applyArgs tcInterp (f x) xs := by
  rfl

private theorem denoteArgs_cons
    {Δ : List LMonoTy} (bv : BVarVal tcInterp vt Δ)
    {e : LExprM T} {es : List (LExprM T)}
    {ty : LMonoTy} {tys : List LMonoTy}
    (h : List.Rel₂ (LExpr.HasTypeA Δ) (e :: es) (ty :: tys))
    : denoteArgs tcInterp opInterp fvarVal vt bv (e :: es) (ty :: tys) h =
      .cons (LExpr.denote tcInterp opInterp fvarVal vt bv e ty h.head)
            (denoteArgs tcInterp opInterp fvarVal vt bv es tys h.tail) := by
  rfl

/-- Key cast-composition lemma for denote_app_chain_goOpen case 1.
    Peeling two args off a cast-wrapped function: casting to arrow form, applying
    two args, then casting result to mkArrow form = casting directly to full
    mkArrow form and applying two args via applyArgs. -/
private theorem applyArgs_cast_peel_two
    {s : LSort} {s1 s2 r : LSort} {ss : List LSort}
    (f : SortDenote tcInterp s)
    (h_arrow : s = .tcons "arrow" [s1, .tcons "arrow" [s2, r]])
    (h_small : r = LSort.mkArrow ret ss)
    (h_full : s = LSort.mkArrow ret (s1 :: s2 :: ss))
    (x : SortDenote tcInterp s1)
    (y : SortDenote tcInterp s2)
    (rest : HList (SortDenote tcInterp) ss)
    : SortDenote.applyArgs tcInterp
        (cast (congrArg (SortDenote tcInterp) h_small) ((cast (congrArg (SortDenote tcInterp) h_arrow) f) x y))
        rest =
      SortDenote.applyArgs tcInterp
        (cast (congrArg (SortDenote tcInterp) h_full) f)
        (.cons x (.cons y rest)) := by
  subst h_arrow; subst h_small
  simp only [cast_eq] at *
  cases h_full
  rfl

/-- One-arg version of applyArgs_cast_peel_two, for case 2. -/
private theorem applyArgs_cast_peel_one
    {s : LSort} {s1 r : LSort} {ss : List LSort}
    (f : SortDenote tcInterp s)
    (h_arrow : s = .tcons "arrow" [s1, r])
    (h_small : r = LSort.mkArrow ret ss)
    (h_full : s = LSort.mkArrow ret (s1 :: ss))
    (x : SortDenote tcInterp s1)
    (rest : HList (SortDenote tcInterp) ss)
    : SortDenote.applyArgs tcInterp
        (cast (congrArg (SortDenote tcInterp) h_small) ((cast (congrArg (SortDenote tcInterp) h_arrow) f) x))
        rest =
      SortDenote.applyArgs tcInterp
        (cast (congrArg (SortDenote tcInterp) h_full) f)
        (.cons x rest) := by
  subst h_arrow; subst h_small
  simp only [cast_eq] at *
  cases h_full
  rfl

/-- The application spine of `e` applied to `acc` keeps the denotation in the context `Δ`: the
denotation of `e` applied to the denotations of `acc` is the denotation of the head `op` applied
to the denotations of the arguments `allArgs` that `getLFuncCall.go` collects. -/
private theorem denote_app_chain_goOpen
    {Δ : List LMonoTy} (bv : BVarVal tcInterp vt Δ) {e : LExprM T} {τ : LMonoTy}
    {acc : List (LExprM T)} {accTys : List LMonoTy}
    (h_e : LExpr.HasTypeA Δ e (LMonoTy.mkArrow' τ accTys))
    (h_acc : List.Rel₂ (LExpr.HasTypeA Δ) acc accTys)
    {op : LExprM T} {allArgs : List (LExprM T)}
    (h_go : getLFuncCall.go e acc = (op, allArgs))
    {opArgTys : List LMonoTy}
    (h_op : LExpr.HasTypeA Δ op (LMonoTy.mkArrow' τ opArgTys))
    (h_allArgs : List.Rel₂ (LExpr.HasTypeA Δ) allArgs opArgTys)
    : SortDenote.applyArgs tcInterp
        (cast (congrArg (SortDenote tcInterp) (substTyVars_mkArrow' vt τ accTys))
          (LExpr.denote tcInterp opInterp fvarVal vt bv e (LMonoTy.mkArrow' τ accTys) h_e))
        (denoteArgs tcInterp opInterp fvarVal vt bv acc accTys h_acc) =
      SortDenote.applyArgs tcInterp
        (cast (congrArg (SortDenote tcInterp) (substTyVars_mkArrow' vt τ opArgTys))
          (LExpr.denote tcInterp opInterp fvarVal vt bv op (LMonoTy.mkArrow' τ opArgTys) h_op))
        (denoteArgs tcInterp opInterp fvarVal vt bv allArgs opArgTys h_allArgs) := by
  fun_induction getLFuncCall.go e acc generalizing τ accTys opArgTys
  · rename_i acc0 m1 m2 e' arg1 arg2 ih
    have ⟨aty2, h_inner, h_arg2⟩ := HasTypeA.app_inv h_e
    have ⟨aty1, h_e'_orig, h_arg1⟩ := HasTypeA.app_inv h_inner
    have h_e' := h_e'_orig
    rw [← LMonoTy.mkArrow'_cons, ← LMonoTy.mkArrow'_cons] at h_e'
    have h_acc' : List.Rel₂ (LExpr.HasTypeA Δ) ([arg1, arg2] ++ acc0)
        (aty1 :: aty2 :: accTys) :=
      .cons h_arg1 (.cons h_arg2 h_acc)
    rw [← ih h_e' h_acc' h_go h_op h_allArgs]
    rw [denote_app bv h_inner h_arg2, denote_app bv h_e'_orig h_arg1]
    have h_ty_eq : LMonoTy.mkArrow' τ (aty1 :: aty2 :: accTys) =
        LMonoTy.arrow aty1 (LMonoTy.arrow aty2 (LMonoTy.mkArrow' τ accTys)) := by
      rw [LMonoTy.mkArrow'_cons, LMonoTy.mkArrow'_cons]
    rw [denote_cast_ty (tcInterp := tcInterp) (opInterp := opInterp) (fvarVal := fvarVal)
        (vt := vt) h_ty_eq.symm h_e'_orig h_e' bv]
    simp only [List.cons_append, List.nil_append] at h_acc' ⊢
    rw [denoteArgs_cons (tcInterp := tcInterp) (opInterp := opInterp) (fvarVal := fvarVal)
      (vt := vt) bv h_acc']
    rw [denoteArgs_cons (tcInterp := tcInterp) (opInterp := opInterp) (fvarVal := fvarVal)
      (vt := vt) bv h_acc'.tail]
    have h_arrow : LMonoTy.substTyVars vt (LMonoTy.mkArrow' τ (aty1 :: aty2 :: accTys)) =
        .tcons "arrow" [LMonoTy.substTyVars vt aty1,
          .tcons "arrow" [LMonoTy.substTyVars vt aty2,
            LMonoTy.substTyVars vt (LMonoTy.mkArrow' τ accTys)]] := by
      rw [LMonoTy.mkArrow'_cons, LMonoTy.mkArrow'_cons]; rfl
    exact applyArgs_cast_peel_two tcInterp _ h_arrow (substTyVars_mkArrow' vt τ accTys)
      (substTyVars_mkArrow' vt τ (aty1 :: aty2 :: accTys)) _ _ _
  · rename_i acc0 m1 m2 fn fnty arg1
    cases h_go
    have ⟨aty1, h_op_orig, h_arg1⟩ := HasTypeA.app_inv h_e
    have h_op' := h_op_orig
    rw [← LMonoTy.mkArrow'_cons] at h_op'
    have h_unique := HasTypeA_unique h_op' h_op
    have hlen : (aty1 :: accTys).length = opArgTys.length := by
      simp only [List.cons_append, List.nil_append] at h_allArgs
      have := (List.Rel₂.cons h_arg1 h_acc).length_eq; have := h_allArgs.length_eq; omega
    have ⟨_, h_tys⟩ := LMonoTy.mkArrow'_injective hlen h_unique
    subst h_tys
    rw [denote_app bv h_op_orig h_arg1]
    have h_ty_eq : LMonoTy.mkArrow' τ (aty1 :: accTys) =
        LMonoTy.arrow aty1 (LMonoTy.mkArrow' τ accTys) := by
      rw [LMonoTy.mkArrow'_cons]
    rw [denote_cast_ty (tcInterp := tcInterp) (opInterp := opInterp) (fvarVal := fvarVal)
        (vt := vt) h_ty_eq.symm h_op_orig h_op' bv]
    simp only [List.cons_append, List.nil_append] at h_allArgs ⊢
    rw [denoteArgs_cons (tcInterp := tcInterp) (opInterp := opInterp) (fvarVal := fvarVal)
      (vt := vt) bv h_allArgs]
    have h_arrow : LMonoTy.substTyVars vt (LMonoTy.mkArrow' τ (aty1 :: accTys)) =
        .tcons "arrow" [LMonoTy.substTyVars vt aty1,
          LMonoTy.substTyVars vt (LMonoTy.mkArrow' τ accTys)] := by
      rw [LMonoTy.mkArrow'_cons]; rfl
    exact applyArgs_cast_peel_one tcInterp _ h_arrow (substTyVars_mkArrow' vt τ accTys)
      (substTyVars_mkArrow' vt τ (aty1 :: accTys)) _ _
  · cases h_go
    have h_eq := HasTypeA_unique h_e h_op
    have hlen : accTys.length = opArgTys.length := by
      have := h_acc.length_eq; have := h_allArgs.length_eq; omega
    have ⟨_, h_tys⟩ := LMonoTy.mkArrow'_injective hlen h_eq
    subst h_tys; rfl

set_option backward.isDefEq.respectTransparency false in
/-- The denotation, in the context `Δ` under the bound-variable valuation `bv`, of a typed
expression whose application spine (`getLFuncCall`) is `op` applied to `args`: the denotation of
`op`, at the arrow from the arguments' types, applied to the arguments' denotations. -/
theorem denote_app_chainOpen
    {Δ : List LMonoTy} (bv : BVarVal tcInterp vt Δ) {e : LExprM T} {τ : LMonoTy}
    {op : LExprM T} {args : List (LExprM T)}
    {argTys : List LMonoTy}
    (h_e : LExpr.HasTypeA Δ e τ)
    (h_chain : getLFuncCall e = (op, args))
    (h_op : LExpr.HasTypeA Δ op (LMonoTy.mkArrow' τ argTys))
    (h_args : List.Rel₂ (LExpr.HasTypeA Δ) args argTys)
    : let h_eq := substTyVars_mkArrow' vt τ argTys
      LExpr.denote tcInterp opInterp fvarVal vt bv e τ h_e =
      SortDenote.applyArgs tcInterp
        (h_eq ▸ LExpr.denote tcInterp opInterp fvarVal vt bv op (LMonoTy.mkArrow' τ argTys) h_op)
        (denoteArgs tcInterp opInterp fvarVal vt bv args argTys h_args) := by
  have h_e' : LExpr.HasTypeA Δ e (LMonoTy.mkArrow' τ []) := by
    rw [LMonoTy.mkArrow'_nil]; exact h_e
  have h_go := denote_app_chain_goOpen tcInterp opInterp fvarVal vt bv h_e' .nil h_chain h_op
    h_args
  simp only [SortDenote.applyArgs, denoteArgs] at h_go
  have h_nil := LMonoTy.mkArrow'_nil τ
  have h_eq_e : LExpr.denote tcInterp opInterp fvarVal vt bv e τ h_e =
      cast (congrArg (TyDenote tcInterp vt) h_nil)
        (LExpr.denote tcInterp opInterp fvarVal vt bv e (LMonoTy.mkArrow' τ []) h_e') := by
    grind
  rw [h_eq_e, h_go]
  grind

set_option backward.isDefEq.respectTransparency false in
/-- The denotation of a typed expression whose application spine (`getLFuncCall`) is `op`
applied to `args`: the denotation of `op`, at the arrow from the arguments' types, applied to the
arguments' denotations. -/
theorem denote_app_chain
    {e : LExprM T} {τ : LMonoTy}
    {op : LExprM T} {args : List (LExprM T)}
    {argTys : List LMonoTy}
    (h_e : LExpr.HasTypeA [] e τ)
    (h_chain : getLFuncCall e = (op, args))
    (h_op : LExpr.HasTypeA [] op (LMonoTy.mkArrow' τ argTys))
    (h_args : List.Rel₂ (LExpr.HasTypeA []) args argTys)
    : let h_eq := substTyVars_mkArrow' vt τ argTys
      LExpr.denote tcInterp opInterp fvarVal vt .nil e τ h_e =
      SortDenote.applyArgs tcInterp
        (h_eq ▸ LExpr.denote tcInterp opInterp fvarVal vt .nil op (LMonoTy.mkArrow' τ argTys) h_op)
        (denoteArgs tcInterp opInterp fvarVal vt .nil args argTys h_args) :=
  denote_app_chainOpen tcInterp opInterp fvarVal vt .nil h_e h_chain h_op h_args

/-! ## `subst` / `mkArrow'` structural lemmas -/

/-- The `.op` node found by `getLFuncCall.go` inherits `OpsConsistent` from the expression. -/
private theorem getLFuncCall_go_OpsConsistent_callee
    {F : @Factory T} {e : LExprM T} {acc : List (LExprM T)}
    (hOps : OpsConsistent F e)
    : OpsConsistent F (getLFuncCall.go e acc).1 := by
  fun_induction getLFuncCall.go e acc with
  | case1 acc m m' e' arg1 arg2 ih =>
    exact ih hOps.1.1
  | case2 acc m m' fn fnty arg1 =>
    exact hOps.1
  | case3 e acc => exact hOps

/-- Extract the top-level `callOfLFunc` consistency from `OpsConsistent`. -/
theorem OpsConsistent_callOfLFunc
    {F : @Factory T} {e callee : LExprM T} {args : List (LExprM T)} {fn : LFunc T}
    (hOps : OpsConsistent F e)
    (hcall : FactoryG.callOfLFunc F e = some (callee, args, fn))
    : ∃ tySubst,
        LFuncG.opTypeSubst fn callee = some tySubst ∧
        ∀ m name ty_op, callee = .op m name (some ty_op) →
          ty_op = (LMonoTy.mkArrow' fn.output (fn.inputs.map Prod.snd)).subst tySubst := by
  -- callee is an .op node found by getLFuncCall
  obtain ⟨m, name, ty, h_callee, h_get, _⟩ := callOfLFunc_eq_some hcall
  subst h_callee
  -- OpsConsistent on the .op node
  have h_chain := callOfLFunc_getLFuncCall hcall
  have h_callee_ops : OpsConsistent F (.op m name ty) := by
    have h_eq : (.op m name ty) = (getLFuncCall.go e []).1 := by
      simp only [getLFuncCall] at h_chain; rw [h_chain]
    rw [h_eq]; exact getLFuncCall_go_OpsConsistent_callee hOps
  -- Now extract from OpsConsistent on .op
  cases ty with
  | none =>
    unfold OpsConsistent at h_callee_ops
    simp only [h_get] at h_callee_ops
    split at h_callee_ops <;> exact absurd h_callee_ops id
  | some ty_op =>
    unfold OpsConsistent at h_callee_ops
    simp only [h_get] at h_callee_ops
    split at h_callee_ops
    · next tySubst h_tySubst =>
      exact ⟨tySubst, h_tySubst, fun _ _ _ h => by cases h; exact h_callee_ops⟩
    · exact absurd h_callee_ops id

/-! ## `callOfLFunc` output type and denotation -/

/-- The callee of a well-typed factory call `e` in the context `Δ` is an operator node at the
arrow from the argument types to `τ`, the arguments are well typed at those types in `Δ`, and
there are as many arguments as the function has inputs. -/
theorem callOfLFunc_output_typeOpen
    {F : @Factory T} {Δ : List LMonoTy}
    {e : LExprM T} {τ : LMonoTy}
    {callee : LExprM T} {args : List (LExprM T)} {fn : LFunc T}
    (hcall : FactoryG.callOfLFunc F e = some (callee, args, fn))
    (h : LExpr.HasTypeA Δ e τ)
    : ∃ argTys ty_op m name,
        callee = .op m name (some ty_op) ∧
        List.Rel₂ (LExpr.HasTypeA Δ) args argTys ∧
        ty_op = LMonoTy.mkArrow' τ argTys ∧
        args.length = fn.inputs.length := by
  obtain ⟨m, name, ty, h_callee, _⟩ := FactoryG.callOfLFunc_getElem? hcall
  have h_chain := callOfLFunc_getLFuncCall hcall
  have h_spec := getLFuncCall_specOpen h
  rw [h_chain] at h_spec
  obtain ⟨argTys, h_args, h_op⟩ := h_spec
  subst h_callee
  cases ty with
  | none => exact absurd h_op (by intro h; cases h)
  | some ty_op =>
    have h_inv := HasTypeA.op_inv h_op
    exact ⟨argTys, ty_op, m, name, rfl, h_args, h_inv.symm, FactoryG.callOfLFunc_arity hcall⟩

/-- The denotation of a factory function call in the context `Δ`, under the bound-variable
valuation `bv`, equals `opInterp` applied to the denotations of the arguments there. The `name`
here is the identifier from the `.op` node (not `fn.name`), matching what `denote_op`
produces. -/
theorem callOfLFunc_denoteOpen
    {F : @Factory T} {Δ : List LMonoTy} (bv : BVarVal tcInterp vt Δ)
    {e : LExprM T} {τ : LMonoTy}
    {callee : LExprM T} {args : List (LExprM T)} {fn : LFunc T}
    (hcall : FactoryG.callOfLFunc F e = some (callee, args, fn))
    (h : LExpr.HasTypeA Δ e τ)
    : ∃ (argTys : List LMonoTy) (ty_op : LMonoTy) (m : T.mono.base.Metadata)
        (name : Identifier T.IDMeta)
        (h_args : List.Rel₂ (LExpr.HasTypeA Δ) args argTys)
        (hty_op: ty_op = LMonoTy.mkArrow' τ argTys),
        callee = .op m name (some ty_op) ∧
        let h_eq : LMonoTy.substTyVars vt ty_op =
              LSort.mkArrow (LMonoTy.substTyVars vt τ) (argTys.map (LMonoTy.substTyVars vt)) :=
            hty_op ▸ substTyVars_mkArrow' vt τ argTys
        LExpr.denote tcInterp opInterp fvarVal vt bv e τ h =
          SortDenote.applyArgs tcInterp
            (h_eq ▸ opInterp name.name (LMonoTy.substTyVars vt ty_op))
            (denoteArgs tcInterp opInterp fvarVal vt bv args argTys h_args) := by
  obtain ⟨argTys, ty_op, m, name, h_callee, h_args, hty_op, _⟩ :=
    callOfLFunc_output_typeOpen hcall h
  have h_chain := callOfLFunc_getLFuncCall hcall
  have h_spec := getLFuncCall_specOpen h
  rw [h_chain] at h_spec
  obtain ⟨argTys', h_args', h_op⟩ := h_spec
  subst h_callee
  have h_inv := HasTypeA.op_inv h_op
  rw [hty_op] at h_inv
  have hlen: argTys'.length = argTys.length := by
    have := h_args'.length_eq; have := h_args.length_eq; omega
  have ⟨_, h_argTys_eq⟩ := LMonoTy.mkArrow'_injective hlen h_inv
  subst h_argTys_eq
  have h_denote := denote_app_chainOpen tcInterp opInterp fvarVal vt bv h h_chain h_op h_args'
  have h_dop := denote_op tcInterp opInterp fvarVal vt bv h_op
  refine ⟨argTys', ty_op, m, name, h_args, hty_op, rfl, ?_⟩
  rw [h_denote, h_dop]
  grind

theorem callOfLFunc_output_type
    {F : @Factory T}
    {e : LExprM T} {τ : LMonoTy}
    {callee : LExprM T} {args : List (LExprM T)} {fn : LFunc T}
    (hcall : FactoryG.callOfLFunc F e = some (callee, args, fn))
    (h : LExpr.HasTypeA [] e τ)
    : ∃ argTys ty_op m name,
        callee = .op m name (some ty_op) ∧
        List.Rel₂ (LExpr.HasTypeA []) args argTys ∧
        ty_op = LMonoTy.mkArrow' τ argTys ∧
        args.length = fn.inputs.length :=
  callOfLFunc_output_typeOpen hcall h

/-- The denotation of a factory function call equals `opInterp` applied to the
denotations of the arguments. The `name` here is the identifier from the `.op`
node (not `fn.name`), matching what `denote_op` produces. -/
theorem callOfLFunc_denote
    {F : @Factory T}
    {e : LExprM T} {τ : LMonoTy}
    {callee : LExprM T} {args : List (LExprM T)} {fn : LFunc T}
    (hcall : FactoryG.callOfLFunc F e = some (callee, args, fn))
    (h : LExpr.HasTypeA [] e τ)
    : ∃ (argTys : List LMonoTy) (ty_op : LMonoTy) (m : T.mono.base.Metadata)
        (name : Identifier T.IDMeta)
        (h_args : List.Rel₂ (LExpr.HasTypeA []) args argTys)
        (hty_op: ty_op = LMonoTy.mkArrow' τ argTys),
        callee = .op m name (some ty_op) ∧
        let h_eq : LMonoTy.substTyVars vt ty_op =
              LSort.mkArrow (LMonoTy.substTyVars vt τ) (argTys.map (LMonoTy.substTyVars vt)) :=
            hty_op ▸ substTyVars_mkArrow' vt τ argTys
        LExpr.denote tcInterp opInterp fvarVal vt .nil e τ h =
          SortDenote.applyArgs tcInterp
            (h_eq ▸ opInterp name.name (LMonoTy.substTyVars vt ty_op))
            (denoteArgs tcInterp opInterp fvarVal vt .nil args argTys h_args) :=
  callOfLFunc_denoteOpen tcInterp opInterp fvarVal vt .nil hcall h

end Lambda
