/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Lambda.ConcreteEvalSubstOpaque
import all Strata.DL.Lambda.ConcreteEvalSubstOpaque
import Strata.DL.Lambda.ConcreteEvalSubstOpaqueProps
import all Strata.DL.Lambda.Denote.LExprDenote
import all Strata.DL.Lambda.LSort
import all Strata.DL.Lambda.LTy
import all Strata.DL.Lambda.Denote.LExprDenoteProps
import all Strata.DL.Lambda.Denote.LExprDenoteSubst
import Strata.Util.ListMapProps
import all Strata.DL.Lambda.LConstData
import Strata.DL.Lambda.LSortProps
import Strata.DL.Lambda.Denote.LExprAnnotated
import Strata.DL.Lambda.Denote.LExprAnnotatedProps
public import Strata.DL.Lambda.FactoryWF
import all Strata.DL.Lambda.FactoryProps
import Strata.Util.HEqProps
import Strata.Util.HListProps

/-! # Denotation under substituted interpretations

Reading the opaque types of an expression as sorts (`LExpr.substOpaque σ`) and reading the
interpretations through `σ` (`TyConstrInterp.substOpaque`, `OpInterp.substOpaque`,
`IdentInterp.substOpaque`, `TyVarVal.substOpaque`) give the same meaning.

- `LMonoTy.substTyVars_substOpaque` — valuing a type and then substituting its sort is valuing
  the substituted type under the substituted valuation.
- `LExpr.HasTypeA.substOpaque` — substitution keeps typing, when it keeps the datatype values of
  the expression's constants at datatype sorts (`LConst.dataSortsKept`).
- `constVal_substOpaque`, `denoteConst_substOpaque` — a constant has under the substituted
  interpretation the value its substitution has under the original one.
- `denote_substOpaque` — an expression denotes under the substituted interpretations what its
  substitution denotes under the original ones (related by `HEq`, their types being equal by
  `TyDenote_substOpaque`).
- `denote_relabelFvars` — relabeling free variables keeps the denotation under a matching
  valuation.

The model of a factory read through `σ` (`Interp.substOpaque`) is built on these in
`InterpSubstOpaque.lean`.
-/

namespace Lambda

open Strata.Util (heq_option heq_none heq_some get_heq heq_nil heq_app heq_cons heq_pair list_eq
  hfunext find?_heq heq_snd heq_eq_iff heq_cast_right)

public section

variable {σ : OpaqueTypeSubst}

mutual
/-- Valuing a type and substituting its sort is valuing the substituted type under the
    substituted valuation. -/
theorem LMonoTy.substTyVars_substOpaque (vt : TyVarVal) :
    ∀ τ : LMonoTy,
      (τ.substTyVars vt).substOpaque σ = (τ.substOpaque σ).substTyVars (vt.substOpaque σ)
  | .ftvar _ => rfl
  | .bitvec _ => rfl
  | .tcons n [] => by
    cases h : σ n <;>
      simp [LMonoTy.substTyVars, LMonoTy.substTyVars.map, LSort.substOpaque, LMonoTy.substOpaque,
        h, LSort.toMonoTy_substTyVars]
  | .tcons n (a :: as) => by
    simp only [LMonoTy.substTyVars, LMonoTy.substTyVars.map, LSort.substOpaque,
      LSort.substOpaque.map, LMonoTy.substOpaque, LMonoTy.substOpaque.map, LSort.tcons.injEq,
      true_and, List.cons.injEq]
    exact ⟨LMonoTy.substTyVars_substOpaque vt a, LMonoTy.substTyVars_substOpaque_map vt as⟩
/-- `LMonoTy.substTyVars_substOpaque` on lists. -/
theorem LMonoTy.substTyVars_substOpaque_map (vt : TyVarVal) :
    ∀ ts : List LMonoTy,
      LSort.substOpaque.map σ (LMonoTy.substTyVars.map vt ts) =
        LMonoTy.substTyVars.map (vt.substOpaque σ) (LMonoTy.substOpaque.map σ ts)
  | [] => rfl
  | t :: ts => by
    simp only [LMonoTy.substTyVars.map, LSort.substOpaque.map, LMonoTy.substOpaque.map,
      List.cons.injEq]
    exact ⟨LMonoTy.substTyVars_substOpaque vt t, LMonoTy.substTyVars_substOpaque_map vt ts⟩
end

/-- A type denotes under the substituted interpretation and valuation what its substitution
    denotes under the original interpretation and the substituted valuation. -/
theorem TyDenote_substOpaque (hσ : σ.AvoidsBuiltins) (tc : TyConstrInterp) (vt : TyVarVal)
    (τ : LMonoTy) :
    TyDenote (tc.substOpaque σ) vt τ = TyDenote tc (vt.substOpaque σ) (τ.substOpaque σ) := by
  show SortDenote _ _ = SortDenote _ _
  rw [SortDenote_substOpaque hσ, LMonoTy.substTyVars_substOpaque]

/-- `substOpaque σ` maps `bool` to itself when `σ` maps no built-in type. -/
theorem LMonoTy.substOpaque_bool (hσ : σ.AvoidsBuiltins) :
    LMonoTy.bool.substOpaque σ = .bool := by
  simp [LMonoTy.bool, LMonoTy.substOpaque, hσ.eq_none (n := "bool") rfl]

/-- **Substitution keeps typing**: an expression of type `τ` has, after substitution, type
    `τ.substOpaque σ` in the substituted context, when its constants keep their datatype values at
    datatype sorts. -/
theorem LExpr.HasTypeA.substOpaque {T : LExprParams} (hσ : σ.AvoidsBuiltins)
    {Δ : List LMonoTy} {e : LExpr T.mono} {τ : LMonoTy} (h : LExpr.HasTypeA Δ e τ)
    (hk : ∀ c ∈ e.getConsts, c.dataSortsKept σ = true) :
    LExpr.HasTypeA (Δ.map (LMonoTy.substOpaque σ)) (e.substOpaque σ) (τ.substOpaque σ) := by
  induction h with
  | @const _ _ c hw =>
    have hk' := hk c (by simp [LExpr.getConsts])
    have hw' := LConst.wt_substOpaque hσ c hw hk'
    simp only [LExpr.substOpaque]
    rw [← LConst.ty_substOpaque hσ hw hw']
    exact .const hw'
  | op => exact .op
  | fvar => exact .fvar
  | bvar hb => exact .bvar (by simp [hb])
  | abs _ ih =>
    exact .abs (ih fun c hc => hk c (by simpa [LExpr.getConsts] using hc))
  | quant _ _ ih1 ih2 =>
    rw [LMonoTy.substOpaque_bool hσ]
    refine .quant (ih1 fun c hc => hk c ?_) ?_
    · simp [LExpr.getConsts, hc]
    · have := ih2 fun c hc => hk c (by simp [LExpr.getConsts, hc])
      rwa [LMonoTy.substOpaque_bool hσ] at this
  | app _ _ ih1 ih2 =>
    exact .app (ih1 fun c hc => hk c (by simp [LExpr.getConsts, hc]))
      (ih2 fun c hc => hk c (by simp [LExpr.getConsts, hc]))
  | ite _ _ _ ih1 ih2 ih3 =>
    have h1 := ih1 fun c hc => hk c (by simp [LExpr.getConsts, hc])
    rw [LMonoTy.substOpaque_bool hσ] at h1
    exact .ite h1 (ih2 fun c hc => hk c (by simp [LExpr.getConsts, hc]))
      (ih3 fun c hc => hk c (by simp [LExpr.getConsts, hc]))
  | eq _ _ ih1 ih2 =>
    rw [LMonoTy.substOpaque_bool hσ]
    exact .eq (ih1 fun c hc => hk c (by simp [LExpr.getConsts, hc]))
      (ih2 fun c hc => hk c (by simp [LExpr.getConsts, hc]))

/-! ### Constants -/

/-- Related defaults and entries give related maps. -/
private theorem mapOf_heq {tc tc' : TyConstrInterp} {k v k' v' : LSort}
    (hk : SortDenote tc k = SortDenote tc' k') (hv : SortDenote tc v = SortDenote tc' v')
    {dv : SortDenote tc v} {dv' : SortDenote tc' v'}
    {kvs : List (SortDenote tc k × SortDenote tc v)}
    {kvs' : List (SortDenote tc' k' × SortDenote tc' v')} (hd : HEq dv dv')
    (hkvs : HEq kvs kvs') :
    HEq (SortDenote.mapOf dv kvs) (SortDenote.mapOf dv' kvs') := by
  refine hfunext hk hv (f := (SortDenote.mapOf dv kvs : SortDenote tc k → SortDenote tc v))
    (f' := (SortDenote.mapOf dv' kvs' : SortDenote tc' k' → SortDenote tc' v')) fun x x' hx => ?_
  unfold SortDenote.mapOf
  have hP : (SortDenote tc k × SortDenote tc v) = (SortDenote tc' k' × SortDenote tc' v') := by
    rw [hk, hv]
  rcases heq_option hP (find?_heq hk hv hkvs hx) with ⟨h1, h2⟩ | ⟨p, p', h1, h2, hp⟩
  · simp only [h1, h2]; exact hd
  · simp only [h1, h2]; exact heq_snd hk hv hp

/-- A primitive constant keeps its sort under `substOpaque σ`. -/
private theorem prim_sort {c : LConst} (hσ : σ.AvoidsBuiltins) (hc : c.substOpaque σ = c) :
    c.sort.substOpaque σ = c.sort := by
  have h := LConst.sort_substOpaque hσ c
  rw [hc] at h
  exact h.symm

/-- `substOpaque σ` distributes over the iterated arrow sort. -/
private theorem LSort.mkArrow_substOpaque (r : LSort) :
    ∀ as : List LSort,
      (LSort.mkArrow r as).substOpaque σ =
        LSort.mkArrow (r.substOpaque σ) (LSort.substOpaque.map σ as)
  | [] => rfl
  | a :: as => by
    simp only [LSort.mkArrow, LSort.substOpaque, LSort.substOpaque.map,
      LSort.mkArrow_substOpaque r as]

variable (hσ : σ.AvoidsBuiltins) (tc : TyConstrInterp) (op : OpInterp tc)

/-- Applying related functions to related arguments gives related results. -/
private theorem applyArgs_heq (hσ : σ.AvoidsBuiltins) (tc : TyConstrInterp) (r : LSort) :
    ∀ (as : List LSort) (f : SortDenote (tc.substOpaque σ) (LSort.mkArrow r as))
      (f' : SortDenote tc (LSort.mkArrow (r.substOpaque σ) (LSort.substOpaque.map σ as)))
      (xs : HList (SortDenote (tc.substOpaque σ)) as)
      (ys : HList (SortDenote tc) (LSort.substOpaque.map σ as)),
      HEq f f' → HList.ArgsHEq xs ys →
      HEq (SortDenote.applyArgs (tc.substOpaque σ) f xs) (SortDenote.applyArgs tc f' ys)
  | [], f, f', .nil, .nil, hf, _ => hf
  | a :: as, f, f', .cons x xs, .cons y ys, hf, ⟨hxy, hrest⟩ => by
    simp only [SortDenote.applyArgs]
    refine applyArgs_heq hσ tc r as (f x) (f' y) xs ys ?_ hrest
    have hb := SortDenote_substOpaque hσ tc (LSort.mkArrow r as)
    rw [LSort.mkArrow_substOpaque] at hb
    exact heq_app (SortDenote_substOpaque hσ tc a) hb hf hxy

mutual
/-- **A constant has under the substituted interpretation the value its substitution has.** -/
theorem constVal_substOpaque : ∀ c : LConst, c.wt = true → c.dataSortsKept σ = true →
    HEq (constVal (tc.substOpaque σ) (op.substOpaque hσ) c.sort c)
      (constVal tc op (c.sort.substOpaque σ) (c.substOpaque σ))
  | .boolConst b, _, _ | .intConst b, _, _ | .rationalConst b, _, _
  | .bitvecConst _ b, _, _ => by
    rw [prim_sort hσ rfl]
    simp only [LConst.substOpaque, LConst.sort]
    unfold constVal
    simp only [↓reduceDIte]
    exact .rfl
  | .strConst cr b, _, _ => by
    rw [prim_sort hσ rfl]
    simp only [LConst.substOpaque, LConst.sort]
    unfold constVal
    simp only [↓reduceDIte]
    cases cr <;> exact .rfl
  | .mapConst k v d ⟨es⟩, hw, hk => by
    simp only [LConst.wt, Bool.and_eq_true, decide_eq_true_eq] at hw
    simp only [LConst.dataSortsKept, Bool.and_eq_true] at hk
    obtain ⟨⟨hdw, hds⟩, hes⟩ := hw
    subst hds
    have hd := constVal_substOpaque d hdw hk.1
    have he := constValEntries_substOpaque k d.sort es hes hk.2
    show HEq (constVal _ _ (.map k d.sort) (.mapConst k d.sort d ⟨es⟩))
      (constVal tc op (.map (k.substOpaque σ) (d.sort.substOpaque σ))
        (.mapConst (k.substOpaque σ) (d.sort.substOpaque σ) (d.substOpaque σ)
          ⟨LConst.substOpaqueEntries σ es⟩))
    unfold constVal
    rw [dite_eq_left rfl, dite_eq_left rfl]
    rcases heq_option (SortDenote_substOpaque hσ tc d.sort) hd with
      ⟨h1, h2⟩ | ⟨dv, dv', h1, h2, hdv⟩
    · rw [h1, h2]; exact heq_none (SortDenote_substOpaque hσ tc (.map k d.sort))
    rcases heq_option (list_eq (by rw [SortDenote_substOpaque hσ tc k,
        SortDenote_substOpaque hσ tc d.sort])) he with ⟨h3, h4⟩ | ⟨kvs, kvs', h3, h4, hkvs⟩
    · rw [h1, h2, h3, h4]; exact heq_none (SortDenote_substOpaque hσ tc (.map k d.sort))
    rw [h1, h2, h3, h4]
    show HEq (some (SortDenote.mapOf dv kvs)) (some (SortDenote.mapOf dv' kvs'))
    refine heq_some (SortDenote_substOpaque hσ tc (.map k d.sort)) ?_
    exact mapOf_heq (SortDenote_substOpaque hσ tc k) (SortDenote_substOpaque hσ tc d.sort) hdv
      hkvs
  | .sequenceConst a ⟨es⟩, hw, hk => by
    simp only [LConst.wt] at hw
    simp only [LConst.dataSortsKept] at hk
    have he := constValElems_substOpaque a es hw hk
    show HEq (constVal _ _ (.seq a) (.sequenceConst a ⟨es⟩))
      (constVal tc op (.seq (a.substOpaque σ))
        (.sequenceConst (a.substOpaque σ) ⟨LConst.substOpaqueElems σ es⟩))
    unfold constVal
    rw [dite_eq_left rfl, dite_eq_left rfl]
    rcases heq_option (list_eq (SortDenote_substOpaque hσ tc a)) he with
      ⟨h1, h2⟩ | ⟨xs, xs', h1, h2, hxs⟩
    · rw [h1, h2]; exact heq_none (SortDenote_substOpaque hσ tc (.seq a))
    rw [h1, h2]
    show HEq (some (SortDenote.seqOf xs)) (some (SortDenote.seqOf xs'))
    exact heq_some (SortDenote_substOpaque hσ tc (.seq a)) hxs
  | .dataConst n as s ⟨es⟩, hw, hk => by
    simp only [LConst.wt, Bool.and_eq_true] at hw
    simp only [LConst.dataSortsKept, Bool.and_eq_true] at hk
    obtain ⟨xs, ys, h1, h2, hxy⟩ := constValArgs_substOpaque as es hw.2 hk.2
    show HEq (constVal _ _ s (.dataConst n as s ⟨es⟩))
      (constVal tc op (s.substOpaque σ)
        (.dataConst n (LSort.substOpaque.map σ as) (s.substOpaque σ)
          ⟨LConst.substOpaqueElems σ es⟩))
    unfold constVal
    rw [dite_eq_left ⟨rfl, hw.1⟩, dite_eq_left ⟨rfl, hk.1⟩, h1, h2, Option.map_some,
      Option.map_some]
    refine heq_some (SortDenote_substOpaque hσ tc s) ?_
    refine applyArgs_heq hσ tc s as _ _ xs ys ?_ hxy
    refine (cast_heq _ _).trans ?_
    rw [LSort.mkArrow_substOpaque]
/-- `constVal_substOpaque` for the entries of a map literal. -/
theorem constValEntries_substOpaque : ∀ (k v : LSort) (es : List (LConst × LConst)),
    LConst.wtEntries k v es = true → LConst.dataSortsKeptEntries σ es = true →
    HEq (constValEntries (tc.substOpaque σ) (op.substOpaque hσ) k v es)
      (constValEntries tc op (k.substOpaque σ) (v.substOpaque σ) (LConst.substOpaqueEntries σ es))
  | k, v, [], _, _ => by
    simp only [LConst.substOpaqueEntries]; unfold constValEntries
    have hP : (SortDenote (tc.substOpaque σ) k × SortDenote (tc.substOpaque σ) v) =
        (SortDenote tc (k.substOpaque σ) × SortDenote tc (v.substOpaque σ)) := by
      rw [SortDenote_substOpaque hσ tc k, SortDenote_substOpaque hσ tc v]
    exact heq_some (list_eq hP) (heq_nil hP)
  | k, v, (a, b) :: r, hw, hk => by
    simp only [LConst.wtEntries, Bool.and_eq_true, decide_eq_true_eq] at hw
    simp only [LConst.dataSortsKeptEntries, Bool.and_eq_true] at hk
    obtain ⟨⟨⟨⟨haw, has⟩, hbw⟩, hbs⟩, hr⟩ := hw
    subst has hbs
    have ha := constVal_substOpaque a haw hk.1.1
    have hb := constVal_substOpaque b hbw hk.1.2
    have hrest := constValEntries_substOpaque a.sort b.sort r hr hk.2
    simp only [LConst.substOpaqueEntries]
    unfold constValEntries
    have hA := SortDenote_substOpaque hσ tc a.sort
    have hB := SortDenote_substOpaque hσ tc b.sort
    have hL : List (SortDenote (tc.substOpaque σ) a.sort × SortDenote (tc.substOpaque σ) b.sort) =
        List (SortDenote tc (a.sort.substOpaque σ) × SortDenote tc (b.sort.substOpaque σ)) := by
      rw [hA, hB]
    rcases heq_option hA ha with ⟨h1, h2⟩ | ⟨x, x', h1, h2, hx⟩
    · rw [h1, h2]; exact heq_none hL
    rcases heq_option hB hb with ⟨h3, h4⟩ | ⟨y, y', h3, h4, hy⟩
    · rw [h1, h2, h3, h4]; exact heq_none hL
    rcases heq_option hL hrest with ⟨h5, h6⟩ | ⟨l, l', h5, h6, hl⟩
    · rw [h1, h2, h3, h4, h5, h6]; exact heq_none hL
    rw [h1, h2, h3, h4, h5, h6]
    exact heq_some hL (heq_cons (by rw [hA, hB]) (heq_pair hA hB hx hy) hl)
/-- `constVal_substOpaque` for the elements of a sequence literal. -/
theorem constValElems_substOpaque : ∀ (a : LSort) (es : List LConst),
    LConst.wtElems a es = true → LConst.dataSortsKeptElems σ es = true →
    HEq (constValElems (tc.substOpaque σ) (op.substOpaque hσ) a es)
      (constValElems tc op (a.substOpaque σ) (LConst.substOpaqueElems σ es))
  | a, [], _, _ => by
    simp only [LConst.substOpaqueElems]; unfold constValElems
    have hA := SortDenote_substOpaque hσ tc a
    exact heq_some (list_eq hA) (heq_nil hA)
  | a, e :: r, hw, hk => by
    simp only [LConst.wtElems, Bool.and_eq_true, decide_eq_true_eq] at hw
    simp only [LConst.dataSortsKeptElems, Bool.and_eq_true] at hk
    obtain ⟨⟨hew, hes⟩, hr⟩ := hw
    subst hes
    have he := constVal_substOpaque e hew hk.1
    have hrest := constValElems_substOpaque e.sort r hr hk.2
    simp only [LConst.substOpaqueElems]
    unfold constValElems
    have hA := SortDenote_substOpaque hσ tc e.sort
    rcases heq_option hA he with ⟨h1, h2⟩ | ⟨x, x', h1, h2, hx⟩
    · rw [h1, h2]; exact heq_none (list_eq hA)
    rcases heq_option (list_eq hA) hrest with ⟨h3, h4⟩ | ⟨l, l', h3, h4, hl⟩
    · rw [h1, h2, h3, h4]; exact heq_none (list_eq hA)
    rw [h1, h2, h3, h4]
    exact heq_some (list_eq hA) (heq_cons hA hx hl)
/-- `constVal_substOpaque` for the arguments of a datatype value. -/
private theorem constValArgs_substOpaque : ∀ (ss : List LSort) (es : List LConst),
    LConst.wtArgs ss es = true → LConst.dataSortsKeptElems σ es = true →
    ∃ xs ys, constValArgs (tc.substOpaque σ) (op.substOpaque hσ) ss es = some xs ∧
      constValArgs tc op (LSort.substOpaque.map σ ss) (LConst.substOpaqueElems σ es) = some ys ∧
      HList.ArgsHEq xs ys
  | [], [], _, _ => ⟨.nil, .nil, by unfold constValArgs; rfl, by unfold constValArgs; rfl, trivial⟩
  | [], _ :: _, hw, _ | _ :: _, [], hw, _ => by simp [LConst.wtArgs] at hw
  | s :: ss, e :: r, hw, hk => by
    simp only [LConst.wtArgs, Bool.and_eq_true, decide_eq_true_eq] at hw
    simp only [LConst.dataSortsKeptElems, Bool.and_eq_true] at hk
    obtain ⟨⟨hew, hes⟩, hr⟩ := hw
    subst hes
    have he := constVal_substOpaque e hew hk.1
    obtain ⟨xs, ys, h3, h4, hxy⟩ := constValArgs_substOpaque ss r hr hk.2
    rcases heq_option (SortDenote_substOpaque hσ tc e.sort) he with
      ⟨h1, h2⟩ | ⟨x, x', h1, h2, hx⟩
    · have := constVal_isSome (tc.substOpaque σ) (op.substOpaque hσ) e hew
      rw [h1] at this; cases this
    refine ⟨.cons x xs, .cons x' ys, ?_, ?_, hx, hxy⟩
    · unfold constValArgs; rw [h1, h3]
    · simp only [LSort.substOpaque.map, LConst.substOpaqueElems]
      unfold constValArgs; rw [h2, h4]
end

/-- **A constant denotes under the substituted interpretation what its substitution denotes.** -/
theorem denoteConst_substOpaque (vt : TyVarVal) (c : LConst) (hw : c.wt = true)
    (hk : c.dataSortsKept σ = true) :
    HEq (denoteConst (tc.substOpaque σ) (op.substOpaque hσ) vt c)
      (denoteConst tc op (vt.substOpaque σ) (c.substOpaque σ)) := by
  have hcoll : ∀ c : LConst, c.wt = true → c.dataSortsKept σ = true →
      HEq (denoteCollection (tc.substOpaque σ) (op.substOpaque hσ) vt c)
        (denoteCollection tc op (vt.substOpaque σ) (c.substOpaque σ)) := by
    intro c hw hk
    have hw' := LConst.wt_substOpaque hσ c hw hk
    unfold denoteCollection
    rw [dite_eq_left hw, dite_eq_left hw']
    refine (cast_heq _ _).trans (HEq.trans ?_ (cast_heq _ _).symm)
    have hv := constVal_substOpaque hσ tc op c hw hk
    have hs : HEq (constVal tc op (c.sort.substOpaque σ) (c.substOpaque σ))
        (constVal tc op (c.substOpaque σ).sort (c.substOpaque σ)) := by
      rw [LConst.sort_substOpaque hσ]
    exact get_heq (by rw [SortDenote_substOpaque hσ, LConst.sort_substOpaque hσ]) (hv.trans hs) _ _
  cases c with
  | mapConst => exact hcoll _ hw hk
  | sequenceConst => exact hcoll _ hw hk
  | dataConst => exact hcoll _ hw hk
  | strConst cr x => cases cr <;> exact .rfl
  | _ => exact .rfl

/-! ### Expressions -/

variable {T : LExprParams}

/-- **An expression denotes under the substituted interpretations what its substitution denotes
    under the original ones**, at every context of related bound-variable values, when its
    constants keep their datatype values at datatype sorts. -/
theorem denote_substOpaque (fv : FreeVarVal T tc) (vt : TyVarVal) :
    ∀ (e : LExpr T.mono) {Δ : List LMonoTy} {τ : LMonoTy} (h : LExpr.HasTypeA Δ e τ)
      (h' : LExpr.HasTypeA (Δ.map (LMonoTy.substOpaque σ)) (e.substOpaque σ) (τ.substOpaque σ))
      (bv' : BVarVal (tc.substOpaque σ) vt Δ)
      (bv : BVarVal tc (vt.substOpaque σ) (Δ.map (LMonoTy.substOpaque σ))),
      (∀ c ∈ e.getConsts, c.dataSortsKept σ = true) → HList.ArgsHEq bv' bv →
      HEq (LExpr.denote (tc.substOpaque σ) (op.substOpaque hσ) (fv.substOpaque hσ) vt bv' e τ h)
        (LExpr.denote tc op fv (vt.substOpaque σ) bv (e.substOpaque σ) (τ.substOpaque σ) h') := by
  intro e
  induction e with
  | const m c =>
    intro Δ τ h h' bv' bv hk _
    simp only [LExpr.substOpaque] at h' ⊢
    rw [denote_const, denote_const]
    refine (eqRec_heq _ _).trans (HEq.trans ?_ (eqRec_heq _ _).symm)
    exact denoteConst_substOpaque hσ tc op vt c (HasTypeA.const_wt h)
      (hk c (by simp [LExpr.getConsts]))
  | op m o uty =>
    intro Δ τ h h' bv' bv _ _
    cases uty with
    | none => exact absurd (LExpr.HasTypeA_to_typeCheck h) (by simp [LExpr.typeCheck])
    | some ty =>
      simp only [LExpr.substOpaque, Option.map_some] at h' ⊢
      have hτ := HasTypeA.op_inv h
      subst hτ
      rw [denote_op, denote_op]
      refine (cast_heq _ _).trans ?_
      rw [LMonoTy.substTyVars_substOpaque]
  | fvar m x uty =>
    intro Δ τ h h' bv' bv _ _
    cases uty with
    | none => exact absurd (LExpr.HasTypeA_to_typeCheck h) (by simp [LExpr.typeCheck])
    | some ty =>
      simp only [LExpr.substOpaque, Option.map_some] at h' ⊢
      have hτ := HasTypeA.fvar_inv h
      subst hτ
      rw [denote_fvar, denote_fvar]
      refine (cast_heq _ _).trans ?_
      rw [LMonoTy.substTyVars_substOpaque]
  | bvar m i =>
    intro Δ τ h h' bv' bv _ hbv
    simp only [LExpr.substOpaque] at h' ⊢
    rw [denote_bvar, denote_bvar]
    exact hbv.get i _ _
  | abs m name uty body ih =>
    intro Δ τ h h' bv' bv hk hbv
    cases uty with
    | none => exact absurd (LExpr.HasTypeA_to_typeCheck h) (by simp [LExpr.typeCheck])
    | some aty =>
      obtain ⟨rty, hτ, hb⟩ := HasTypeA.abs_inv h
      subst hτ
      have hkb : ∀ c ∈ body.getConsts, c.dataSortsKept σ = true :=
        fun c hc => hk c (by simpa [LExpr.getConsts] using hc)
      have hb' := LExpr.HasTypeA.substOpaque hσ hb hkb
      have h'' : LExpr.HasTypeA (Δ.map (LMonoTy.substOpaque σ))
          (.abs m name (some (aty.substOpaque σ)) (body.substOpaque σ))
          (.arrow (aty.substOpaque σ) (rty.substOpaque σ)) := h'
      show HEq _ (LExpr.denote tc op fv (vt.substOpaque σ) bv
        (.abs m name (some (aty.substOpaque σ)) (body.substOpaque σ))
        (.arrow (aty.substOpaque σ) (rty.substOpaque σ)) h'')
      rw [denote_abs bv' hb h, denote_abs bv hb' h'']
      refine hfunext (TyDenote_substOpaque hσ tc vt aty) (TyDenote_substOpaque hσ tc vt rty)
        fun x y hxy => ?_
      exact ih hb hb' (.cons x bv') (.cons y bv) hkb ⟨hxy, hbv⟩
  | app m fn arg ihf iha =>
    intro Δ τ h h' bv' bv hk hbv
    obtain ⟨aty, hf, ha⟩ := HasTypeA.app_inv h
    have hkf : ∀ c ∈ fn.getConsts, c.dataSortsKept σ = true :=
      fun c hc => hk c (by simp [LExpr.getConsts, hc])
    have hka : ∀ c ∈ arg.getConsts, c.dataSortsKept σ = true :=
      fun c hc => hk c (by simp [LExpr.getConsts, hc])
    have hf' := LExpr.HasTypeA.substOpaque hσ hf hkf
    have ha' := LExpr.HasTypeA.substOpaque hσ ha hka
    have hf'' : LExpr.HasTypeA (Δ.map (LMonoTy.substOpaque σ)) (fn.substOpaque σ)
        (.arrow (aty.substOpaque σ) (τ.substOpaque σ)) := hf'
    show HEq _ (LExpr.denote tc op fv (vt.substOpaque σ) bv
      (.app m (fn.substOpaque σ) (arg.substOpaque σ)) (τ.substOpaque σ) h')
    rw [denote_app bv' hf ha h, denote_app bv hf'' ha' h']
    exact heq_app (TyDenote_substOpaque hσ tc vt aty) (TyDenote_substOpaque hσ tc vt τ)
      (ihf hf hf' bv' bv hkf hbv) (iha ha ha' bv' bv hka hbv)
  | ite m c t e ihc iht ihe =>
    intro Δ τ h h' bv' bv hk hbv
    obtain ⟨hc, ht, he⟩ := HasTypeA.ite_inv h
    have hkc : ∀ x ∈ c.getConsts, x.dataSortsKept σ = true :=
      fun x hx => hk x (by simp [LExpr.getConsts, hx])
    have hkt : ∀ x ∈ t.getConsts, x.dataSortsKept σ = true :=
      fun x hx => hk x (by simp [LExpr.getConsts, hx])
    have hke : ∀ x ∈ e.getConsts, x.dataSortsKept σ = true :=
      fun x hx => hk x (by simp [LExpr.getConsts, hx])
    have hc' := LExpr.HasTypeA.substOpaque hσ hc hkc
    have ht' := LExpr.HasTypeA.substOpaque hσ ht hkt
    have he' := LExpr.HasTypeA.substOpaque hσ he hke
    have hb := LMonoTy.substOpaque_bool (σ := σ) hσ
    have hc'' : LExpr.HasTypeA (Δ.map (LMonoTy.substOpaque σ)) (c.substOpaque σ) .bool :=
      hb ▸ hc'
    show HEq _ (LExpr.denote tc op fv (vt.substOpaque σ) bv
      (.ite m (c.substOpaque σ) (t.substOpaque σ) (e.substOpaque σ)) (τ.substOpaque σ) h')
    rw [denote_ite bv' hc ht he h, denote_ite bv hc'' ht' he' h']
    have hcond := ihc hc hc' bv' bv hkc hbv
    rw [denote_cast_ty (tcInterp := tc) (opInterp := op) (fvarVal := fv)
      (vt := vt.substOpaque σ) hb hc' hc'' bv] at hcond
    have hcond' := eq_of_heq (heq_cast_right _ hcond)
    rw [hcond']
    cases LExpr.denote tc op fv (vt.substOpaque σ) bv (c.substOpaque σ) .bool hc'' with
    | true => exact iht ht ht' bv' bv hkt hbv
    | false => exact ihe he he' bv' bv hke hbv
  | eq m e1 e2 ih1 ih2 =>
    intro Δ τ h h' bv' bv hk hbv
    obtain ⟨ty, hτ, h1, h2⟩ := HasTypeA.eq_inv h
    subst hτ
    have hk1 : ∀ x ∈ e1.getConsts, x.dataSortsKept σ = true :=
      fun x hx => hk x (by simp [LExpr.getConsts, hx])
    have hk2 : ∀ x ∈ e2.getConsts, x.dataSortsKept σ = true :=
      fun x hx => hk x (by simp [LExpr.getConsts, hx])
    have h1' := LExpr.HasTypeA.substOpaque hσ h1 hk1
    have h2' := LExpr.HasTypeA.substOpaque hσ h2 hk2
    have hb := LMonoTy.substOpaque_bool (σ := σ) hσ
    have h'' : LExpr.HasTypeA (Δ.map (LMonoTy.substOpaque σ))
        (.eq m (e1.substOpaque σ) (e2.substOpaque σ)) .bool := .eq h1' h2'
    rw [denote_cast_ty (tcInterp := tc) (opInterp := op) (fvarVal := fv)
      (vt := vt.substOpaque σ) hb h' h'' bv]
    refine HEq.trans ?_ (cast_heq _ _).symm
    have hi1 := ih1 h1 h1' bv' bv hk1 hbv
    have hi2 := ih2 h2 h2' bv' bv hk2 hbv
    have hiff := heq_eq_iff (TyDenote_substOpaque hσ tc vt ty) hi1 hi2
    by_cases hv : LExpr.denote (tc.substOpaque σ) (op.substOpaque hσ) (fv.substOpaque hσ) vt bv'
        e1 ty h1 = LExpr.denote (tc.substOpaque σ) (op.substOpaque hσ) (fv.substOpaque hσ) vt bv'
        e2 ty h2
    · rw [denote_eq_true bv' h1 h2 h hv]
      exact heq_of_eq (denote_eq_true bv h1' h2' h'' (hiff.1 hv)).symm
    · rw [denote_eq_false bv' h1 h2 h hv]
      exact heq_of_eq (denote_eq_false bv h1' h2' h'' (fun h => hv (hiff.2 h))).symm
  | quant m k name uty tr body _ ihb =>
    intro Δ τ h h' bv' bv hk hbv
    cases uty with
    | none => exact absurd (LExpr.HasTypeA_to_typeCheck h) (by simp [LExpr.typeCheck])
    | some qty =>
      obtain ⟨τtr, hτ, htr, hbd⟩ := HasTypeA.quant_inv h
      subst hτ
      have hktr : ∀ x ∈ tr.getConsts, x.dataSortsKept σ = true :=
        fun x hx => hk x (by simp [LExpr.getConsts, hx])
      have hkb : ∀ x ∈ body.getConsts, x.dataSortsKept σ = true :=
        fun x hx => hk x (by simp [LExpr.getConsts, hx])
      have hb := LMonoTy.substOpaque_bool (σ := σ) hσ
      have htr' := LExpr.HasTypeA.substOpaque hσ htr hktr
      have hbd' := LExpr.HasTypeA.substOpaque hσ hbd hkb
      have hbd'' : LExpr.HasTypeA ((qty :: Δ).map (LMonoTy.substOpaque σ)) (body.substOpaque σ)
          .bool := hb ▸ hbd'
      have h'' : LExpr.HasTypeA (Δ.map (LMonoTy.substOpaque σ))
          (.quant m k name (some (qty.substOpaque σ)) (tr.substOpaque σ) (body.substOpaque σ))
          .bool := .quant htr' hbd''
      rw [denote_cast_ty (tcInterp := tc) (opInterp := op) (fvarVal := fv)
        (vt := vt.substOpaque σ) hb h' h'' bv]
      refine HEq.trans ?_ (cast_heq _ _).symm
      have hq := TyDenote_substOpaque hσ tc vt qty
      have hbody : ∀ x y, HEq x y →
          LExpr.denote (tc.substOpaque σ) (op.substOpaque hσ) (fv.substOpaque hσ) vt (.cons x bv')
            body .bool hbd =
          LExpr.denote tc op fv (vt.substOpaque σ) (.cons y bv) (body.substOpaque σ) .bool
            hbd'' := by
        intro x y hxy
        have hi := ihb hbd hbd' (.cons x bv') (.cons y bv) hkb ⟨hxy, hbv⟩
        rw [denote_cast_ty (tcInterp := tc) (opInterp := op) (fvarVal := fv)
          (vt := vt.substOpaque σ) hb hbd' hbd'' (.cons y bv)] at hi
        exact eq_of_heq (heq_cast_right _ hi)
      cases k with
      | all =>
        by_cases hall : ∀ x, LExpr.denote (tc.substOpaque σ) (op.substOpaque hσ)
            (fv.substOpaque hσ) vt (.cons x bv') body .bool hbd = true
        · rw [denote_quant_all_true bv' hbd h hall]
          refine heq_of_eq (denote_quant_all_true bv hbd'' h'' fun y => ?_).symm
          rw [← hbody (cast hq.symm y) y (cast_heq _ _)]
          exact hall _
        · obtain ⟨w, hw⟩ := Classical.not_forall.mp hall
          have hwf := Bool.eq_false_iff.mpr hw
          rw [denote_quant_all_false bv' hbd h w hwf]
          refine heq_of_eq (denote_quant_all_false bv hbd'' h'' (cast hq w) ?_).symm
          rw [← hbody w (cast hq w) (cast_heq _ _).symm]
          exact hwf
      | exist =>
        by_cases hex : ∃ x, LExpr.denote (tc.substOpaque σ) (op.substOpaque hσ)
            (fv.substOpaque hσ) vt (.cons x bv') body .bool hbd = true
        · obtain ⟨w, hw⟩ := hex
          rw [denote_quant_exist_true bv' hbd h w hw]
          refine heq_of_eq (denote_quant_exist_true bv hbd'' h'' (cast hq w) ?_).symm
          rw [← hbody w (cast hq w) (cast_heq _ _).symm]
          exact hw
        · have hall : ∀ x, LExpr.denote (tc.substOpaque σ) (op.substOpaque hσ)
              (fv.substOpaque hσ) vt (.cons x bv') body .bool hbd = false :=
            fun x => Bool.eq_false_iff.mpr fun hx => hex ⟨x, hx⟩
          rw [denote_quant_exist_false bv' hbd h hall]
          refine heq_of_eq (denote_quant_exist_false bv hbd'' h'' fun y => ?_).symm
          rw [← hbody (cast hq.symm y) y (cast_heq _ _)]
          exact hall _

/-! ### Renaming free variables -/

section Rename
variable {T : LExprParams} (ρ : Identifier T.IDMeta → Option LMonoTy → Identifier T.IDMeta)

/-- Renaming free variables keeps typing: annotations are unchanged. -/
theorem LExpr.HasTypeA.relabelFvars {Δ : List LMonoTy} {e : LExpr T.mono} {τ : LMonoTy}
    (h : LExpr.HasTypeA Δ e τ) : LExpr.HasTypeA Δ (e.relabelFvars ρ) τ := by
  induction h with
  | const hw => exact .const hw
  | op => exact .op
  | fvar => exact .fvar
  | bvar hb => exact .bvar hb
  | abs _ ih => exact .abs ih
  | quant _ _ ih1 ih2 => exact .quant ih1 ih2
  | app _ _ ih1 ih2 => exact .app ih1 ih2
  | ite _ _ _ ih1 ih2 ih3 => exact .ite ih1 ih2 ih3
  | eq _ _ ih1 ih2 => exact .eq ih1 ih2

/-- Renaming free variables keeps the constants. -/
theorem LExpr.getConsts_relabelFvars (e : LExpr T.mono) :
    (e.relabelFvars ρ).getConsts = e.getConsts := by
  induction e <;> simp_all [LExpr.relabelFvars, LExpr.getConsts]

/-- **A renamed expression denotes under `fv` what the expression denotes under `fv₀`**, when `fv`
    gives each renamed occurrence the value `fv₀` gives the original one. -/
theorem denote_relabelFvars {tc : TyConstrInterp} {op : OpInterp tc} {fv fv₀ : FreeVarVal T tc}
    {vt : TyVarVal} :
    ∀ (e : LExpr T.mono) {Δ : List LMonoTy} {τ : LMonoTy} (h : LExpr.HasTypeA Δ e τ)
      (h' : LExpr.HasTypeA Δ (e.relabelFvars ρ) τ) (bv : BVarVal tc vt Δ),
      (∀ x ty, (x, some ty) ∈ e.freeVars →
        fv (ρ x (some ty)) (ty.substTyVars vt) = fv₀ x (ty.substTyVars vt)) →
      LExpr.denote tc op fv vt bv (e.relabelFvars ρ) τ h' = LExpr.denote tc op fv₀ vt bv e τ h := by
  intro e
  induction e with
  | const m c => intro Δ τ h h' bv _; rfl
  | op m o ty =>
    intro Δ τ h h' bv _
    cases ty with
    | none => exact absurd (LExpr.HasTypeA_to_typeCheck h) (by simp [LExpr.typeCheck])
    | some ty => rfl
  | bvar m i => intro Δ τ h h' bv _; rfl
  | fvar m x ty =>
    intro Δ τ h h' bv hfv
    cases ty with
    | none => exact absurd (LExpr.HasTypeA_to_typeCheck h) (by simp [LExpr.typeCheck])
    | some ty =>
      have hτ := HasTypeA.fvar_inv h
      subst τ
      show fv (ρ x (some ty)) (ty.substTyVars vt) = fv₀ x (ty.substTyVars vt)
      exact hfv x ty (by simp [LExpr.freeVars])
  | abs m name uty body ih =>
    intro Δ τ h h' bv hfv
    cases uty with
    | none => exact absurd (LExpr.HasTypeA_to_typeCheck h) (by simp [LExpr.typeCheck])
    | some aty =>
      obtain ⟨rty, hτ, hb⟩ := HasTypeA.abs_inv h
      subst hτ
      have hb' := hb.relabelFvars ρ
      show LExpr.denote tc op fv vt bv (.abs m name (some aty) (body.relabelFvars ρ)) _ h' = _
      rw [denote_abs bv hb' h', denote_abs bv hb h]
      funext x
      exact ih hb hb' (.cons x bv) fun y ty hy => hfv y ty (by simpa [LExpr.freeVars] using hy)
  | app m fn arg ihf iha =>
    intro Δ τ h h' bv hfv
    obtain ⟨aty, hf, ha⟩ := HasTypeA.app_inv h
    show LExpr.denote tc op fv vt bv (.app m (fn.relabelFvars ρ) (arg.relabelFvars ρ)) τ h' = _
    rw [denote_app bv (hf.relabelFvars ρ) (ha.relabelFvars ρ) h', denote_app bv hf ha h]
    rw [ihf hf _ bv fun y ty hy => hfv y ty (by simp [LExpr.freeVars, hy]),
      iha ha _ bv fun y ty hy => hfv y ty (by simp [LExpr.freeVars, hy])]
  | ite m c t e ihc iht ihe =>
    intro Δ τ h h' bv hfv
    obtain ⟨hc, ht, he⟩ := HasTypeA.ite_inv h
    show LExpr.denote tc op fv vt bv
      (.ite m (c.relabelFvars ρ) (t.relabelFvars ρ) (e.relabelFvars ρ)) τ h' = _
    rw [denote_ite bv (hc.relabelFvars ρ) (ht.relabelFvars ρ) (he.relabelFvars ρ) h',
      denote_ite bv hc ht he h]
    rw [ihc hc _ bv fun y ty hy => hfv y ty (by simp [LExpr.freeVars, hy]),
      iht ht _ bv fun y ty hy => hfv y ty (by simp [LExpr.freeVars, hy]),
      ihe he _ bv fun y ty hy => hfv y ty (by simp [LExpr.freeVars, hy])]
  | eq m e1 e2 ih1 ih2 =>
    intro Δ τ h h' bv hfv
    obtain ⟨ty, hτ, h1, h2⟩ := HasTypeA.eq_inv h
    subst hτ
    have i1 := ih1 h1 (h1.relabelFvars ρ) bv fun y ty hy => hfv y ty (by simp [LExpr.freeVars, hy])
    have i2 := ih2 h2 (h2.relabelFvars ρ) bv fun y ty hy => hfv y ty (by simp [LExpr.freeVars, hy])
    show LExpr.denote tc op fv vt bv (.eq m (e1.relabelFvars ρ) (e2.relabelFvars ρ)) _ h' = _
    by_cases hv : LExpr.denote tc op fv₀ vt bv e1 ty h1 = LExpr.denote tc op fv₀ vt bv e2 ty h2
    · rw [denote_eq_true bv h1 h2 h hv,
        denote_eq_true bv (h1.relabelFvars ρ) (h2.relabelFvars ρ) h' (by rw [i1, i2]; exact hv)]
    · rw [denote_eq_false bv h1 h2 h hv,
        denote_eq_false bv (h1.relabelFvars ρ) (h2.relabelFvars ρ) h'
          (by rw [i1, i2]; exact hv)]
  | quant m k name uty tr body _ ihb =>
    intro Δ τ h h' bv hfv
    cases uty with
    | none => exact absurd (LExpr.HasTypeA_to_typeCheck h) (by simp [LExpr.typeCheck])
    | some qty =>
      obtain ⟨_, hτ, _, hbd⟩ := HasTypeA.quant_inv h
      subst hτ
      exact denote_quant_congr (hbd.relabelFvars ρ) hbd h' h fun x =>
        ihb hbd (hbd.relabelFvars ρ) (.cons x bv) fun y ty hy =>
          hfv y ty (by simp [LExpr.freeVars, hy])

end Rename

end -- public section

end Lambda
