/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.SeparationSpec
public import Strata.Languages.Core.Logic.ContractToSeparationTriple
import all Strata.DL.Lambda.Denote.LExprDenote
import all Strata.DL.Lambda.Denote.LExprDenoteProps
import all Strata.DL.Lambda.Denote.LExprDenoteSubst
import all Strata.DL.Lambda.Denote.LExprAnnotated
import all Strata.DL.Lambda.LExprWFProps
import all Strata.DL.Lambda.DenoteEval.LExprDenoteEval
import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalProps
import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalSubst
import Strata.Languages.Core.Logic.ContractToHoareTripleProps
import all Strata.DL.Lambda.Denote.LExprDenoteCompute
import Strata.Languages.Core.FactoryOpsEvalProps.MapEvalProps
import Strata.Languages.Core.FactoryOpsEvalProps.BoolEvalProps
import Strata.Languages.Core.ProcedureProps
import Strata.Util.ListMapProps

/-! # From a separation specification to a whole-heap contract

A procedure specified with `spec separation(h) { requires P; ensures Q; }` has the whole-heap
contract `Core.SeparationSpec.separationSpec`, and its body is proved on the heap fragment it
owns, against the fragment contract `Core.SeparationSpec.fragmentSpec`
(`Core.Logic.Separation.Procedure.contractSepTripleTotal`).
`Core.Logic.Separation.Procedure.contractTripleTotal_of_contractSepTripleTotal` derives the
whole-heap contract (`Core.Logic.Hoare.Procedure.contractTripleTotal`), which a caller uses, from
the fragment one. It reads the two contracts against each other with
`Core.SeparationSpec.frag_of_eval_preWrap`, which splits the entry heap into the fragment `P`
describes and a rest, and `Core.SeparationSpec.eval_postWrap_of_frag`, which joins the fragment
`Q` describes at the exit with the same rest. The body keeps the rest by the frame rule, and the
`old` snapshot of the heap by `Core.Logic.HoareTotal.keep_var`.
`Core.Logic.Separation.Procedure.contractSepTriple_of_contractSepTripleTotal` reads a total
fragment contract as a partial one.
-/

public section

namespace Core.SeparationSpec

open Lambda Core.Logic.Separation
open Strata.Logic.Separation (HeapSplit star lift)

/-- **Evaluating a fragment clause.**  `e` evaluates, in a store `σ'` holding `mv` at `x` and
    agreeing with `σ` on the other free variables of `e`, to the denotation that closing `x`
    in `e` has in `σ` with the bound variable holding `mv`. -/
private theorem eval_eq_of_varClose {f : Core.Expression.Factory} {σ σ' : Core.CoreStore}
    {e : Core.Expression.Expr} {x : Core.Expression.Ident} {τ : LMonoTy} (hτ : τ.IsGround)
    {mv : SortDenote f.model.tcInterp (τ.substTyVars f.tyVarVal)}
    (hlc : e.lcAt 0 = true) (hann : ∀ ty, (x, ty) ∈ e.freeVars → ty = some τ)
    (hσx : ValStore.ann (T := CoreLParams) σ x = some τ)
    (hσ'x : σ' x = some ⟨f.model.tcInterp, τ.substTyVars f.tyVarVal, mv⟩)
    (hagree : ∀ y ty, (y, ty) ∈ e.freeVars → y ≠ x → σ' y = σ y)
    (hdef : ValStore.Defines (T := CoreLParams) σ f.model.tcInterp
      (LExpr.varClose 0 (x, some τ) e))
    (hc : ((LExpr.varClose 0 (x, some τ) e).annotateFvars
      (ValStore.ann (T := CoreLParams) σ)).HasTypeA [τ] .bool) :
    Core.Expression.eval f σ' e = some (SemValue.ofBool f.model.tcInterp
      (letI := f.model.allInhabited
       LExpr.denote f.model.tcInterp f.model.opInterp
        (ValStore.fvarVal (T := CoreLParams) f.model.tcInterp σ) f.tyVarVal (.cons mv .nil) _
        .bool hc)) := by
  letI := f.model.allInhabited
  have hτv : (τ.substTyVars f.tyVarVal).toMonoTy = τ :=
    hτ.substTyVars_eq _ refTyVarVal ▸ hτ
  have hann' : ∀ y ty, (y, ty) ∈ e.freeVars →
      ValStore.ann (T := CoreLParams) σ' y = ValStore.ann (T := CoreLParams) σ y := by
    intro y ty hy
    by_cases hyx : y = x
    · subst hyx; rw [hσx]; simp [ValStore.ann, hσ'x, hτv]
    · simp [ValStore.ann, hagree y ty hy hyx]
  have hê : e.annotateFvars (ValStore.ann (T := CoreLParams) σ') =
      e.annotateFvars (ValStore.ann (T := CoreLParams) σ) := LExpr.annotateFvars_congr e hann'
  have hcomm := LExpr.annotateFvars_varClose (k := 0) hann hσx
  have hc' : (LExpr.varClose 0 (x, some τ)
      (e.annotateFvars (ValStore.ann (T := CoreLParams) σ))).HasTypeA [τ] .bool := hcomm ▸ hc
  have hlc' : (e.annotateFvars (ValStore.ann (T := CoreLParams) σ)).lcAt 0 = true :=
    LExpr.lcAt_annotateFvars.trans hlc
  have he₀ : (e.annotateFvars (ValStore.ann (T := CoreLParams) σ)).HasTypeA [] .bool := by
    apply LExpr.typeCheck_to_HasTypeA
    have := typeCheck_varClose (Δ₁ := []) (x := x) (τx := τ) hlc'
    simp only [List.nil_append, List.length_nil] at this
    rw [← this]; exact LExpr.HasTypeA_to_typeCheck hc'
  have he : (e.annotateFvars (ValStore.ann (T := CoreLParams) σ')).HasTypeA [] .bool := hê ▸ he₀
  have hdef' : ValStore.Defines (T := CoreLParams) σ' f.model.tcInterp e := by
    intro y hy
    rw [getVars_eq_freeVars_idents] at hy
    obtain ⟨⟨y', ty⟩, hmem, rfl⟩ := List.mem_map.mp hy
    by_cases hyx : y' = x
    · subst hyx; exact ⟨_, hσ'x, rfl⟩
    · rw [hagree _ _ hmem hyx]
      exact hdef y' (LExpr.mem_getVars_of_mem_freeVars
        ((LExpr.mem_freeVars_varClose (T := CoreLParams)).mpr ⟨hmem, fun h => hyx h.1⟩))
  show LExpr.denoteEval f σ' e = _
  refine (LExpr.denoteEval_eq_ofBool_iff (T := CoreLParams)).mpr ⟨hdef', he, ?_⟩
  rw [denote_congr_expr _ _ _ _ hê he he₀]
  rw [denote_varClose_of_agree _ _ (ValStore.fvarVal (T := CoreLParams) f.model.tcInterp σ) _
    (val := mv) .nil he₀ hc' (ValStore.fvarVal_of_eq hσ'x) ?_]
  · exact denote_congr_expr _ _ _ _ hcomm.symm hc' hc
  · intro y ty hmem hne
    obtain ⟨⟨ty', hy'⟩, hann2⟩ := LExpr.mem_freeVars_annotateFvars hmem
    by_cases hyx : y = x
    · subst hyx; exact absurd ⟨rfl, Option.some.inj (hann2 τ hσx)⟩ hne
    · simp [ValStore.fvarVal, hagree y ty' hy' hyx]


/-- The denotation of `Map.sepConj(hE, P1, P2, dE)`: the model's `Map.sepConj` at the
    denotations of its arguments. -/
private theorem denote_sepConjE {f : Core.Expression.Factory}
    {fv : FreeVarVal CoreLParams f.model.tcInterp}
    {Δ : List LMonoTy} {bv : BVarVal f.model.tcInterp f.tyVarVal Δ} {m : Core.ExpressionMetadata}
    {K V : LMonoTy} {hE P1 P2 dE : Core.Expression.Expr}
    (h1 : LExpr.HasTypeA Δ hE (heapTy K V))
    (h2 : LExpr.HasTypeA Δ P1 (.arrow (heapTy K V) .bool))
    (h3 : LExpr.HasTypeA Δ P2 (.arrow (heapTy K V) .bool)) (h4 : LExpr.HasTypeA Δ dE V)
    (h : LExpr.HasTypeA Δ (sepConjE m K V hE P1 P2 dE) .bool) :
    LExpr.denote f.model.tcInterp f.model.opInterp fv f.tyVarVal bv (sepConjE m K V hE P1 P2 dE)
        .bool h =
      Core.mapSepConjInterp f.model (K.substTyVars f.tyVarVal) (V.substTyVars f.tyVarVal)
        (LExpr.denote f.model.tcInterp f.model.opInterp fv f.tyVarVal bv hE _ h1)
        (LExpr.denote f.model.tcInterp f.model.opInterp fv f.tyVarVal bv P1 _ h2)
        (LExpr.denote f.model.tcInterp f.model.opInterp fv f.tyVarVal bv P2 _ h3)
        (LExpr.denote f.model.tcInterp f.model.opInterp fv f.tyVarVal bv dE _ h4) := by
  have hop : LExpr.HasTypeA Δ (.op m ⟨"Map.sepConj", ()⟩ (some (Core.mapSepConjTy K V)) :
      Core.Expression.Expr) (Core.mapSepConjTy K V) := .op
  show LExpr.denote _ _ _ _ _ (.app m (.app m (.app m (.app m
    (.op m ⟨"Map.sepConj", ()⟩ (some (Core.mapSepConjTy K V))) hE) P1) P2) dE) .bool h = _
  rw [denote_app bv (.app (.app (.app hop h1) h2) h3) h4 h,
    denote_app bv (.app (.app hop h1) h2) h3 _, denote_app bv (.app hop h1) h2 _,
    denote_app bv hop h1 _, denote_op]
  rfl


/-- **Reading the whole-heap precondition.**  Where the heap `h` holds the map `mv`, the
    whole-heap precondition of `P` splits the heap `mv` holds into the heap of a map `m₁` and a
    rest, and `P` holds in every store holding `m₁` at `h` and agreeing with `σ` on the other
    free variables of `P`. -/
theorem frag_of_eval_preWrap {f : Core.Expression.Factory}
    (hsep : f.factory["Map.sepConj"]? = some Core.mapSepConjFunc.func)
    (hsplit : f.factory["Map.split"]? = some Core.mapSplitFunc.func)
    (hand : f.factory["Bool.And"]? = some (Lambda.boolAndFunc (T := CoreLParams)).func)
    {κ : HeapKind} {h : Core.Expression.Ident} {m : Core.ExpressionMetadata}
    {P : Core.Expression.Expr} (hlc : P.lcAt 0 = true)
    (hann : ∀ ty, (h, ty) ∈ P.freeVars → ty = some (heapTy κ.K κ.V))
    {σ : Core.CoreStore} {mv : SortDenote f.model.tcInterp (κ.keySort f) →
      SortDenote f.model.tcInterp (κ.sort f)}
    (hh : σ h = some (Core.keyMapVal f (κ.keySort f) (κ.sort f) mv))
    (hev : Core.Expression.eval f σ (preWrap m h κ.K κ.V κ.u P) = some
      (Imperative.HasBool.ttVal f)) :
    ∃ m₁ m₂ : SortDenote f.model.tcInterp (κ.keySort f) → SortDenote f.model.tcInterp (κ.sort f),
      HeapSplit (heapOf f.model (κ.keySort f) (κ.sort f) (κ.key f) (κ.unalloc f) mv)
        (heapOf f.model (κ.keySort f) (κ.sort f) (κ.key f) (κ.unalloc f) m₁)
        (heapOf f.model (κ.keySort f) (κ.sort f) (κ.key f) (κ.unalloc f) m₂) ∧
      ∀ σ' : Core.CoreStore, σ' h = some (Core.keyMapVal f (κ.keySort f) (κ.sort f) m₁) →
        (∀ y ty, (y, ty) ∈ P.freeVars → y ≠ h → σ' y = σ y) →
        Core.Expression.eval f σ' P = some (Imperative.HasBool.ttVal f) := by
  letI := f.model.allInhabited
  have hτg : (heapTy κ.K κ.V).IsGround := Core.keyMapTy_isGround κ.keyGround κ.ground
  have hannh : ValStore.ann (T := CoreLParams) σ h = some (heapTy κ.K κ.V) := by
    simp only [ValStore.ann, hh, Option.map_some]
    have h' : ((heapTy κ.K κ.V).substTyVars f.tyVarVal).toMonoTy = heapTy κ.K κ.V :=
      hτg.substTyVars_eq _ refTyVarVal ▸ hτg
    exact congrArg some h'
  obtain ⟨hD, hT, hden⟩ := (LExpr.denoteEval_eq_ofBool_iff (T := CoreLParams)).mp hev
  obtain ⟨-, hTu, hdu⟩ :=
    (LExpr.denoteEval_eq_mk_iff (T := CoreLParams) κ.ground).mp (κ.eval_u f σ)
  have hshape : (preWrap m h κ.K κ.V κ.u P).annotateFvars (ValStore.ann (T := CoreLParams) σ) =
      sepConjE m κ.K κ.V (.read m h (some (heapTy κ.K κ.V)))
        (.abs m (preHeapBinder h κ.K κ.V P) (some (heapTy κ.K κ.V))
          ((LExpr.varClose 0 (heapVarT h κ.K κ.V) P).annotateFvars
          (ValStore.ann (T := CoreLParams) σ)))
        (.abs m "r" (some (heapTy κ.K κ.V)) (.const m (.boolConst true)))
        (κ.u.annotateFvars (ValStore.ann (T := CoreLParams) σ)) := by
    simp [preWrap, sepConjE, hannh, LExpr.boolConst]
  have hT' := hshape ▸ hT
  obtain ⟨hA⟩ : Nonempty (((LExpr.varClose 0 (heapVarT h κ.K κ.V) P).annotateFvars
      (ValStore.ann (T := CoreLParams) σ)).HasTypeA [heapTy κ.K κ.V] .bool) := by
    cases hT' with
    | app hf _ => cases hf with
      | app hf _ => cases hf with
        | app hf ha => cases hf with
          | app hop _ =>
            cases hop
            cases ha with
            | abs hb => exact ⟨hb⟩
  have hden' := (denote_congr_expr _ _ _ _ hshape hT hT').symm.trans hden
  rw [denote_sepConjE (.read (fun c hc => by simp at hc)) (.abs hA) (.abs (.const rfl)) hTu hT', denote_abs .nil hA,
    denote_fvar, hdu] at hden'
  have hfh : ValStore.fvarVal (T := CoreLParams) f.model.tcInterp σ h
      ((heapTy κ.K κ.V).substTyVars f.tyVarVal) = mv := ValStore.fvarVal_of_eq hh
  obtain ⟨m₁, m₂, hs, hp₁, -⟩ :=
    (mapSepConj_opInterp f.model hsep hsplit hand (κ.keySort f) (κ.sort f) (κ.key f)
      (κ.key_surj f) _ _ _ _).mp (hfh ▸ hden')
  refine ⟨m₁, m₂, hs, fun σ' hσ'h hagree => ?_⟩
  have hdef : ValStore.Defines (T := CoreLParams) σ f.model.tcInterp
      (LExpr.varClose 0 (h, some (heapTy κ.K κ.V)) P) :=
    hD.mono fun y ty hy => ⟨ty, by simp [preWrap, sepConjE, heapVarT, hy]⟩
  rw [eval_eq_of_varClose (mv := m₁) hτg hlc hann hannh hσ'h hagree hdef hA]
  exact congrArg (fun b => some (SemValue.ofBool f.model.tcInterp b)) hp₁


/-- `Map.sepConj(hE, P1, P2, dE)` has type `bool` when its arguments have the types of
    `Map.sepConj`. -/
private theorem sepConjE_hasTypeA {Δ : List LMonoTy} {m : Core.ExpressionMetadata}
    {K V : LMonoTy} {hE P1 P2 dE : Core.Expression.Expr}
    (h1 : LExpr.HasTypeA Δ hE (heapTy K V))
    (h2 : LExpr.HasTypeA Δ P1 (.arrow (heapTy K V) .bool))
    (h3 : LExpr.HasTypeA Δ P2 (.arrow (heapTy K V) .bool))
    (h4 : LExpr.HasTypeA Δ dE V) :
    LExpr.HasTypeA Δ (sepConjE m K V hE P1 P2 dE) .bool :=
  .app (.app (.app (.app .op h1) h2) h3) h4

/-- The denotation of `e₁ && e₂`, at a table holding Core's `Bool.And`: the conjunction of the
    denotations. -/
private theorem denote_boolAndE {f : Core.Expression.Factory}
    (hand : f.factory["Bool.And"]? = some (Lambda.boolAndFunc (T := CoreLParams)).func)
    {fv : FreeVarVal CoreLParams f.model.tcInterp}
    {Δ : List LMonoTy} {bv : BVarVal f.model.tcInterp f.tyVarVal Δ} {m : Core.ExpressionMetadata}
    {e₁ e₂ : Core.Expression.Expr}
    (h1 : LExpr.HasTypeA Δ e₁ .bool) (h2 : LExpr.HasTypeA Δ e₂ .bool)
    (h : LExpr.HasTypeA Δ (boolAndE m e₁ e₂) .bool) :
    LExpr.denote f.model.tcInterp f.model.opInterp fv f.tyVarVal bv (boolAndE m e₁ e₂) .bool h =
      (LExpr.denote f.model.tcInterp f.model.opInterp fv f.tyVarVal bv e₁ .bool h1 &&
        LExpr.denote f.model.tcInterp f.model.opInterp fv f.tyVarVal bv e₂ .bool h2) := by
  have hop : LExpr.HasTypeA Δ (.op m ⟨"Bool.And", ()⟩ (some (.arrow .bool (.arrow .bool .bool))) :
      Core.Expression.Expr) (.arrow .bool (.arrow .bool .bool)) := .op
  show LExpr.denote _ _ _ _ _ (.app m (.app m (.op m ⟨"Bool.And", ()⟩
    (some (.arrow .bool (.arrow .bool .bool)))) e₁) e₂) .bool h = _
  rw [denote_app bv (.app hop h1) h2 h, denote_app bv hop h1 _, denote_op]
  exact Core.boolAnd_opInterp_of_lookup f.model hand _ _

/-- `e₁ && e₂` has type `bool` when `e₁` and `e₂` do. -/
private theorem boolAndE_hasTypeA {Δ : List LMonoTy} {m : Core.ExpressionMetadata}
    {e₁ e₂ : Core.Expression.Expr} (h1 : LExpr.HasTypeA Δ e₁ .bool)
    (h2 : LExpr.HasTypeA Δ e₂ .bool) : LExpr.HasTypeA Δ (boolAndE m e₁ e₂) .bool :=
  .app (.app .op h1) h2

/-- The denotation of `e[k]`: the model's `select` at the denotations of `e` and `k`. -/
private theorem denote_selE {f : Core.Expression.Factory}
    {fv : FreeVarVal CoreLParams f.model.tcInterp}
    {Δ : List LMonoTy} {bv : BVarVal f.model.tcInterp f.tyVarVal Δ} {m : Core.ExpressionMetadata}
    {K V : LMonoTy} {e k : Core.Expression.Expr}
    (h1 : LExpr.HasTypeA Δ e (heapTy K V)) (h2 : LExpr.HasTypeA Δ k K)
    (h : LExpr.HasTypeA Δ (selE m K V e k) V) :
    LExpr.denote f.model.tcInterp f.model.opInterp fv f.tyVarVal bv (selE m K V e k) V h =
      Core.selectInterp f.model (K.substTyVars f.tyVarVal) (V.substTyVars f.tyVarVal)
        (LExpr.denote f.model.tcInterp f.model.opInterp fv f.tyVarVal bv e _ h1)
        (LExpr.denote f.model.tcInterp f.model.opInterp fv f.tyVarVal bv k _ h2) := by
  have hop : LExpr.HasTypeA Δ (.op m ⟨"select", ()⟩ (some (.arrow (heapTy K V) (.arrow K V))) :
      Core.Expression.Expr) (.arrow (heapTy K V) (.arrow K V)) := .op
  show LExpr.denote _ _ _ _ _ (.app m (.app m (.op m ⟨"select", ()⟩
    (some (.arrow (heapTy K V) (.arrow K V)))) e) k) V h = _
  rw [denote_app bv (.app hop h1) h2 h, denote_app bv hop h1 _, denote_op]
  rfl

/-- `e[k]` has the type of a cell when `e` is a heap and `k` an address. -/
private theorem selE_hasTypeA {Δ : List LMonoTy} {m : Core.ExpressionMetadata} {K V : LMonoTy}
    {e k : Core.Expression.Expr} (h1 : LExpr.HasTypeA Δ e (heapTy K V))
    (h2 : LExpr.HasTypeA Δ k K) : LExpr.HasTypeA Δ (selE m K V e k) V :=
  .app (.app .op h1) h2

/-- Two maps of the heap kind `κ` whose heaps are the same have the same cells. -/
private theorem select_eq_of_heapOf_eq {f : Core.Expression.Factory} {κ : HeapKind}
    {m₁ m₂ : SortDenote f.model.tcInterp (κ.keySort f) → SortDenote f.model.tcInterp (κ.sort f)}
    (h : heapOf f.model (κ.keySort f) (κ.sort f) (κ.key f) (κ.unalloc f) m₁ =
      heapOf f.model (κ.keySort f) (κ.sort f) (κ.key f) (κ.unalloc f) m₂)
    (x : SortDenote f.model.tcInterp (κ.keySort f)) :
    Core.selectInterp f.model (κ.keySort f) (κ.sort f) m₁ x =
      Core.selectInterp f.model (κ.keySort f) (κ.sort f) m₂ x := by
  have hx := congrFun h (κ.addr f x)
  unfold heapOf at hx
  rw [κ.key_addr f x] at hx
  exact cellOf_inj.mp hx

/-- **Establishing the whole-heap postcondition.**  Where the heap `h` holds the map `mv`
    and `old h` the map `mo`, the heap `mv` holds splits into the heap of `mF` and a rest `m₂`,
    and the heap `mo` holds into the heap of `m₀` and the same rest, the whole-heap
    postcondition of `Q`, given `P`, holds when `Q` holds in a store holding `mF` at `h` and
    `m₀` at `old h`, and agreeing with `σ` on the other free variables of `Q`, and `P` holds in a
    store holding at `h` a map `mP` with the cells of `m₀`, and agreeing with `σ` on the other
    free variables of `P`. -/
theorem eval_postWrap_of_frag {f : Core.Expression.Factory}
    (hsep : f.factory["Map.sepConj"]? = some Core.mapSepConjFunc.func)
    (hsplit : f.factory["Map.split"]? = some Core.mapSplitFunc.func)
    (hand : f.factory["Bool.And"]? = some (Lambda.boolAndFunc (T := CoreLParams)).func)
    {κ : HeapKind} {h : Core.Expression.Ident} {m : Core.ExpressionMetadata}
    {P Q : Core.Expression.Expr} (hlcP : P.lcAt 0 = true)
    (hannP : ∀ ty, (h, ty) ∈ P.freeVars → ty = some (heapTy κ.K κ.V))
    (hann : ∀ ty, (h, ty) ∈ Q.freeVars → ty = some (heapTy κ.K κ.V))
    (hanno : ∀ ty, (Core.CoreIdent.mkOld h.name, ty) ∈ Q.freeVars → ty = some (heapTy κ.K κ.V))
    {σ σ' σP : Core.CoreStore} {mv mo mF m₀ m₂ mP : SortDenote f.model.tcInterp (κ.keySort f) →
      SortDenote f.model.tcInterp (κ.sort f)}
    (hh : σ h = some (Core.keyMapVal f (κ.keySort f) (κ.sort f) mv))
    (ho : σ (Core.CoreIdent.mkOld h.name) = some (Core.keyMapVal f (κ.keySort f) (κ.sort f) mo))
    (hs : HeapSplit (heapOf f.model (κ.keySort f) (κ.sort f) (κ.key f) (κ.unalloc f) mv)
      (heapOf f.model (κ.keySort f) (κ.sort f) (κ.key f) (κ.unalloc f) mF) (heapOf f.model
        (κ.keySort f) (κ.sort f) (κ.key f) (κ.unalloc f) m₂))
    (hs₀ : HeapSplit (heapOf f.model (κ.keySort f) (κ.sort f) (κ.key f) (κ.unalloc f) mo)
      (heapOf f.model (κ.keySort f) (κ.sort f) (κ.key f) (κ.unalloc f) m₀) (heapOf f.model
        (κ.keySort f) (κ.sort f) (κ.key f) (κ.unalloc f) m₂))
    (hσ'h : σ' h = some (Core.keyMapVal f (κ.keySort f) (κ.sort f) mF))
    (hσ'o : σ' (Core.CoreIdent.mkOld h.name) = some (Core.keyMapVal f (κ.keySort f) (κ.sort f) m₀))
    (hagree : ∀ y ty, (y, ty) ∈ Q.freeVars → y ≠ h → y ≠ Core.CoreIdent.mkOld h.name →
      σ' y = σ y)
    (hq : Core.Expression.eval f σ' Q = some (Imperative.HasBool.ttVal f))
    (hσPh : σP h = some (Core.keyMapVal f (κ.keySort f) (κ.sort f) mP))
    (hagreeP : ∀ y ty, (y, ty) ∈ P.freeVars → y ≠ h → σP y = σ y)
    (hp : Core.Expression.eval f σP P = some (Imperative.HasBool.ttVal f))
    (hcells : heapOf f.model (κ.keySort f) (κ.sort f) (κ.key f) (κ.unalloc f) mP =
      heapOf f.model (κ.keySort f) (κ.sort f) (κ.key f) (κ.unalloc f) m₀) :
    Core.Expression.eval f σ (postWrap m h κ.K κ.V κ.u P Q) =
      some (Imperative.HasBool.ttVal f) := by
  letI := f.model.allInhabited
  have hτg : (heapTy κ.K κ.V).IsGround := Core.keyMapTy_isGround κ.keyGround κ.ground
  have hτv : ((heapTy κ.K κ.V).substTyVars f.tyVarVal).toMonoTy = heapTy κ.K κ.V :=
    hτg.substTyVars_eq _ refTyVarVal ▸ hτg
  have hne : Core.CoreIdent.mkOld h.name ≠ h := (Core.CoreIdent.ne_mkOld h).symm
  have hannh : ValStore.ann (T := CoreLParams) σ h = some (heapTy κ.K κ.V) := by
    simp only [ValStore.ann, hh, Option.map_some]; exact congrArg some hτv
  have hanno' : ValStore.ann (T := CoreLParams) σ (Core.CoreIdent.mkOld h.name) =
      some (heapTy κ.K κ.V) := by
    simp only [ValStore.ann, ho, Option.map_some]; exact congrArg some hτv
  obtain ⟨hDq, hTq, hdq⟩ := (LExpr.denoteEval_eq_ofBool_iff (T := CoreLParams)).mp hq
  obtain ⟨hDp, hTp, -⟩ := (LExpr.denoteEval_eq_ofBool_iff (T := CoreLParams)).mp hp
  obtain ⟨hDu, hTu, hdu⟩ :=
    (LExpr.denoteEval_eq_mk_iff (T := CoreLParams) κ.ground).mp (κ.eval_u f σ)
  have hlcu : (κ.u.annotateFvars (ValStore.ann (T := CoreLParams) σ)).lcAt 0 = true :=
    HasTypeA_nil_lcAt hTu
  -- `Q` reads alike in `σ` and `σ'` the annotations of its free variables.
  have hQa : Q.annotateFvars (ValStore.ann (T := CoreLParams) σ') =
      Q.annotateFvars (ValStore.ann (T := CoreLParams) σ) := by
    refine LExpr.annotateFvars_congr Q fun y ty hy => ?_
    by_cases hyh : y = h
    · subst hyh; rw [hannh]; simp only [ValStore.ann, hσ'h, Option.map_some]
      exact congrArg some hτv
    · by_cases hyo : y = Core.CoreIdent.mkOld h.name
      · subst hyo; rw [hanno']; simp only [ValStore.ann, hσ'o, Option.map_some]
        exact congrArg some hτv
      · simp [ValStore.ann, hagree y ty hy hyh hyo]
  have hTQ : (Q.annotateFvars (ValStore.ann (T := CoreLParams) σ)).HasTypeA [] .bool := hQa ▸ hTq
  -- `P` reads alike in `σ` and `σP` the annotations of its free variables.
  have hPa : P.annotateFvars (ValStore.ann (T := CoreLParams) σP) =
      P.annotateFvars (ValStore.ann (T := CoreLParams) σ) := by
    refine LExpr.annotateFvars_congr P fun y ty hy => ?_
    by_cases hyh : y = h
    · subst hyh; rw [hannh]; simp only [ValStore.ann, hσPh, Option.map_some]
      exact congrArg some hτv
    · simp [ValStore.ann, hagreeP y ty hy hyh]
  have hTP : (P.annotateFvars (ValStore.ann (T := CoreLParams) σ)).HasTypeA [] .bool := hPa ▸ hTp
  -- The closings of `Q` and of `P`.
  have hC1 : (LExpr.varClose 0 (h, some (heapTy κ.K κ.V))
      (Q.annotateFvars (ValStore.ann (T := CoreLParams) σ))).HasTypeA [heapTy κ.K κ.V] .bool := by
    apply LExpr.typeCheck_to_HasTypeA
    have := typeCheck_varClose (Δ₁ := []) (x := h) (τx := heapTy κ.K κ.V) (HasTypeA_nil_lcAt hTQ)
    simp only [List.nil_append, List.length_nil] at this
    rw [this]; exact LExpr.HasTypeA_to_typeCheck hTQ
  have hC2 : (LExpr.varClose 1 (Core.CoreIdent.mkOld h.name, some (heapTy κ.K κ.V))
      (LExpr.varClose 0 (h, some (heapTy κ.K κ.V))
        (Q.annotateFvars (ValStore.ann (T := CoreLParams) σ)))).HasTypeA
      [heapTy κ.K κ.V, heapTy κ.K κ.V] .bool := by
    apply LExpr.typeCheck_to_HasTypeA
    have := typeCheck_varClose (Δ₁ := [heapTy κ.K κ.V]) (x := Core.CoreIdent.mkOld h.name)
      (τx := heapTy κ.K κ.V) (HasTypeA_lcAt hC1)
    simp only [List.length_cons, List.length_nil, Nat.zero_add, List.cons_append,
      List.nil_append] at this
    rw [this]; exact LExpr.HasTypeA_to_typeCheck hC1
  have hPC1 : (LExpr.varClose 0 (h, some (heapTy κ.K κ.V))
      (P.annotateFvars (ValStore.ann (T := CoreLParams) σ))).HasTypeA [heapTy κ.K κ.V] .bool := by
    apply LExpr.typeCheck_to_HasTypeA
    have := typeCheck_varClose (Δ₁ := []) (x := h) (τx := heapTy κ.K κ.V) (HasTypeA_nil_lcAt hTP)
    simp only [List.nil_append, List.length_nil] at this
    rw [this]; exact LExpr.HasTypeA_to_typeCheck hTP
  have hPC2 : (LExpr.varClose 0 (h, some (heapTy κ.K κ.V))
      (P.annotateFvars (ValStore.ann (T := CoreLParams) σ))).HasTypeA
      [heapTy κ.K κ.V, heapTy κ.K κ.V] .bool := HasTypeA_append_right hPC1 [heapTy κ.K κ.V]
  -- The annotated postcondition.
  have hcomm : (LExpr.varClose 1 (heapVarT (Core.CoreIdent.mkOld h.name) κ.K κ.V)
      (LExpr.varClose 0 (heapVarT h κ.K κ.V) Q)).annotateFvars (ValStore.ann (T := CoreLParams) σ) =
      LExpr.varClose 1 (Core.CoreIdent.mkOld h.name, some (heapTy κ.K κ.V))
        (LExpr.varClose 0 (h, some (heapTy κ.K κ.V))
          (Q.annotateFvars (ValStore.ann (T := CoreLParams) σ))) := by
    rw [heapVarT, heapVarT, LExpr.annotateFvars_varClose (fun ty hy => hanno ty
      ((LExpr.mem_freeVars_varClose (T := CoreLParams)).mp hy).1) hanno',
      LExpr.annotateFvars_varClose hann hannh]
  have hcommP : (LExpr.varClose 0 (heapVarT h κ.K κ.V) P).annotateFvars
      (ValStore.ann (T := CoreLParams) σ) = LExpr.varClose 0 (h, some (heapTy κ.K κ.V))
        (P.annotateFvars (ValStore.ann (T := CoreLParams) σ)) := by
    rw [heapVarT, LExpr.annotateFvars_varClose hannP hannh]
  let n := postNames h κ.K κ.V κ.u P Q
  have hshape : (postWrap m h κ.K κ.V κ.u P Q).annotateFvars
      (ValStore.ann (T := CoreLParams) σ) =
      .quant m .exist n.f0 (some (heapTy κ.K κ.V)) (.bvar m 0)
        (boolAndE m
          (.quant m .exist n.p0 (some (heapTy κ.K κ.V)) (.bvar m 0)
            (boolAndE m (LExpr.varClose 0 (h, some (heapTy κ.K κ.V))
                (P.annotateFvars (ValStore.ann (T := CoreLParams) σ)))
              (.quant m .all n.k (some κ.K) (.bvar m 0)
                (.eq m (selE m κ.K κ.V (.bvar m 1) (.bvar m 0))
                  (selE m κ.K κ.V (.bvar m 2) (.bvar m 0))))))
          (sepConjE m κ.K κ.V (.read m h (some (heapTy κ.K κ.V)))
            (.abs m n.h' (some (heapTy κ.K κ.V)) (LExpr.varClose 1
              (Core.CoreIdent.mkOld h.name, some (heapTy κ.K κ.V)) (LExpr.varClose 0
                (h, some (heapTy κ.K κ.V)) (Q.annotateFvars (ValStore.ann (T := CoreLParams) σ)))))
            (.abs m n.r (some (heapTy κ.K κ.V))
              (sepConjE m κ.K κ.V (.read m (Core.CoreIdent.mkOld h.name) (some (heapTy κ.K κ.V)))
                (.abs m n.f (some (heapTy κ.K κ.V)) (.eq m (.bvar m 0) (.bvar m 2)))
                (.abs m n.r' (some (heapTy κ.K κ.V)) (.eq m (.bvar m 0) (.bvar m 1)))
                (κ.u.annotateFvars (ValStore.ann (T := CoreLParams) σ))))
            (κ.u.annotateFvars (ValStore.ann (T := CoreLParams) σ)))) := by
    rw [← hcomm, ← hcommP]
    simp [n, postWrap, boolAndE, selE, sepConjE, hannh, hanno']
  have hu1 := HasTypeA_weaken (Δ := [heapTy κ.K κ.V]) hTu hlcu
  have hu2 := HasTypeA_weaken (Δ := [heapTy κ.K κ.V, heapTy κ.K κ.V]) hTu hlcu
  have hInner : LExpr.HasTypeA [heapTy κ.K κ.V, heapTy κ.K κ.V]
      (sepConjE m κ.K κ.V (.read m (Core.CoreIdent.mkOld h.name) (some (heapTy κ.K κ.V)))
        (.abs m n.f (some (heapTy κ.K κ.V)) (.eq m (.bvar m 0) (.bvar m 2)))
        (.abs m n.r' (some (heapTy κ.K κ.V)) (.eq m (.bvar m 0) (.bvar m 1)))
        (κ.u.annotateFvars (ValStore.ann (T := CoreLParams) σ))) .bool :=
    sepConjE_hasTypeA (.read (fun c hc => by simp at hc)) (.abs (.eq (.bvar rfl) (.bvar rfl)))
      (.abs (.eq (.bvar rfl) (.bvar rfl))) hu2
  have hS := sepConjE_hasTypeA (m := m) (hE := .read m h (some (heapTy κ.K κ.V)))
    (P1 := .abs m n.h' (some (heapTy κ.K κ.V)) (LExpr.varClose 1
      (Core.CoreIdent.mkOld h.name, some (heapTy κ.K κ.V)) (LExpr.varClose 0
        (h, some (heapTy κ.K κ.V)) (Q.annotateFvars (ValStore.ann (T := CoreLParams) σ)))))
    (P2 := .abs m n.r (some (heapTy κ.K κ.V)) (sepConjE m κ.K κ.V
      (.read m (Core.CoreIdent.mkOld h.name) (some (heapTy κ.K κ.V)))
      (.abs m n.f (some (heapTy κ.K κ.V)) (.eq m (.bvar m 0) (.bvar m 2)))
      (.abs m n.r' (some (heapTy κ.K κ.V)) (.eq m (.bvar m 0) (.bvar m 1)))
      (κ.u.annotateFvars (ValStore.ann (T := CoreLParams) σ))))
    (.read (fun c hc => by simp at hc)) (.abs hC2) (.abs hInner) hu1
  have hEq : LExpr.HasTypeA [κ.K, heapTy κ.K κ.V, heapTy κ.K κ.V]
      (.eq m (selE m κ.K κ.V (.bvar m 1) (.bvar m 0)) (selE m κ.K κ.V (.bvar m 2) (.bvar m 0)) :
        Core.Expression.Expr) .bool :=
    .eq (selE_hasTypeA (.bvar rfl) (.bvar rfl)) (selE_hasTypeA (.bvar rfl) (.bvar rfl))
  have hAll : LExpr.HasTypeA [heapTy κ.K κ.V, heapTy κ.K κ.V]
      (.quant m .all n.k (some κ.K) (.bvar m 0)
        (.eq m (selE m κ.K κ.V (.bvar m 1) (.bvar m 0)) (selE m κ.K κ.V (.bvar m 2) (.bvar m 0))) :
        Core.Expression.Expr) .bool := .quant (τ_tr := κ.K) (.bvar rfl) hEq
  have hAbody := boolAndE_hasTypeA (m := m) hPC2 hAll
  have hA : LExpr.HasTypeA [heapTy κ.K κ.V]
      (.quant m .exist n.p0 (some (heapTy κ.K κ.V)) (.bvar m 0)
        (boolAndE m (LExpr.varClose 0 (h, some (heapTy κ.K κ.V))
            (P.annotateFvars (ValStore.ann (T := CoreLParams) σ)))
          (.quant m .all n.k (some κ.K) (.bvar m 0)
            (.eq m (selE m κ.K κ.V (.bvar m 1) (.bvar m 0))
              (selE m κ.K κ.V (.bvar m 2) (.bvar m 0)))))) .bool :=
    .quant (τ_tr := heapTy κ.K κ.V) (.bvar rfl) hAbody
  have hBody := boolAndE_hasTypeA (m := m) hA hS
  have hW' : ((postWrap m h κ.K κ.V κ.u P Q).annotateFvars
      (ValStore.ann (T := CoreLParams) σ)).HasTypeA [] .bool := by
    rw [hshape]
    exact .quant (τ_tr := heapTy κ.K κ.V) (.bvar rfl) hBody
  -- Every free variable is bound.
  have hdef : ValStore.Defines (T := CoreLParams) σ f.model.tcInterp
      (postWrap m h κ.K κ.V κ.u P Q) := by
    intro y hy
    rw [getVars_eq_freeVars_idents] at hy
    obtain ⟨⟨y', ty⟩, hmem, rfl⟩ := List.mem_map.mp hy
    by_cases hyh : y' = h
    · subst hyh; exact ⟨_, hh, rfl⟩
    by_cases hyo : y' = Core.CoreIdent.mkOld h.name
    · subst hyo; exact ⟨_, ho, rfl⟩
    have hQ : ∀ ty, (y', ty) ∈ (LExpr.varClose 1 (Core.CoreIdent.mkOld h.name, some
      (heapTy κ.K κ.V))
        (LExpr.varClose 0 (h, some (heapTy κ.K κ.V)) Q)).freeVars →
        ∃ v, σ y' = some v ∧ v.tc = f.model.tcInterp := fun ty hc => by
      obtain ⟨h1, -⟩ := (LExpr.mem_freeVars_varClose (T := CoreLParams)).mp hc
      obtain ⟨h2, -⟩ := (LExpr.mem_freeVars_varClose (T := CoreLParams)).mp h1
      rw [← hagree _ _ h2 hyh hyo]; exact hDq y' (LExpr.mem_getVars_of_mem_freeVars h2)
    have hP : ∀ ty, (y', ty) ∈ (LExpr.varClose 0 (h, some (heapTy κ.K κ.V)) P).freeVars →
        ∃ v, σ y' = some v ∧ v.tc = f.model.tcInterp := fun ty hc => by
      obtain ⟨h1, -⟩ := (LExpr.mem_freeVars_varClose (T := CoreLParams)).mp hc
      rw [← hagreeP _ _ h1 hyh]; exact hDp y' (LExpr.mem_getVars_of_mem_freeVars h1)
    have hU : ∀ ty, (y', ty) ∈ κ.u.freeVars → ∃ v, σ y' = some v ∧ v.tc = f.model.tcInterp :=
      fun ty hu => hDu y' (LExpr.mem_getVars_of_mem_freeVars hu)
    simp only [postWrap, boolAndE, selE, sepConjE, heapVarT,
      LExpr.freeVars_op, LExpr.freeVars_bvar,
      LExpr.freeVars_read_identifier, LExpr.freeVars_abs_gen, LExpr.freeVars_app, LExpr.freeVars_eq,
      LExpr.freeVars_quant, List.mem_append,
      List.mem_singleton, List.nil_append, List.append_nil, or_assoc] at hmem
    rcases hmem with hm | hm | hm | hm | hm | hm
    all_goals first
      | exact absurd (Prod.mk.inj hm).1 hyh
      | exact absurd (Prod.mk.inj hm).1 hyo
      | exact hP _ hm
      | exact hQ _ hm
      | exact hU _ hm
  show LExpr.denoteEval f σ _ = _
  refine (LExpr.denoteEval_eq_ofBool_iff (T := CoreLParams)).mpr ⟨hdef, hW', ?_⟩
  rw [denote_congr_expr _ _ _ _ hshape hW' (hshape ▸ hW')]
  refine denote_quant_exist_true .nil hBody _ m₀ ?_
  have hfh : ValStore.fvarVal (T := CoreLParams) f.model.tcInterp σ h
      ((heapTy κ.K κ.V).substTyVars f.tyVarVal) = mv := ValStore.fvarVal_of_eq hh
  have hfo : ValStore.fvarVal (T := CoreLParams) f.model.tcInterp σ
      (Core.CoreIdent.mkOld h.name) ((heapTy κ.K κ.V).substTyVars f.tyVarVal) = mo :=
    ValStore.fvarVal_of_eq ho
  rw [denote_boolAndE hand hA hS]
  refine (Bool.and_eq_true _ _).mpr ⟨?_, ?_⟩
  · -- The entry fragment has the cells of a map satisfying `P`.
    refine denote_quant_exist_true _ hAbody hA mP ?_
    rw [denote_boolAndE hand hPC2 hAll]
    refine (Bool.and_eq_true _ _).mpr ⟨?_, ?_⟩
    · have hdefP : ValStore.Defines (T := CoreLParams) σ f.model.tcInterp
          (LExpr.varClose 0 (h, some (heapTy κ.K κ.V)) P) := fun y hy => by
        rw [getVars_eq_freeVars_idents] at hy
        obtain ⟨⟨y', ty⟩, hmem, rfl⟩ := List.mem_map.mp hy
        obtain ⟨h1, hnh⟩ := (LExpr.mem_freeVars_varClose (T := CoreLParams)).mp hmem
        have hyh : y' ≠ h := fun he => hnh ⟨he, hannP ty (he ▸ h1)⟩
        rw [← hagreeP _ _ h1 hyh]; exact hDp y' (LExpr.mem_getVars_of_mem_freeVars h1)
      have hev := eval_eq_of_varClose (mv := mP) hτg hlcP hannP hannh hσPh hagreeP hdefP
        (hcommP ▸ hPC1 : ((LExpr.varClose 0 (h, some (heapTy κ.K κ.V)) P).annotateFvars
          (ValStore.ann (T := CoreLParams) σ)).HasTypeA [heapTy κ.K κ.V] .bool)
      rw [hp] at hev
      have hd := SemValue.ofBool_injective (Option.some.inj hev)
      refine Eq.trans ?_ hd.symm
      refine (denote_suffix_irrel _ _ _ _ (Δ₁ := [heapTy κ.K κ.V]) (Δ₂ := [heapTy κ.K κ.V])
        (Δ₂' := []) (HasTypeA_lcAt hPC1) hPC2 hPC1 (.cons mP .nil) (.cons m₀ .nil) .nil).trans ?_
      exact denote_congr_expr _ _ _ _ hcommP.symm hPC1 _
    · refine denote_quant_all_true _ hEq hAll fun x => ?_
      refine denote_eq_true _ (selE_hasTypeA (.bvar rfl) (.bvar rfl))
        (selE_hasTypeA (.bvar rfl) (.bvar rfl)) hEq ?_
      rw [denote_selE (.bvar rfl) (.bvar rfl), denote_selE (.bvar rfl) (.bvar rfl)]
      simp only [denote_bvar]
      exact select_eq_of_heapOf_eq hcells x
  · -- The heap is a fragment satisfying `Q` and the rest the entry heap held besides `m₀`.
    have hdu1 := (denote_irrel_of_lcAt _ _ _ _ hlcu hu1 hTu (.cons m₀ .nil) .nil).trans hdu
    have hdu2 := (denote_irrel_of_lcAt _ _ _ _ hlcu hu2 hTu (.cons m₂ (.cons m₀ .nil))
      .nil).trans hdu
    rw [denote_sepConjE (.read (fun c hc => by simp at hc)) (.abs hC2) (.abs hInner) hu1 _, denote_abs _ hC2,
      denote_abs _ hInner, denote_fvar, hdu1]
    refine (mapSepConj_opInterp f.model hsep hsplit hand (κ.keySort f) (κ.sort f) (κ.key f)
        (κ.key_surj f) _ _ _ _).mpr
      ⟨mF, m₂, hfh ▸ hs, ?_, ?_⟩
    · -- The fragment satisfies `Q`, with `m₀` for `old h`.
      have hdq' := (denote_congr_expr _ _ _ _ hQa hTq hTQ).symm.trans hdq
      have e1 := denote_varClose_of_agree f.model.tcInterp f.model.opInterp
        (ValStore.fvarVal (T := CoreLParams) f.model.tcInterp σ') f.tyVarVal
        (τx := heapTy κ.K κ.V) (val := mF) .nil hTQ hC1 (ValStore.fvarVal_of_eq hσ'h)
        (fun _ _ _ _ => rfl)
      have e2 := denote_varClose_of_agree f.model.tcInterp f.model.opInterp
        (ValStore.fvarVal (T := CoreLParams) f.model.tcInterp σ) f.tyVarVal
        (fvarVal' := ValStore.fvarVal (T := CoreLParams) f.model.tcInterp σ')
        (τx := heapTy κ.K κ.V) (Δ₁ := [heapTy κ.K κ.V]) (val := m₀) (.cons mF .nil) hC1 hC2
        (ValStore.fvarVal_of_eq hσ'o) (fun y ty hmem hne' => by
          obtain ⟨hyQ, hnh⟩ := (LExpr.mem_freeVars_varClose (T := CoreLParams)).mp hmem
          obtain ⟨⟨ty', hy'⟩, hann2⟩ := LExpr.mem_freeVars_annotateFvars hyQ
          by_cases hyh : y = h
          · subst hyh; exact absurd ⟨rfl, hann2 _ hannh⟩ hnh
          · by_cases hyo : y = Core.CoreIdent.mkOld h.name
            · subst hyo; exact absurd ⟨rfl, Option.some.inj (hann2 _ hanno')⟩ hne'
            · simp [ValStore.fvarVal, hagree y ty' hy' hyh hyo])
      exact e2.symm.trans (e1.symm.trans hdq')
    · -- The rest is what the entry heap held besides `m₀`.
      show LExpr.denote _ _ _ _ _ _ _ hInner = Bool.true
      rw [denote_sepConjE (.read (fun c hc => by simp at hc)) (.abs (.eq (.bvar rfl) (.bvar rfl)))
        (.abs (.eq (.bvar rfl) (.bvar rfl))) hu2 _, denote_abs _ (.eq (.bvar rfl) (.bvar rfl)),
        denote_abs _ (.eq (.bvar rfl) (.bvar rfl)), denote_fvar, hdu2]
      exact (mapSepConj_opInterp f.model hsep hsplit hand (κ.keySort f) (κ.sort f) (κ.key f)
        (κ.key_surj f) _ _ _ _).mpr
        ⟨m₀, m₂, hfo ▸ hs₀, denote_eq_true _ (.bvar rfl) (.bvar rfl) _ (by simp only [denote_bvar]; try rfl),
          denote_eq_true _ (.bvar rfl) (.bvar rfl) _ (by simp only [denote_bvar]; try rfl)⟩

/-! ## A caller's reading of a separation specification -/

/-- **Establishing the whole-heap precondition**, as a caller does.  Where the heap `h` holds
    the map `mv`, which splits into the heap of `m₁` and a rest, the whole-heap precondition of
    `P` holds when `P` holds in a store holding `m₁` at `h` and agreeing with `σ` on the other
    free variables of `P`. -/
theorem eval_preWrap_of_frag {f : Core.Expression.Factory}
    (hsep : f.factory["Map.sepConj"]? = some Core.mapSepConjFunc.func)
    (hsplit : f.factory["Map.split"]? = some Core.mapSplitFunc.func)
    (hand : f.factory["Bool.And"]? = some (Lambda.boolAndFunc (T := CoreLParams)).func)
    {κ : HeapKind} {h : Core.Expression.Ident} {m : Core.ExpressionMetadata}
    {P : Core.Expression.Expr}
    (hann : ∀ ty, (h, ty) ∈ P.freeVars → ty = some (heapTy κ.K κ.V))
    {σ σ' : Core.CoreStore} {mv m₁ m₂ : SortDenote f.model.tcInterp (κ.keySort f) →
      SortDenote f.model.tcInterp (κ.sort f)}
    (hh : σ h = some (Core.keyMapVal f (κ.keySort f) (κ.sort f) mv))
    (hs : HeapSplit (heapOf f.model (κ.keySort f) (κ.sort f) (κ.key f) (κ.unalloc f) mv)
      (heapOf f.model (κ.keySort f) (κ.sort f) (κ.key f) (κ.unalloc f) m₁) (heapOf f.model
        (κ.keySort f) (κ.sort f) (κ.key f) (κ.unalloc f) m₂))
    (hσ'h : σ' h = some (Core.keyMapVal f (κ.keySort f) (κ.sort f) m₁))
    (hagree : ∀ y ty, (y, ty) ∈ P.freeVars → y ≠ h → σ' y = σ y)
    (hp : Core.Expression.eval f σ' P = some (Imperative.HasBool.ttVal f)) :
    Core.Expression.eval f σ (preWrap m h κ.K κ.V κ.u P) = some (Imperative.HasBool.ttVal f) := by
  letI := f.model.allInhabited
  have hτg : (heapTy κ.K κ.V).IsGround := Core.keyMapTy_isGround κ.keyGround κ.ground
  have hτv : ((heapTy κ.K κ.V).substTyVars f.tyVarVal).toMonoTy = heapTy κ.K κ.V :=
    hτg.substTyVars_eq _ refTyVarVal ▸ hτg
  have hannh : ValStore.ann (T := CoreLParams) σ h = some (heapTy κ.K κ.V) := by
    simp only [ValStore.ann, hh, Option.map_some]; exact congrArg some hτv
  obtain ⟨hDp, hTp, hdp⟩ := (LExpr.denoteEval_eq_ofBool_iff (T := CoreLParams)).mp hp
  obtain ⟨hDu, hTu, hdu⟩ :=
    (LExpr.denoteEval_eq_mk_iff (T := CoreLParams) κ.ground).mp (κ.eval_u f σ)
  have hPa : P.annotateFvars (ValStore.ann (T := CoreLParams) σ') =
      P.annotateFvars (ValStore.ann (T := CoreLParams) σ) := by
    refine LExpr.annotateFvars_congr P fun y ty hy => ?_
    by_cases hyh : y = h
    · subst hyh; rw [hannh]; simp only [ValStore.ann, hσ'h, Option.map_some]
      exact congrArg some hτv
    · simp [ValStore.ann, hagree y ty hy hyh]
  have hTP : (P.annotateFvars (ValStore.ann (T := CoreLParams) σ)).HasTypeA [] .bool := hPa ▸ hTp
  have hC1 : (LExpr.varClose 0 (h, some (heapTy κ.K κ.V))
      (P.annotateFvars (ValStore.ann (T := CoreLParams) σ))).HasTypeA [heapTy κ.K κ.V] .bool := by
    apply LExpr.typeCheck_to_HasTypeA
    have := typeCheck_varClose (Δ₁ := []) (x := h) (τx := heapTy κ.K κ.V) (HasTypeA_nil_lcAt hTP)
    simp only [List.nil_append, List.length_nil] at this
    rw [this]; exact LExpr.HasTypeA_to_typeCheck hTP
  have hcomm : (LExpr.varClose 0 (heapVarT h κ.K κ.V) P).annotateFvars
      (ValStore.ann (T := CoreLParams) σ) = LExpr.varClose 0 (h, some (heapTy κ.K κ.V))
        (P.annotateFvars (ValStore.ann (T := CoreLParams) σ)) :=
    LExpr.annotateFvars_varClose hann hannh
  have hshape : (preWrap m h κ.K κ.V κ.u P).annotateFvars (ValStore.ann (T := CoreLParams) σ) =
      sepConjE m κ.K κ.V (.read m h (some (heapTy κ.K κ.V)))
        (.abs m (preHeapBinder h κ.K κ.V P) (some (heapTy κ.K κ.V))
          (LExpr.varClose 0 (h, some (heapTy κ.K κ.V))
            (P.annotateFvars (ValStore.ann (T := CoreLParams) σ))))
        (.abs m "r" (some (heapTy κ.K κ.V)) (.const m (.boolConst true)))
        (κ.u.annotateFvars (ValStore.ann (T := CoreLParams) σ)) := by
    rw [← hcomm]
    simp [preWrap, sepConjE, hannh, LExpr.boolConst]
  have hW : ((preWrap m h κ.K κ.V κ.u P).annotateFvars
      (ValStore.ann (T := CoreLParams) σ)).HasTypeA [] .bool := by
    rw [hshape]; exact sepConjE_hasTypeA (.read (fun c hc => by simp at hc)) (.abs hC1) (.abs (.const rfl)) hTu
  have hdef : ValStore.Defines (T := CoreLParams) σ f.model.tcInterp
      (preWrap m h κ.K κ.V κ.u P) := by
    intro y hy
    rw [getVars_eq_freeVars_idents] at hy
    obtain ⟨⟨y', ty⟩, hmem, rfl⟩ := List.mem_map.mp hy
    simp only [preWrap, sepConjE, heapVarT, LExpr.boolConst,
      LExpr.freeVars_const, LExpr.freeVars_op,
      LExpr.freeVars_read_identifier, LExpr.freeVars_abs_gen, LExpr.freeVars_app,
      List.mem_append,
      List.mem_singleton, List.nil_append, List.append_nil] at hmem
    by_cases hyh : y' = h
    · subst hyh; exact ⟨_, hh, rfl⟩
    rcases hmem with (he | he) | he
    · exact absurd (Prod.mk.inj he).1 hyh
    · obtain ⟨h1, -⟩ := (LExpr.mem_freeVars_varClose (T := CoreLParams)).mp he
      rw [← hagree _ _ h1 hyh]; exact hDp y' (LExpr.mem_getVars_of_mem_freeVars h1)
    · exact hDu y' (LExpr.mem_getVars_of_mem_freeVars he)
  show LExpr.denoteEval f σ _ = _
  refine (LExpr.denoteEval_eq_ofBool_iff (T := CoreLParams)).mpr ⟨hdef, hW, ?_⟩
  rw [denote_congr_expr _ _ _ _ hshape hW (hshape ▸ hW),
    denote_sepConjE (.read (fun c hc => by simp at hc)) (.abs hC1) (.abs (.const rfl)) hTu _, denote_abs .nil hC1,
    denote_fvar, hdu]
  have hfh : ValStore.fvarVal (T := CoreLParams) f.model.tcInterp σ h
      ((heapTy κ.K κ.V).substTyVars f.tyVarVal) = mv := ValStore.fvarVal_of_eq hh
  refine (mapSepConj_opInterp f.model hsep hsplit hand (κ.keySort f) (κ.sort f) (κ.key f)
      (κ.key_surj f) _ _ _ _).mpr
    ⟨m₁, m₂, hfh ▸ hs, ?_, by rw [denote_abs (rty := .bool) .nil (.const rfl)]; exact denote_boolConst ..⟩
  have hdp' := (denote_congr_expr _ _ _ _ hPa hTp hTP).symm.trans hdp
  refine (denote_varClose_of_agree f.model.tcInterp f.model.opInterp
    (ValStore.fvarVal (T := CoreLParams) f.model.tcInterp σ) f.tyVarVal
    (fvarVal' := ValStore.fvarVal (T := CoreLParams) f.model.tcInterp σ')
    (τx := heapTy κ.K κ.V) (val := m₁) .nil hTP hC1 (ValStore.fvarVal_of_eq hσ'h)
    (fun y ty hmem hne' => ?_)).symm.trans hdp'
  obtain ⟨⟨ty', hy'⟩, hann2⟩ := LExpr.mem_freeVars_annotateFvars hmem
  by_cases hyh : y = h
  · subst hyh; exact absurd ⟨rfl, Option.some.inj (hann2 _ hannh)⟩ hne'
  · simp [ValStore.fvarVal, hagree y ty' hy' hyh]

/-- **Reading the whole-heap postcondition**, as a caller does.  Where the heap `h` holds the
    map `mv` and `old h` the map `mo`, the whole-heap postcondition of `Q`, given `P`, gives a final
    fragment `mF`, an entry fragment `f0` and a rest `r`: the heap `mv` holds splits into those
    of `mF` and `r`, the heap `mo` holds into those of `f0` and `r`, `Q` holds in every store
    holding `mF` at `h` and `f0` at `old h`, and agreeing with `σ` on the other free variables of
    `Q`, and `P` holds in every store holding at `h` a map `p0` with the cells of `f0`, and
    agreeing with `σ` on the other free variables of `P`. -/
theorem frag_of_eval_postWrap {f : Core.Expression.Factory}
    (hsep : f.factory["Map.sepConj"]? = some Core.mapSepConjFunc.func)
    (hsplit : f.factory["Map.split"]? = some Core.mapSplitFunc.func)
    (hand : f.factory["Bool.And"]? = some (Lambda.boolAndFunc (T := CoreLParams)).func)
    {κ : HeapKind} {h : Core.Expression.Ident} {m : Core.ExpressionMetadata}
    {P Q : Core.Expression.Expr} (hlcP : P.lcAt 0 = true)
    (hannP : ∀ ty, (h, ty) ∈ P.freeVars → ty = some (heapTy κ.K κ.V)) (hlc : Q.lcAt 0 = true)
    (hann : ∀ ty, (h, ty) ∈ Q.freeVars → ty = some (heapTy κ.K κ.V))
    (hanno : ∀ ty, (Core.CoreIdent.mkOld h.name, ty) ∈ Q.freeVars → ty = some (heapTy κ.K κ.V))
    {σ : Core.CoreStore} {mv mo : SortDenote f.model.tcInterp (κ.keySort f) →
      SortDenote f.model.tcInterp (κ.sort f)}
    (hh : σ h = some (Core.keyMapVal f (κ.keySort f) (κ.sort f) mv))
    (ho : σ (Core.CoreIdent.mkOld h.name) = some (Core.keyMapVal f (κ.keySort f) (κ.sort f) mo))
    (hev : Core.Expression.eval f σ (postWrap m h κ.K κ.V κ.u P Q) =
      some (Imperative.HasBool.ttVal f)) :
    ∃ mF f0 r : SortDenote f.model.tcInterp (κ.keySort f) → SortDenote f.model.tcInterp (κ.sort f),
      HeapSplit (heapOf f.model (κ.keySort f) (κ.sort f) (κ.key f) (κ.unalloc f) mv)
        (heapOf f.model (κ.keySort f) (κ.sort f) (κ.key f) (κ.unalloc f) mF)
        (heapOf f.model (κ.keySort f) (κ.sort f) (κ.key f) (κ.unalloc f) r) ∧
      HeapSplit (heapOf f.model (κ.keySort f) (κ.sort f) (κ.key f) (κ.unalloc f) mo)
        (heapOf f.model (κ.keySort f) (κ.sort f) (κ.key f) (κ.unalloc f) f0)
        (heapOf f.model (κ.keySort f) (κ.sort f) (κ.key f) (κ.unalloc f) r) ∧
      (∀ σ' : Core.CoreStore, σ' h = some (Core.keyMapVal f (κ.keySort f) (κ.sort f) mF) →
        σ' (Core.CoreIdent.mkOld h.name) = some (Core.keyMapVal f (κ.keySort f) (κ.sort f) f0) →
        (∀ y ty, (y, ty) ∈ Q.freeVars → y ≠ h → y ≠ Core.CoreIdent.mkOld h.name →
          σ' y = σ y) →
        Core.Expression.eval f σ' Q = some (Imperative.HasBool.ttVal f)) ∧
      ∃ p0 : SortDenote f.model.tcInterp (κ.keySort f) → SortDenote f.model.tcInterp (κ.sort f),
        heapOf f.model (κ.keySort f) (κ.sort f) (κ.key f) (κ.unalloc f) p0 =
          heapOf f.model (κ.keySort f) (κ.sort f) (κ.key f) (κ.unalloc f) f0 ∧
        ∀ σ' : Core.CoreStore, σ' h = some (Core.keyMapVal f (κ.keySort f) (κ.sort f) p0) →
          (∀ y ty, (y, ty) ∈ P.freeVars → y ≠ h → σ' y = σ y) →
          Core.Expression.eval f σ' P = some (Imperative.HasBool.ttVal f) := by
  letI := f.model.allInhabited
  have hτg : (heapTy κ.K κ.V).IsGround := Core.keyMapTy_isGround κ.keyGround κ.ground
  have hτv : ((heapTy κ.K κ.V).substTyVars f.tyVarVal).toMonoTy = heapTy κ.K κ.V :=
    hτg.substTyVars_eq _ refTyVarVal ▸ hτg
  have hannh : ValStore.ann (T := CoreLParams) σ h = some (heapTy κ.K κ.V) := by
    simp only [ValStore.ann, hh, Option.map_some]; exact congrArg some hτv
  have hanno' : ValStore.ann (T := CoreLParams) σ (Core.CoreIdent.mkOld h.name) =
      some (heapTy κ.K κ.V) := by
    simp only [ValStore.ann, ho, Option.map_some]; exact congrArg some hτv
  obtain ⟨hD, hT, hden⟩ := (LExpr.denoteEval_eq_ofBool_iff (T := CoreLParams)).mp hev
  obtain ⟨-, hTu, hdu⟩ :=
    (LExpr.denoteEval_eq_mk_iff (T := CoreLParams) κ.ground).mp (κ.eval_u f σ)
  have hlcu : (κ.u.annotateFvars (ValStore.ann (T := CoreLParams) σ)).lcAt 0 = true :=
    HasTypeA_nil_lcAt hTu
  have hcomm : (LExpr.varClose 1 (heapVarT (Core.CoreIdent.mkOld h.name) κ.K κ.V)
      (LExpr.varClose 0 (heapVarT h κ.K κ.V) Q)).annotateFvars (ValStore.ann (T := CoreLParams) σ) =
      LExpr.varClose 1 (Core.CoreIdent.mkOld h.name, some (heapTy κ.K κ.V))
        (LExpr.varClose 0 (h, some (heapTy κ.K κ.V))
          (Q.annotateFvars (ValStore.ann (T := CoreLParams) σ))) := by
    rw [heapVarT, heapVarT, LExpr.annotateFvars_varClose (fun ty hy => hanno ty
      ((LExpr.mem_freeVars_varClose (T := CoreLParams)).mp hy).1) hanno',
      LExpr.annotateFvars_varClose hann hannh]
  let n := postNames h κ.K κ.V κ.u P Q
  have hshape : (postWrap m h κ.K κ.V κ.u P Q).annotateFvars
      (ValStore.ann (T := CoreLParams) σ) =
      .quant m .exist n.f0 (some (heapTy κ.K κ.V)) (.bvar m 0) (boolAndE m
        (.quant m .exist n.p0 (some (heapTy κ.K κ.V)) (.bvar m 0)
          (boolAndE m ((LExpr.varClose 0 (heapVarT h κ.K κ.V) P).annotateFvars
              (ValStore.ann (T := CoreLParams) σ))
            (.quant m .all n.k (some κ.K) (.bvar m 0)
              (.eq m (selE m κ.K κ.V (.bvar m 1) (.bvar m 0))
                (selE m κ.K κ.V (.bvar m 2) (.bvar m 0))))))
        (sepConjE m κ.K κ.V (.read m h (some (heapTy κ.K κ.V)))
          (.abs m n.h' (some (heapTy κ.K κ.V)) (LExpr.varClose 1
            (Core.CoreIdent.mkOld h.name, some (heapTy κ.K κ.V)) (LExpr.varClose 0
              (h, some (heapTy κ.K κ.V)) (Q.annotateFvars (ValStore.ann (T := CoreLParams) σ)))))
          (.abs m n.r (some (heapTy κ.K κ.V))
            (sepConjE m κ.K κ.V (.read m (Core.CoreIdent.mkOld h.name) (some (heapTy κ.K κ.V)))
              (.abs m n.f (some (heapTy κ.K κ.V)) (.eq m (.bvar m 0) (.bvar m 2)))
              (.abs m n.r' (some (heapTy κ.K κ.V)) (.eq m (.bvar m 0) (.bvar m 1)))
              (κ.u.annotateFvars (ValStore.ann (T := CoreLParams) σ))))
          (κ.u.annotateFvars (ValStore.ann (T := CoreLParams) σ)))) := by
    rw [← hcomm]
    simp [n, postWrap, boolAndE, selE, sepConjE, hannh, hanno']
  have hT' := hshape ▸ hT
  -- The typing of the closed `Q`, read off that of the postcondition.
  obtain ⟨hC2⟩ : Nonempty ((LExpr.varClose 1 (Core.CoreIdent.mkOld h.name, some (heapTy κ.K κ.V))
      (LExpr.varClose 0 (h, some (heapTy κ.K κ.V))
        (Q.annotateFvars (ValStore.ann (T := CoreLParams) σ)))).HasTypeA
      [heapTy κ.K κ.V, heapTy κ.K κ.V] .bool) := by
    cases hT' with
    | quant _ hb => cases hb with
      | app _ hS => cases hS with
        | app hf _ => cases hf with
          | app hf _ => cases hf with
            | app hf ha => cases hf with
              | app hop _ =>
                cases hop
                cases ha with
                | abs hb => exact ⟨hb⟩
  -- The typing of the conjunct about `P`, read off that of the postcondition.
  obtain ⟨hA⟩ : Nonempty (LExpr.HasTypeA [heapTy κ.K κ.V]
      (.quant m .exist n.p0 (some (heapTy κ.K κ.V)) (.bvar m 0)
        (boolAndE m ((LExpr.varClose 0 (heapVarT h κ.K κ.V) P).annotateFvars
            (ValStore.ann (T := CoreLParams) σ))
          (.quant m .all n.k (some κ.K) (.bvar m 0)
            (.eq m (selE m κ.K κ.V (.bvar m 1) (.bvar m 0))
              (selE m κ.K κ.V (.bvar m 2) (.bvar m 0)))))) .bool) := by
    cases hT' with
    | quant _ hb => cases hb with
      | app hf _ => cases hf with
        | app hop ha => cases hop; exact ⟨ha⟩
  have hlcQ : (Q.annotateFvars (ValStore.ann (T := CoreLParams) σ)).lcAt 0 = true :=
    LExpr.lcAt_annotateFvars.trans hlc
  have hC1 : (LExpr.varClose 0 (h, some (heapTy κ.K κ.V))
      (Q.annotateFvars (ValStore.ann (T := CoreLParams) σ))).HasTypeA [heapTy κ.K κ.V] .bool := by
    apply LExpr.typeCheck_to_HasTypeA
    have := typeCheck_varClose (Δ₁ := [heapTy κ.K κ.V]) (x := Core.CoreIdent.mkOld h.name)
      (τx := heapTy κ.K κ.V) (LExpr.lcAt_varClose (k := 0) (x := h) (τ := heapTy κ.K κ.V) hlcQ)
    simp only [List.length_cons, List.length_nil, Nat.zero_add, List.cons_append,
      List.nil_append] at this
    rw [← this]; exact LExpr.HasTypeA_to_typeCheck hC2
  have hTQ : (Q.annotateFvars (ValStore.ann (T := CoreLParams) σ)).HasTypeA [] .bool := by
    apply LExpr.typeCheck_to_HasTypeA
    have := typeCheck_varClose (Δ₁ := []) (x := h) (τx := heapTy κ.K κ.V) hlcQ
    simp only [List.nil_append, List.length_nil] at this
    rw [← this]; exact LExpr.HasTypeA_to_typeCheck hC1
  have hu1 := HasTypeA_weaken (Δ := [heapTy κ.K κ.V]) hTu hlcu
  have hu2 := HasTypeA_weaken (Δ := [heapTy κ.K κ.V, heapTy κ.K κ.V]) hTu hlcu
  have hInner : LExpr.HasTypeA [heapTy κ.K κ.V, heapTy κ.K κ.V]
      (sepConjE m κ.K κ.V (.read m (Core.CoreIdent.mkOld h.name) (some (heapTy κ.K κ.V)))
        (.abs m n.f (some (heapTy κ.K κ.V)) (.eq m (.bvar m 0) (.bvar m 2)))
        (.abs m n.r' (some (heapTy κ.K κ.V)) (.eq m (.bvar m 0) (.bvar m 1)))
        (κ.u.annotateFvars (ValStore.ann (T := CoreLParams) σ))) .bool :=
    sepConjE_hasTypeA (.read (fun c hc => by simp at hc)) (.abs (.eq (.bvar rfl) (.bvar rfl)))
      (.abs (.eq (.bvar rfl) (.bvar rfl))) hu2
  have hBody : LExpr.HasTypeA [heapTy κ.K κ.V]
      (sepConjE m κ.K κ.V (.read m h (some (heapTy κ.K κ.V)))
          (.abs m n.h' (some (heapTy κ.K κ.V)) (LExpr.varClose 1
            (Core.CoreIdent.mkOld h.name, some (heapTy κ.K κ.V)) (LExpr.varClose 0
              (h, some (heapTy κ.K κ.V)) (Q.annotateFvars (ValStore.ann (T := CoreLParams) σ)))))
          (.abs m n.r (some (heapTy κ.K κ.V))
            (sepConjE m κ.K κ.V (.read m (Core.CoreIdent.mkOld h.name) (some (heapTy κ.K κ.V)))
              (.abs m n.f (some (heapTy κ.K κ.V)) (.eq m (.bvar m 0) (.bvar m 2)))
              (.abs m n.r' (some (heapTy κ.K κ.V)) (.eq m (.bvar m 0) (.bvar m 1)))
              (κ.u.annotateFvars (ValStore.ann (T := CoreLParams) σ))))
          (κ.u.annotateFvars (ValStore.ann (T := CoreLParams) σ))) .bool :=
    sepConjE_hasTypeA (.read (fun c hc => by simp at hc)) (.abs hC2) (.abs hInner) hu1
  have hden' := (denote_congr_expr _ _ _ _ hshape hT hT').symm.trans hden
  rw [denote_eq_of_Denotes (Denotes.exist_denote (boolAndE_hasTypeA (m := m) hA hBody)) rfl]
    at hden'
  obtain ⟨f0, hb⟩ := @of_decide_eq_true _ (Classical.propDecidable _) hden'
  rw [denote_boolAndE hand hA hBody] at hb
  obtain ⟨hbP, hb⟩ := (Bool.and_eq_true _ _).mp hb
  -- The restated precondition: a map `p0` with the cells of `f0` satisfies `P`.
  have hPre : ∃ p0 : SortDenote f.model.tcInterp (κ.keySort f) →
        SortDenote f.model.tcInterp (κ.sort f),
      heapOf f.model (κ.keySort f) (κ.sort f) (κ.key f) (κ.unalloc f) p0 =
        heapOf f.model (κ.keySort f) (κ.sort f) (κ.key f) (κ.unalloc f) f0 ∧
      ∀ σ' : Core.CoreStore, σ' h = some (Core.keyMapVal f (κ.keySort f) (κ.sort f) p0) →
        (∀ y ty, (y, ty) ∈ P.freeVars → y ≠ h → σ' y = σ y) →
        Core.Expression.eval f σ' P = some (Imperative.HasBool.ttVal f) := by
    obtain ⟨hPC2⟩ : Nonempty (((LExpr.varClose 0 (heapVarT h κ.K κ.V) P).annotateFvars
        (ValStore.ann (T := CoreLParams) σ)).HasTypeA [heapTy κ.K κ.V, heapTy κ.K κ.V] .bool) := by
      cases hA with
      | quant _ hb' => cases hb' with
        | app hf _ => cases hf with
          | app hop ha => cases hop; exact ⟨ha⟩
    have hEq : LExpr.HasTypeA [κ.K, heapTy κ.K κ.V, heapTy κ.K κ.V]
        (.eq m (selE m κ.K κ.V (.bvar m 1) (.bvar m 0)) (selE m κ.K κ.V (.bvar m 2) (.bvar m 0)) :
          Core.Expression.Expr) .bool :=
      .eq (selE_hasTypeA (.bvar rfl) (.bvar rfl)) (selE_hasTypeA (.bvar rfl) (.bvar rfl))
    have hAll : LExpr.HasTypeA [heapTy κ.K κ.V, heapTy κ.K κ.V]
        (.quant m .all n.k (some κ.K) (.bvar m 0)
          (.eq m (selE m κ.K κ.V (.bvar m 1) (.bvar m 0))
            (selE m κ.K κ.V (.bvar m 2) (.bvar m 0))) :
          Core.Expression.Expr) .bool := .quant (τ_tr := κ.K) (.bvar rfl) hEq
    rw [denote_eq_of_Denotes (Denotes.exist_denote (boolAndE_hasTypeA (m := m) hPC2 hAll)) rfl]
      at hbP
    obtain ⟨p0, hp0⟩ := @of_decide_eq_true _ (Classical.propDecidable _) hbP
    rw [denote_boolAndE hand hPC2 hAll] at hp0
    obtain ⟨hp0P, hp0c⟩ := (Bool.and_eq_true _ _).mp hp0
    rw [denote_eq_of_Denotes (Denotes.all_denote hEq) rfl] at hp0c
    have hsel := @of_decide_eq_true _ (Classical.propDecidable _) hp0c
    refine ⟨p0, funext fun a => ?_, fun σ' hσ'h hagree => ?_⟩
    · have hk := denote_eq_true_implies_eq _ (selE_hasTypeA (.bvar rfl) (.bvar rfl))
        (selE_hasTypeA (.bvar rfl) (.bvar rfl)) hEq (hsel (κ.key f a))
      rw [denote_selE (.bvar rfl) (.bvar rfl), denote_selE (.bvar rfl) (.bvar rfl)] at hk
      simp only [denote_bvar] at hk
      unfold heapOf
      exact congrArg _ hk
    · have hlcC : ((LExpr.varClose 0 (heapVarT h κ.K κ.V) P).annotateFvars
          (ValStore.ann (T := CoreLParams) σ)).lcAt 1 = true :=
        LExpr.lcAt_annotateFvars.trans (LExpr.lcAt_varClose (k := 0) hlcP)
      have hPC1 : ((LExpr.varClose 0 (heapVarT h κ.K κ.V) P).annotateFvars
          (ValStore.ann (T := CoreLParams) σ)).HasTypeA [heapTy κ.K κ.V] .bool := by
        apply LExpr.typeCheck_to_HasTypeA
        rw [← typeCheck_of_lcAt_aux (Δ := [heapTy κ.K κ.V, heapTy κ.K κ.V]) hlcC
          (fun i hi => by obtain rfl : i = 0 := (by omega); rfl)]
        exact LExpr.HasTypeA_to_typeCheck hPC2
      have hdefP : ValStore.Defines (T := CoreLParams) σ f.model.tcInterp
          (LExpr.varClose 0 (h, some (heapTy κ.K κ.V)) P) := fun y hy => by
        rw [getVars_eq_freeVars_idents] at hy
        obtain ⟨⟨y', ty⟩, hmem, rfl⟩ := List.mem_map.mp hy
        refine hD y' (LExpr.mem_getVars_of_mem_freeVars (ty := ty) ?_)
        simp [postWrap, boolAndE, sepConjE, heapVarT, hmem]
      have hd : LExpr.denote f.model.tcInterp f.model.opInterp
          (ValStore.fvarVal (T := CoreLParams) f.model.tcInterp σ) f.tyVarVal (.cons p0 .nil) _
          .bool hPC1 = Bool.true :=
        (denote_suffix_irrel _ _ _ _ (Δ₁ := [heapTy κ.K κ.V]) (Δ₂ := [heapTy κ.K κ.V])
          (Δ₂' := []) hlcC hPC2 hPC1 (.cons p0 .nil) (.cons f0 .nil) .nil).symm.trans hp0P
      exact (eval_eq_of_varClose (mv := p0) hτg hlcP hannP hannh hσ'h hagree hdefP hPC1).trans
        (congrArg (fun b => some (SemValue.ofBool f.model.tcInterp b)) hd)
  have hfh : ValStore.fvarVal (T := CoreLParams) f.model.tcInterp σ h
      ((heapTy κ.K κ.V).substTyVars f.tyVarVal) = mv := ValStore.fvarVal_of_eq hh
  have hfo : ValStore.fvarVal (T := CoreLParams) f.model.tcInterp σ
      (Core.CoreIdent.mkOld h.name) ((heapTy κ.K κ.V).substTyVars f.tyVarVal) = mo :=
    ValStore.fvarVal_of_eq ho
  have hdu1 := (denote_irrel_of_lcAt _ _ _ _ hlcu hu1 hTu (.cons f0 .nil) .nil).trans hdu
  rw [denote_sepConjE (.read (fun c hc => by simp at hc)) (.abs hC2) (.abs hInner) hu1 _, denote_abs _ hC2,
    denote_abs _ hInner, denote_fvar, hdu1, hfh] at hb
  obtain ⟨mF, r, hs, hP1, hP2⟩ :=
    (mapSepConj_opInterp f.model hsep hsplit hand (κ.keySort f) (κ.sort f) (κ.key f)
      (κ.key_surj f) _ _ _ _).mp hb
  have hdu2 := (denote_irrel_of_lcAt _ _ _ _ hlcu hu2 hTu (.cons r (.cons f0 .nil))
    .nil).trans hdu
  have hP2' : LExpr.denote _ _ _ _ _ _ _ hInner = Bool.true := hP2
  rw [denote_sepConjE (.read (fun c hc => by simp at hc)) (.abs (.eq (.bvar rfl) (.bvar rfl)))
    (.abs (.eq (.bvar rfl) (.bvar rfl))) hu2 _, denote_abs _ (.eq (.bvar rfl) (.bvar rfl)),
    denote_abs _ (.eq (.bvar rfl) (.bvar rfl)), denote_fvar, hdu2, hfo] at hP2'
  obtain ⟨g1, g2, hs₀, hq1, hq2⟩ :=
    (mapSepConj_opInterp f.model hsep hsplit hand (κ.keySort f) (κ.sort f) (κ.key f)
      (κ.key_surj f) _ _ _ _).mp hP2'
  have hg1 : g1 = f0 := by
    have h' := denote_eq_true_implies_eq (ty' := heapTy κ.K κ.V) _ (.bvar rfl) (.bvar rfl) _ hq1
    simp only [denote_bvar] at h'
    exact h'
  have hg2 : g2 = r := by
    have h' := denote_eq_true_implies_eq (ty' := heapTy κ.K κ.V) _ (.bvar rfl) (.bvar rfl) _ hq2
    simp only [denote_bvar] at h'
    exact h'
  subst hg1 hg2
  refine ⟨mF, g1, g2, hs, hs₀, fun σ' hσ'h hσ'o hagree => ?_, hPre⟩
  have hQa : Q.annotateFvars (ValStore.ann (T := CoreLParams) σ') =
      Q.annotateFvars (ValStore.ann (T := CoreLParams) σ) := by
    refine LExpr.annotateFvars_congr Q fun y ty hy => ?_
    by_cases hyh : y = h
    · subst hyh; rw [hannh]; simp only [ValStore.ann, hσ'h, Option.map_some]
      exact congrArg some hτv
    · by_cases hyo : y = Core.CoreIdent.mkOld h.name
      · subst hyo; rw [hanno']; simp only [ValStore.ann, hσ'o, Option.map_some]
        exact congrArg some hτv
      · simp [ValStore.ann, hagree y ty hy hyh hyo]
  have hdefQ : ValStore.Defines (T := CoreLParams) σ' f.model.tcInterp Q := by
    intro y hy
    rw [getVars_eq_freeVars_idents] at hy
    obtain ⟨⟨y', ty⟩, hmem, rfl⟩ := List.mem_map.mp hy
    by_cases hyh : y' = h
    · subst hyh; exact ⟨_, hσ'h, rfl⟩
    by_cases hyo : y' = Core.CoreIdent.mkOld h.name
    · subst hyo; exact ⟨_, hσ'o, rfl⟩
    rw [hagree _ _ hmem hyh hyo]
    have hc : (y', ty) ∈ (LExpr.varClose 1 (Core.CoreIdent.mkOld h.name, some (heapTy κ.K κ.V))
        (LExpr.varClose 0 (h, some (heapTy κ.K κ.V)) Q)).freeVars :=
      (LExpr.mem_freeVars_varClose (T := CoreLParams)).mpr
        ⟨(LExpr.mem_freeVars_varClose (T := CoreLParams)).mpr ⟨hmem, fun h' => hyh h'.1⟩,
          fun h' => hyo h'.1⟩
    refine hD y' (LExpr.mem_getVars_of_mem_freeVars (ty := ty) ?_)
    simp [postWrap, boolAndE, sepConjE, heapVarT, hc]
  show LExpr.denoteEval f σ' Q = _
  refine (LExpr.denoteEval_eq_ofBool_iff (T := CoreLParams)).mpr
    ⟨hdefQ, hQa ▸ hTQ, ?_⟩
  rw [denote_congr_expr _ _ _ _ hQa (hQa ▸ hTQ) hTQ]
  have e1 := denote_varClose_of_agree f.model.tcInterp f.model.opInterp
    (ValStore.fvarVal (T := CoreLParams) f.model.tcInterp σ') f.tyVarVal (τx := heapTy κ.K κ.V)
    (val := mF) .nil hTQ hC1 (ValStore.fvarVal_of_eq hσ'h) (fun _ _ _ _ => rfl)
  have e2 := denote_varClose_of_agree f.model.tcInterp f.model.opInterp
    (ValStore.fvarVal (T := CoreLParams) f.model.tcInterp σ) f.tyVarVal
    (fvarVal' := ValStore.fvarVal (T := CoreLParams) f.model.tcInterp σ')
    (τx := heapTy κ.K κ.V) (Δ₁ := [heapTy κ.K κ.V]) (val := g1) (.cons mF .nil) hC1 hC2
    (ValStore.fvarVal_of_eq hσ'o) (fun y ty hmem hne' => by
      obtain ⟨hyQ, hnh⟩ := (LExpr.mem_freeVars_varClose (T := CoreLParams)).mp hmem
      obtain ⟨⟨ty', hy'⟩, hann2⟩ := LExpr.mem_freeVars_annotateFvars hyQ
      by_cases hyh : y = h
      · subst hyh; exact absurd ⟨rfl, hann2 _ hannh⟩ hnh
      · by_cases hyo : y = Core.CoreIdent.mkOld h.name
        · subst hyo; exact absurd ⟨rfl, Option.some.inj (hann2 _ hanno')⟩ hne'
        · simp [ValStore.fvarVal, hagree y ty' hy' hyh hyo])
  exact e1.trans (e2.trans hP1)

end Core.SeparationSpec

namespace Core.Logic.Separation

open Core Imperative Lambda Core.SeparationSpec
open Strata.Logic.Separation (HeapSplit star lift)

/-- **A total fragment contract is a partial one**: a body meeting its fragment contract under
    total correctness (`Procedure.contractSepTripleTotal`) meets it under partial correctness
    (`Procedure.contractSepTriple`). -/
theorem Procedure.contractSepTriple_of_contractSepTripleTotal {p : Core.Program}
    {params : InitEnvWFParams} {κ : HeapKind} {h : Expression.Ident} {procName : String}
    {frag : Procedure → Procedure.Spec}
    (hT : Procedure.contractSepTripleTotal p params κ h procName frag) :
    Procedure.contractSepTriple p params κ h procName frag := by
  obtain ⟨proc₀, hfind, hinsts⟩ := hT
  refine ⟨proc₀, hfind, fun tys proc hinst => ?_⟩
  obtain ⟨hchecks, hbody⟩ := hinsts tys proc hinst
  refine ⟨hchecks, ?_⟩
  cases hb : proc.body with
  | structured bss _ =>
    rw [hb] at hbody
    exact fun H₀ => SeparationTotal.Triple.to_partial _ (hbody H₀)
  | cfg _ _ => rw [hb] at hbody; exact hbody.elim
  | abstract => trivial

/-- What `Procedure.contractTripleTotal_of_contractSepTripleTotal` asks of the clauses `P` and
    `Q` of a separation specification about the heap `h` of the kind `κ`: `P` is locally
    closed and does not read `old h`, and every occurrence of `h` in `P` and `Q`, and of `old h`
    in `Q`, is annotated with the type of the maps of `κ`. -/
structure SeparationClausesWF (κ : HeapKind) (h : Expression.Ident)
    (P Q : Expression.Expr) : Prop where
  /-- `P` has no loose bound variable. -/
  preLc : P.lcAt 0 = Bool.true
  /-- `P` reads `h` at the type of the maps of `κ`. -/
  preHeap : P.freeVars.all (fun p => p.1 != h || p.2 == some (heapTy κ.K κ.V)) = Bool.true
  /-- `P` does not read `old h`. -/
  preNoOld : P.freeVars.all (fun p => p.1 != CoreIdent.mkOld h.name) = Bool.true
  /-- `Q` reads `h` at the type of the maps of `κ`. -/
  postHeap : Q.freeVars.all (fun p => p.1 != h || p.2 == some (heapTy κ.K κ.V)) = Bool.true
  /-- `Q` reads `old h` at the type of the maps of `κ`. -/
  postOld : Q.freeVars.all
    (fun p => p.1 != CoreIdent.mkOld h.name || p.2 == some (heapTy κ.K κ.V)) = Bool.true

/-- What `Procedure.contractTripleTotal_of_contractSepTripleTotal` asks of an instance `proc` of
    a procedure specified with `spec separation(h)`, `h` holding heaps of the kind `κ`, whose
    postcondition reads the requires clauses with the inout parameters `olds` at their `old`
    values (`Core.SeparationSpec.readAtEntry`). -/
structure SeparationHeaderWF (κ : HeapKind) (h : Expression.Ident)
    (olds : List (Expression.Ident × LMonoTy)) (proc : Procedure) : Prop where
  /-- `h` is an input of the type of the maps of `κ`. -/
  input : (h, heapTy κ.K κ.V) ∈ proc.header.inputs.toList
  /-- `h` is an inout parameter. -/
  inout : h ∈ ListMap.keys proc.header.getInoutParams
  /-- Every input `h` has the type of the maps of `κ`. -/
  inputTy : ∀ ty, (h, ty) ∈ proc.header.inputs.toList → ty = heapTy κ.K κ.V
  /-- Every output `h` has the type of the maps of `κ`. -/
  outputTy : ∀ ty, (h, ty) ∈ proc.header.outputs.toList → ty = heapTy κ.K κ.V
  /-- No parameter is the `old` name of an input or in-out parameter. -/
  oldFresh : proc.header.oldNamesFresh
  /-- A structured body does not modify `old h`. -/
  keepsOld : ∀ bss b, proc.body = .structured bss b →
    CoreIdent.mkOld h.name ∉ Imperative.Block.modifiedVars bss
  /-- A body given as a control-flow graph does not modify `old h`. -/
  keepsOldCFG : ∀ cfg b, proc.body = .cfg cfg b →
    CoreIdent.mkOld h.name ∉ HasVarsImp.modifiedVars (P := Expression) cfg
  /-- Each of `olds` is an inout parameter other than `h`. -/
  oldsInout : ∀ p ∈ olds, p.1 ∈ ListMap.keys proc.header.getInoutParams ∧ p.1 ≠ h
  /-- A structured body does not modify a variable, other than `h` and `olds`, that a
      precondition reads: the postcondition reads the precondition again at the exit. -/
  keepsPre : ∀ bss b, proc.body = .structured bss b →
    ∀ c ∈ proc.spec.preconditions.toList, ∀ y ∈ c.2.expr.freeVars, y.1 ≠ h →
      y.1 ∉ olds.map Prod.fst → y.1 ∉ Imperative.Block.modifiedVars bss
  /-- A body given as a control-flow graph does not modify a variable, other than `h` and
      `olds`, that a precondition reads. -/
  keepsPreCFG : ∀ cfg b, proc.body = .cfg cfg b →
    ∀ c ∈ proc.spec.preconditions.toList, ∀ y ∈ c.2.expr.freeVars, y.1 ≠ h →
      y.1 ∉ olds.map Prod.fst → y.1 ∉ HasVarsImp.modifiedVars (P := Expression) cfg
  /-- A structured body does not modify the `old` snapshot of any of `olds`, which the
      postcondition reads in their place. -/
  keepsOlds : ∀ bss b, proc.body = .structured bss b →
    ∀ p ∈ olds, CoreIdent.mkOld p.1.name ∉ Imperative.Block.modifiedVars bss
  /-- A body given as a control-flow graph does not modify the `old` snapshot of any of
      `olds`. -/
  keepsOldsCFG : ∀ cfg b, proc.body = .cfg cfg b →
    ∀ p ∈ olds, CoreIdent.mkOld p.1.name ∉ HasVarsImp.modifiedVars (P := Expression) cfg

/-- The ghost values of the entry of a procedure specified with `spec separation(h)`: the
    runtime factory, the maps holding the whole heap, the fragment the procedure owns, and
    the rest of the heap, and the entry store with `h` holding the fragment. -/
private structure SepEntry (κ : HeapKind) : Type 1 where
  /-- The runtime factory. -/
  fz : Expression.Factory
  /-- The whole entry heap. -/
  mvE : SortDenote fz.model.tcInterp (κ.keySort fz) → SortDenote fz.model.tcInterp (κ.sort fz)
  /-- The entry fragment. -/
  m₁ : SortDenote fz.model.tcInterp (κ.keySort fz) → SortDenote fz.model.tcInterp (κ.sort fz)
  /-- The rest of the entry heap. -/
  m₂ : SortDenote fz.model.tcInterp (κ.keySort fz) → SortDenote fz.model.tcInterp (κ.sort fz)
  /-- The entry store, with `h` and `old h` holding the entry fragment. -/
  σP : CoreStore

/-- The variables other than `h` that the expression `P` reads. -/
private def readsBesides (h : Expression.Ident) (P : Expression.Expr) : List Expression.Ident :=
  (P.freeVars.map Prod.fst).filter (· != h)

/-- A variable other than `h` that `P` reads is in `readsBesides h P`. -/
private theorem mem_readsBesides {h y : Expression.Ident} {P : Expression.Expr}
    {ty : Option LMonoTy} (hy : (y, ty) ∈ P.freeVars) (hyh : y ≠ h) : y ∈ readsBesides h P :=
  List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_, hy, rfl⟩, by simpa using hyh⟩

/-- A variable in `readsBesides h P` is not `h`, and `P` reads it. -/
private theorem of_mem_readsBesides {h y : Expression.Ident} {P : Expression.Expr}
    (hy : y ∈ readsBesides h P) : y ≠ h ∧ ∃ ty, (y, ty) ∈ P.freeVars := by
  obtain ⟨hm, hne⟩ := List.mem_filter.mp hy
  obtain ⟨⟨y', ty⟩, hmem, rfl⟩ := List.mem_map.mp hm
  exact ⟨by simpa using hne, ty, hmem⟩

/-- A variable that `l` does not look up is not a key of `l`. -/
private theorem not_mem_map_fst_of_lookup_eq_none :
    ∀ {l : List (Expression.Ident × LMonoTy)} {y : Expression.Ident}, l.lookup y = none →
      y ∉ l.map Prod.fst
  | [], _, _ => by simp
  | (a, b) :: l, y, h => by
    by_cases hya : y = a
    · subst hya
      simp only [List.lookup, beq_self_eq_true] at h
      exact absurd h (by simp)
    · have h' : l.lookup y = none := by
        simpa only [List.lookup, beq_false_of_ne hya] using h
      simpa [hya] using not_mem_map_fst_of_lookup_eq_none h'

/-- A variable that `readAtEntry m olds P` reads is one that `P` reads and that is not one of
    `olds`, or the `old` snapshot of one of `olds`. -/
private theorem mem_freeVars_readAtEntry {m : ExpressionMetadata}
    {olds : List (Expression.Ident × LMonoTy)} {P : Expression.Expr} {y : Expression.Ident}
    {ty : Option LMonoTy} (hy : (y, ty) ∈ (readAtEntry m olds P).freeVars) :
    ((y, ty) ∈ P.freeVars ∧ y ∉ olds.map Prod.fst) ∨
      ∃ p ∈ olds, y = CoreIdent.mkOld p.1.name := by
  rcases LExpr.mem_freeVars_substFvarsBy hy with ⟨hP, hl⟩ | ⟨x, tx, r, -, hl, hr⟩
  · exact .inl ⟨hP, not_mem_map_fst_of_lookup_eq_none (by simpa [oldLook] using hl)⟩
  · obtain ⟨t, hlt, rfl⟩ := Option.map_eq_some_iff.mp (show (olds.lookup x).map _ = _ from hl)
    simp only [LExpr.freeVars_read_identifier, List.mem_singleton, Prod.mk.injEq] at hr
    exact .inr ⟨(x, t), List.mem_of_lookup_eq_some hlt, hr.1⟩

/-- A joined clause is not `free`. -/
private theorem joinClauses_attr (label : CoreLabel) (m : ExpressionMetadata)
    (cs : ListMap CoreLabel Procedure.Check) :
    (joinClauses label m cs).2.attr = Procedure.CheckAttr.Default := by
  cases cs with
  | nil => rfl
  | cons c cs => rfl

/-- **The entry of a separation specification.**  At an entry that satisfies the whole-heap
    precondition of an instance `proc` of a procedure specified with `spec separation(h)`, over
    a well-formed store, `h` holds a map whose heap splits into a fragment `m₁` and a rest `m₂`,
    and the fragment precondition holds with `h` and `old h` both holding `m₁`. -/
private theorem fragEntry_of_contractPre {F : Lambda.Factory CoreLParams} {κ : HeapKind}
    {h : Expression.Ident} {procName : String} {m : ExpressionMetadata}
    {reqs ens : ListMap CoreLabel Procedure.Check} {olds : List (Expression.Ident × LMonoTy)}
    {proc : Procedure}
    (hsep : F["Map.sepConj"]? = some mapSepConjFunc.func)
    (hsplit : F["Map.split"]? = some mapSplitFunc.func)
    (hand : F["Bool.And"]? = some (Lambda.boolAndFunc (T := CoreLParams)).func)
    (hcl : SeparationClausesWF κ h (joinClauses s!"{procName}_requires_0" m reqs).2.expr
      (joinClauses s!"{procName}_ensures_0" m ens).2.expr)
    (hspec : proc.spec = separationSpec m procName h κ.K κ.V κ.u reqs ens olds)
    (hwf : SeparationHeaderWF κ h olds proc) {ρ : Imperative.Env Expression}
    (hpre : Hoare.Procedure.contractPre F proc ρ)
    (hwfs : Imperative.WellFormedStore ρ.store ρ.factory) :
    ∃ mvE m₁ m₂, ρ.store h = some (keyMapVal ρ.factory (κ.keySort ρ.factory) (κ.sort ρ.factory)
        mvE) ∧
      HeapSplit (heapOf ρ.factory.model (κ.keySort ρ.factory) (κ.sort ρ.factory)
          (κ.key ρ.factory) (κ.unalloc ρ.factory) mvE)
        (heapOf ρ.factory.model (κ.keySort ρ.factory) (κ.sort ρ.factory) (κ.key ρ.factory)
          (κ.unalloc ρ.factory) m₁)
        (heapOf ρ.factory.model (κ.keySort ρ.factory) (κ.sort ρ.factory) (κ.key ρ.factory)
          (κ.unalloc ρ.factory) m₂) ∧
      Hoare.Procedure.contractPre F { proc with spec := fragmentSpec m procName reqs ens }
        (withHeapMaps κ h ρ m₁ m₁) ∧
      Expression.eval ρ.factory (withHeapMaps κ h ρ m₁ m₁).store
        (readAtEntry m olds (joinClauses s!"{procName}_requires_0" m reqs).2.expr) =
          some (HasBool.ttVal ρ.factory) := by
  obtain ⟨hpre, hfac, hold, hin, hout, hscope⟩ := hpre
  have hne : CoreIdent.mkOld h.name ≠ h := (CoreIdent.ne_mkOld h).symm
  have hτg : (heapTy κ.K κ.V).IsGround := Core.keyMapTy_isGround κ.keyGround κ.ground
  have hτv : ∀ f : Expression.Factory,
      ((heapTy κ.K κ.V).substTyVars f.tyVarVal).toMonoTy = heapTy κ.K κ.V :=
    fun _ => hτg.substTyVars_eq _ refTyVarVal ▸ hτg
  -- The requires clause reads `h` as the heap map, and not `old h`.
  have hPh : ∀ ty, (h, ty) ∈ (joinClauses s!"{procName}_requires_0" m reqs).2.expr.freeVars →
      ty = some (heapTy κ.K κ.V) := fun ty hy => by
    simpa using List.all_eq_true.mp hcl.preHeap _ hy
  have hPo : ∀ ty, (CoreIdent.mkOld h.name, ty) ∉
      (joinClauses s!"{procName}_requires_0" m reqs).2.expr.freeVars := fun ty hy => by
    simpa using List.all_eq_true.mp hcl.preNoOld _ hy
  -- The parameters other than `h` are not `old h`, nor read off it.
  have hoFresh := hwf.oldFresh.inout h hwf.inout
  have hinKey : ∀ {id ty}, (id, ty) ∈ proc.header.inputs.toList →
      id ∈ ListMap.keys proc.header.inputs := ListMap.mem_keys_of_mem_toList
  have houtKey : ∀ {id ty}, (id, ty) ∈ proc.header.outputs.toList →
      id ∈ ListMap.keys proc.header.outputs := ListMap.mem_keys_of_mem_toList
  have hinoutKey : ∀ id ∈ ListMap.keys proc.header.getInoutParams,
      id ∈ ListMap.keys proc.header.inputs := fun id hid =>
    ((proc.header.mem_keys_getInoutParams id).1 hid).1
  have hhKey : h ∈ ListMap.keys proc.header.inputs := hinoutKey h hwf.inout
  obtain ⟨⟨tcw, sw, mvE⟩, hw, hty⟩ := hin h _ hwf.input
  have htc : tcw = ρ.factory.model.tcInterp := hwfs h _ hw
  subst htc
  obtain rfl : sw = (heapTy κ.K κ.V).substTyVars ρ.factory.tyVarVal :=
    LSort.toMonoTy_injective (hty.trans (hτv _).symm)
  have hmemP : wrapClause (preWrap m h κ.K κ.V κ.u)
      (joinClauses s!"{procName}_requires_0" m reqs) ∈ proc.spec.preconditions.toList := by
    rw [hspec]; simp [separationSpec, wrapSpec, fragmentSpec, ListMap.toList]
  have hev : Expression.eval ρ.factory ρ.store (preWrap m h κ.K κ.V κ.u
      (joinClauses s!"{procName}_requires_0" m reqs).2.expr) =
      some (HasBool.ttVal ρ.factory) := by
    rcases hpre _ _ hmemP ⟨fun _ => False⟩ with ⟨_, hex⟩ | ⟨hne', _⟩
    · exact hex
    · exact absurd hfac hne'
  obtain ⟨m₁, m₂, hs, hP⟩ := frag_of_eval_preWrap (hfac ▸ hsep) (hfac ▸ hsplit)
    (hfac ▸ hand) hcl.preLc hPh (mv := mvE) hw hev
  have hPe : Expression.eval ρ.factory (withHeapMaps κ h ρ m₁ m₁).store
      (joinClauses s!"{procName}_requires_0" m reqs).2.expr = some (HasBool.ttVal ρ.factory) :=
    hP _ withHeapMaps_store_self fun y ty hy hyh =>
      withHeapMaps_store_of_ne hyh fun hyo => hPo ty (hyo ▸ hy)
  -- The precondition read at the entry values of `olds` holds there too: at the entry, `old x`
  -- and `x` hold the same value.
  have hPe' : Expression.eval ρ.factory (withHeapMaps κ h ρ m₁ m₁).store
      (readAtEntry m olds (joinClauses s!"{procName}_requires_0" m reqs).2.expr) =
        some (HasBool.ttVal ρ.factory) := by
    obtain ⟨hD, -, -⟩ := (LExpr.denoteEval_eq_ofBool_iff (T := CoreLParams)).mp hPe
    show LExpr.denoteEval (T := CoreLParams) _ _ (LExpr.substFvarsBy _ (oldLook m olds)) = _
    rw [LExpr.denoteEval_substFvarsBy_of_denoteEval (T := CoreLParams) (oldLook m olds) _ ?_
      (fun _ _ _ _ => rfl)]
    · exact hPe
    intro x ty r hx hl
    obtain ⟨t, hlt, rfl⟩ := Option.map_eq_some_iff.mp (show (olds.lookup x).map _ = _ from hl)
    obtain ⟨hxin, hxh⟩ := hwf.oldsInout _ (List.mem_of_lookup_eq_some hlt)
    have hxo : x ≠ CoreIdent.mkOld h.name := fun he =>
      hoFresh (by rw [← he]; exact List.mem_append_left _ (hinoutKey x hxin))
    have hox : CoreIdent.mkOld x.name ≠ h := fun he =>
      hwf.oldFresh.inout x hxin (by rw [he]; exact List.mem_append_left _ hhKey)
    have hoxo : CoreIdent.mkOld x.name ≠ CoreIdent.mkOld h.name := fun he => hxh (by
      have := CoreIdent.mkOld_injective he
      cases x; cases h; simp_all)
    obtain ⟨v, hv, -⟩ := hD x (LExpr.mem_getVars_of_mem_freeVars hx)
    have hρx : ρ.store x = some v := (withHeapMaps_store_of_ne hxh hxo).symm.trans hv
    have hρo : ρ.store (CoreIdent.mkOld x.name) = some v := (hold x hxin).trans hρx
    refine ⟨by simp [hv], ?_⟩
    rw [hv]
    exact Core.eval_fvar ρ.factory ((withHeapMaps_store_of_ne hox hoxo).trans hρo)
      (hwfs _ _ hρo)
  refine ⟨mvE, m₁, m₂, hw, hs, ⟨?_, hfac, ?_, ?_, ?_, ?_⟩, hPe'⟩
  · intro l c hmem _
    simp only [fragmentSpec, ListMap.toList, List.mem_singleton] at hmem
    refine .inl ⟨hfac, ?_⟩
    show Expression.eval ρ.factory (withHeapMaps κ h ρ m₁ m₁).store c.expr = _
    rw [show c = _ from (Prod.mk.inj hmem).2]
    exact hPe
  · intro id hid
    by_cases hidh : id = h
    · subst hidh; rw [withHeapMaps_store_old hne, withHeapMaps_store_self]
    · have hidIn := hinoutKey id hid
      have hoid := hwf.oldFresh.inout id hid
      rw [withHeapMaps_store_of_ne
          (fun he => hoid (by rw [he]; exact List.mem_append_left _ hhKey))
          (fun he => hidh (by
            have := CoreIdent.mkOld_injective he
            cases id; cases h; simp_all)),
        withHeapMaps_store_of_ne hidh
          (fun he => hoFresh (by rw [← he]; exact List.mem_append_left _ hidIn))]
      exact hold id hid
  · intro id ty hmem
    by_cases hidh : id = h
    · subst hidh
      obtain rfl := hwf.inputTy ty hmem
      exact ⟨_, withHeapMaps_store_self, hτv _⟩
    · rw [withHeapMaps_store_of_ne hidh
        (fun he => hoFresh (by rw [← he]; exact List.mem_append_left _ (hinKey hmem)))]
      exact hin id ty hmem
  · intro id ty hmem
    by_cases hidh : id = h
    · subst hidh
      obtain rfl := hwf.outputTy ty hmem
      exact ⟨_, withHeapMaps_store_self, hτv _⟩
    · rw [withHeapMaps_store_of_ne hidh
        (fun he => hoFresh (by rw [← he]; exact List.mem_append_right _ (houtKey hmem)))]
      exact hout id ty hmem
  · refine Hoare.Procedure.entryScopeAsPredicate.of_isSome hscope fun x hx => ?_
    by_cases hxh : x = h
    · exact .inr (hxh ▸ Core.Procedure.mem_entryScope_of_input hhKey)
    by_cases hxo : x = CoreIdent.mkOld h.name
    · exact .inr (hxo ▸ Core.Procedure.mkOld_mem_entryScope hwf.inout)
    · exact .inl (by rwa [withHeapMaps_store_of_ne hxh hxo] at hx)

/-- **The exit of a separation specification.**  Where the fragment postcondition holds with
    `h` holding `mF` and `old h` holding `m₀`, whose heap is the entry fragment's, the
    whole-heap postcondition of an instance `proc` of a procedure specified with
    `spec separation(h)` holds at the store `σ`, when `σ` holds at `h` a map whose heap is the
    fragment `mF` and the rest `m₂`, and at `old h` the entry heap, which is the entry fragment
    and the same rest. -/
private theorem contractPost_of_fragExit {F : Lambda.Factory CoreLParams} {κ : HeapKind}
    {h : Expression.Ident} {procName : String} {m : ExpressionMetadata}
    {reqs ens : ListMap CoreLabel Procedure.Check} {olds : List (Expression.Ident × LMonoTy)}
    {proc : Procedure}
    (hsep : F["Map.sepConj"]? = some mapSepConjFunc.func)
    (hsplit : F["Map.split"]? = some mapSplitFunc.func)
    (hand : F["Bool.And"]? = some (Lambda.boolAndFunc (T := CoreLParams)).func)
    (hcl : SeparationClausesWF κ h (joinClauses s!"{procName}_requires_0" m reqs).2.expr
      (joinClauses s!"{procName}_ensures_0" m ens).2.expr)
    (hspec : proc.spec = separationSpec m procName h κ.K κ.V κ.u reqs ens olds)
    (hhOld : ∀ p ∈ olds, h ≠ CoreIdent.mkOld p.1.name) {ρ : Imperative.Env Expression}
    (hf : ρ.factory.factory = F)
    {mv mvE mF m₀ m₁ m₂ : SortDenote ρ.factory.model.tcInterp (κ.keySort ρ.factory) →
      SortDenote ρ.factory.model.tcInterp (κ.sort ρ.factory)}
    (hst : ρ.store h = some (keyMapVal ρ.factory (κ.keySort ρ.factory) (κ.sort ρ.factory) mv))
    (ho : ρ.store (CoreIdent.mkOld h.name) =
      some (keyMapVal ρ.factory (κ.keySort ρ.factory) (κ.sort ρ.factory) mvE))
    (hs : HeapSplit (heapOf ρ.factory.model (κ.keySort ρ.factory) (κ.sort ρ.factory)
        (κ.key ρ.factory) (κ.unalloc ρ.factory) mv)
      (heapOf ρ.factory.model (κ.keySort ρ.factory) (κ.sort ρ.factory) (κ.key ρ.factory)
        (κ.unalloc ρ.factory) mF)
      (heapOf ρ.factory.model (κ.keySort ρ.factory) (κ.sort ρ.factory) (κ.key ρ.factory)
        (κ.unalloc ρ.factory) m₂))
    (hs₀ : HeapSplit (heapOf ρ.factory.model (κ.keySort ρ.factory) (κ.sort ρ.factory)
        (κ.key ρ.factory) (κ.unalloc ρ.factory) mvE)
      (heapOf ρ.factory.model (κ.keySort ρ.factory) (κ.sort ρ.factory) (κ.key ρ.factory)
        (κ.unalloc ρ.factory) m₁)
      (heapOf ρ.factory.model (κ.keySort ρ.factory) (κ.sort ρ.factory) (κ.key ρ.factory)
        (κ.unalloc ρ.factory) m₂))
    (hm₀ : heapOf ρ.factory.model (κ.keySort ρ.factory) (κ.sort ρ.factory) (κ.key ρ.factory)
        (κ.unalloc ρ.factory) m₀ =
      heapOf ρ.factory.model (κ.keySort ρ.factory) (κ.sort ρ.factory) (κ.key ρ.factory)
        (κ.unalloc ρ.factory) m₁)
    (hpost : Hoare.Procedure.contractPost F { proc with spec := fragmentSpec m procName reqs ens }
      (withHeapMaps κ h ρ mF m₀))
    {σP : CoreStore}
    (hσPh : σP h = some (keyMapVal ρ.factory (κ.keySort ρ.factory) (κ.sort ρ.factory) m₁))
    (hkeepP : ∀ y ∈ readsBesides h
      (readAtEntry m olds (joinClauses s!"{procName}_requires_0" m reqs).2.expr),
      ρ.store y = σP y)
    (hp : Expression.eval ρ.factory σP
      (readAtEntry m olds (joinClauses s!"{procName}_requires_0" m reqs).2.expr) =
      some (HasBool.ttVal ρ.factory)) :
    Hoare.Procedure.contractPost F proc ρ := by
  have hne : CoreIdent.mkOld h.name ≠ h := (CoreIdent.ne_mkOld h).symm
  -- The requires clause, read at the entry values of `olds`, reads `h` as the heap map.
  have hPh : ∀ ty, (h, ty) ∈
      (readAtEntry m olds (joinClauses s!"{procName}_requires_0" m reqs).2.expr).freeVars →
      ty = some (heapTy κ.K κ.V) := fun ty hy => by
    rcases mem_freeVars_readAtEntry hy with ⟨hP, -⟩ | ⟨q, hq, he⟩
    · simpa using List.all_eq_true.mp hcl.preHeap _ hP
    · exact absurd he (hhOld q hq)
  have hlcP :
      (readAtEntry m olds
        (joinClauses s!"{procName}_requires_0" m reqs).2.expr).lcAt 0 = Bool.true := by
    obtain ⟨-, hT, -⟩ := (LExpr.denoteEval_eq_ofBool_iff (T := CoreLParams)).mp hp
    exact LExpr.lcAt_annotateFvars.symm.trans (HasTypeA_nil_lcAt hT)
  -- The ensures clause reads `h` and `old h` as the heap maps.
  have hQh : ∀ ty, (h, ty) ∈ (joinClauses s!"{procName}_ensures_0" m ens).2.expr.freeVars →
      ty = some (heapTy κ.K κ.V) := fun ty hy => by
    simpa using List.all_eq_true.mp hcl.postHeap _ hy
  have hQo : ∀ ty, (CoreIdent.mkOld h.name, ty) ∈
      (joinClauses s!"{procName}_ensures_0" m ens).2.expr.freeVars →
      ty = some (heapTy κ.K κ.V) := fun ty hy => by
    simpa [hne] using List.all_eq_true.mp hcl.postOld _ hy
  intro l c hmem _ _
  rw [hspec] at hmem
  simp only [separationSpec, wrapSpec, fragmentSpec, ListMap.toList, List.map_cons,
    List.map_nil, conj, List.mem_singleton] at hmem
  refine .inl ⟨hf, ?_⟩
  show Expression.eval ρ.factory ρ.store c.expr = _
  rw [show c = _ from (Prod.mk.inj hmem).2]
  have hq : Expression.eval ρ.factory (withHeapMaps κ h ρ mF m₀).store
      (joinClauses s!"{procName}_ensures_0" m ens).2.expr = some (HasBool.ttVal ρ.factory) := by
    rcases hpost (joinClauses s!"{procName}_ensures_0" m ens).1
      (joinClauses s!"{procName}_ensures_0" m ens).2 (by simp [fragmentSpec, ListMap.toList])
      (joinClauses_attr _ _ _)
      ⟨fun _ => False⟩ with ⟨_, hex⟩ | ⟨hne', _⟩
    · exact hex
    · exact absurd hf hne'
  exact eval_postWrap_of_frag (hf ▸ hsep) (hf ▸ hsplit) (hf ▸ hand) hlcP hPh hQh hQo hst
    ho hs (hm₀ ▸ hs₀) withHeapMaps_store_self (withHeapMaps_store_old hne)
    (fun y ty _ hyh hyo => withHeapMaps_store_of_ne hyh hyo) hq hσPh
    (fun y ty hy hyh => (hkeepP y (mem_readsBesides hy hyh)).symm) hp hm₀.symm

/-- **Keeping what the precondition reads, at entry.**  Where `P`, none of whose variables other
    than `h` is `old h`, holds with `h` and `old h` holding `m₁`, that store holds a value at each
    variable other than `h` that `P` reads, the value `ρ` holds there. -/
private theorem keepEntry_of_pre {κ : HeapKind} {h : Expression.Ident} {P : Expression.Expr}
    (hno : ∀ y ∈ readsBesides h P, y ≠ CoreIdent.mkOld h.name) {ρ : Imperative.Env Expression}
    {m₁ : SortDenote ρ.factory.model.tcInterp (κ.keySort ρ.factory) →
      SortDenote ρ.factory.model.tcInterp (κ.sort ρ.factory)}
    (hPe : Expression.eval ρ.factory (withHeapMaps κ h ρ m₁ m₁).store P =
      some (HasBool.ttVal ρ.factory)) :
    ∀ y ∈ readsBesides h P, ((withHeapMaps κ h ρ m₁ m₁).store y).isSome ∧
      ρ.store y = (withHeapMaps κ h ρ m₁ m₁).store y := by
  intro y hy
  obtain ⟨hyh, ty, hmem⟩ := of_mem_readsBesides hy
  have hyo := hno y hy
  obtain ⟨hD, -, -⟩ := (LExpr.denoteEval_eq_ofBool_iff (T := CoreLParams)).mp hPe
  obtain ⟨v, hv, -⟩ := hD y (LExpr.mem_getVars_of_mem_freeVars hmem)
  exact ⟨by simp [hv], (withHeapMaps_store_of_ne hyh hyo).symm⟩

/-- A variable other than `h` that the fragment precondition reads is read by the whole-heap
    precondition of an instance `proc` of a procedure specified with `spec separation(h)`. -/
private theorem pre_reads_of_mem {κ : HeapKind} {h : Expression.Ident}
    {procName : String} {m : ExpressionMetadata} {reqs ens : ListMap CoreLabel Procedure.Check}
    {olds : List (Expression.Ident × LMonoTy)} {proc : Procedure}
    (hspec : proc.spec = separationSpec m procName h κ.K κ.V κ.u reqs ens olds)
    {y : Expression.Ident} {ty : Option LMonoTy}
    (hmem : (y, ty) ∈ (joinClauses s!"{procName}_requires_0" m reqs).2.expr.freeVars)
    (hyh : y ≠ h) :
    ∃ c ∈ proc.spec.preconditions.toList, (y, ty) ∈ c.2.expr.freeVars := by
  refine ⟨wrapClause (preWrap m h κ.K κ.V κ.u) (joinClauses s!"{procName}_requires_0" m reqs),
    by rw [hspec]; simp [separationSpec, wrapSpec, fragmentSpec, ListMap.toList], ?_⟩
  have hc : (y, ty) ∈ (LExpr.varClose 0 (heapVarT h κ.K κ.V)
      (joinClauses s!"{procName}_requires_0" m reqs).2.expr).freeVars :=
    (LExpr.mem_freeVars_varClose (T := CoreLParams)).mpr ⟨hmem, fun he => hyh he.1⟩
  simp [wrapClause, preWrap, sepConjE, hc]

/-- A variable other than `h` that the requires clause reads at the entry values of `olds` is
    not `old h`. -/
private theorem readAtEntry_not_old {κ : HeapKind} {h : Expression.Ident} {m : ExpressionMetadata}
    {olds : List (Expression.Ident × LMonoTy)} {P Q : Expression.Expr}
    (hcl : SeparationClausesWF κ h P Q) (hoh : ∀ p ∈ olds, p.1 ≠ h) :
    ∀ y ∈ readsBesides h (readAtEntry m olds P), y ≠ CoreIdent.mkOld h.name := by
  intro y hy he
  obtain ⟨-, ty, hmem⟩ := of_mem_readsBesides hy
  rcases mem_freeVars_readAtEntry hmem with ⟨hP, -⟩ | ⟨q, hq, hyq⟩
  · have := List.all_eq_true.mp hcl.preNoOld _ (he ▸ hP)
    simp at this
  · obtain ⟨x, tx⟩ := q
    refine hoh _ hq ?_
    have := CoreIdent.mkOld_injective (hyq.symm.trans he)
    cases x; cases h; simp_all

/-- **The whole-heap contract of a separation specification.**  A procedure specified with
    `spec separation(h)` (`Core.SeparationSpec.separationSpec`), whose body meets the fragment
    contract `Core.SeparationSpec.fragmentSpec` on the heap fragment it owns
    (`Procedure.contractSepTripleTotal`), meets its whole-heap contract
    (`Hoare.Procedure.contractTripleTotal`): at entry the heap splits into a fragment
    satisfying the requires clauses and a rest; the body runs on the fragment under the frame
    of the rest; at exit the heap splits into a fragment satisfying the ensures clauses, the
    entry fragment being some `f0` with the cells of a map satisfying the requires clauses, and
    the same rest. The postcondition reads the requires clauses again, each inout parameter of
    `olds` at its `old` value (`Core.SeparationSpec.readAtEntry`), so the body must not modify
    the other variables, besides `h`, that they read (`SeparationHeaderWF.keepsPre`), nor the
    `old` snapshots of `olds` (`SeparationHeaderWF.keepsOlds`). -/
theorem Procedure.contractTripleTotal_of_contractSepTripleTotal {p : Core.Program}
    {params : InitEnvWFParams} {κ : HeapKind} {h : Expression.Ident} {procName : String}
    {m : ExpressionMetadata} {reqs ens : ListMap CoreLabel Procedure.Check}
    {olds : List (Expression.Ident × LMonoTy)}
    (hsep : (p.factoryBeforeProcedure procName)["Map.sepConj"]? = some mapSepConjFunc.func)
    (hsplit : (p.factoryBeforeProcedure procName)["Map.split"]? = some mapSplitFunc.func)
    (hand : (p.factoryBeforeProcedure procName)["Bool.And"]? =
      some (Lambda.boolAndFunc (T := CoreLParams)).func)
    (hcl : SeparationClausesWF κ h (joinClauses s!"{procName}_requires_0" m reqs).2.expr
      (joinClauses s!"{procName}_ensures_0" m ens).2.expr)
    (hinst : ∀ proc₀, p.findProcByString? procName = some proc₀ → ∀ tys proc,
      proc₀.instantiateTypes tys = some proc →
      proc.spec = separationSpec m procName h κ.K κ.V κ.u reqs ens olds ∧
        SeparationHeaderWF κ h olds proc)
    (hT : Procedure.contractSepTripleTotal p params κ h procName
      (fun _ => fragmentSpec m procName reqs ens)) :
    Hoare.Procedure.contractTripleTotal p params procName := by
  obtain ⟨proc₀, hfind, hall⟩ := hT
  refine ⟨proc₀, hfind, fun tys proc hi => ?_⟩
  obtain ⟨hct, hbody⟩ := hall tys proc hi
  obtain ⟨hspec, hwf⟩ := hinst proc₀ hfind tys proc hi
  have hoh : ∀ p ∈ olds, p.1 ≠ h := fun p hp => (hwf.oldsInout p hp).2
  have hhOld : ∀ p ∈ olds, h ≠ CoreIdent.mkOld p.1.name := fun p hp he =>
    hwf.oldFresh.inout _ (hwf.oldsInout p hp).1 (he ▸ List.mem_append_left _
      ((proc.header.mem_keys_getInoutParams h).1 hwf.inout).1)
  refine ⟨hct, ?_⟩
  cases hb : proc.body with
  | cfg _ _ => rw [hb] at hbody; exact hbody.elim
  | abstract => trivial
  | structured bss b =>
  rw [hb] at hbody
  show HoareTotal.Triple _ _ _ _ _ (factory := _)
  have hkeep : CoreIdent.mkOld h.name ∉
      Imperative.Block.modifiedVars [(Imperative.Stmt.block "" bss #[] : Statement)] := by
    simpa using hwf.keepsOld bss b hb
  refine HoareTotal.of_storeWF_pre _ params ?_
  have hkeepP : ∀ y ∈ readsBesides h
      (readAtEntry m olds (joinClauses s!"{procName}_requires_0" m reqs).2.expr),
      y ∉ Imperative.Block.modifiedVars [(Imperative.Stmt.block "" bss #[] : Statement)] :=
    fun y hy => by
      obtain ⟨hyh, ty, hmem⟩ := of_mem_readsBesides hy
      rcases mem_freeVars_readAtEntry hmem with ⟨hP, hno⟩ | ⟨q, hq, rfl⟩
      · obtain ⟨c, hc, hyc⟩ := pre_reads_of_mem hspec hP hyh
        simpa using hwf.keepsPre bss b hb c hc _ hyc hyh hno
      · simpa using hwf.keepsOlds bss b hb q hq
  refine HoareTotal.ghost _ params (C := fun g : SepEntry κ =>
      HeapSplit (heapOf g.fz.model (κ.keySort g.fz) (κ.sort g.fz) (κ.key g.fz)
        (κ.unalloc g.fz) g.mvE)
        (heapOf g.fz.model (κ.keySort g.fz) (κ.sort g.fz) (κ.key g.fz) (κ.unalloc g.fz) g.m₁)
        (heapOf g.fz.model (κ.keySort g.fz) (κ.sort g.fz) (κ.key g.fz) (κ.unalloc g.fz) g.m₂) ∧
      Expression.eval g.fz g.σP
        (readAtEntry m olds (joinClauses s!"{procName}_requires_0" m reqs).2.expr) =
        some (HasBool.ttVal g.fz) ∧
      g.σP h = some (keyMapVal g.fz (κ.keySort g.fz) (κ.sort g.fz) g.m₁))
    (fun g _ => HoareTotal.keep_vars (σ := g.σP) _ params
      (HoareTotal.keep_factory (E := g.fz) _ params
      (HoareTotal.keep_var (v := keyMapVal g.fz (κ.keySort g.fz) (κ.sort g.fz) g.mvE) _ params
        (hbody (heapOf g.fz.model (κ.keySort g.fz) (κ.sort g.fz) (κ.key g.fz) (κ.unalloc g.fz) g.m₁)
          (· = heapOf g.fz.model (κ.keySort g.fz) (κ.sort g.fz) (κ.key g.fz)
            (κ.unalloc g.fz) g.m₂)) hkeep)) hkeepP) ?_ ?_
  · -- The entry splits into the fragment the requires clauses describe and a rest.
    rintro ρ ⟨⟨hpre, hax⟩, hwfs⟩
    obtain ⟨mvE, m₁, m₂, hw, hs, hP, hPe⟩ :=
      fragEntry_of_contractPre hsep hsplit hand hcl hspec hwf hpre hwfs
    exact ⟨⟨ρ.factory, mvE, m₁, m₂, (withHeapMaps κ h ρ m₁ m₁).store⟩,
      ⟨hs, hPe, withHeapMaps_store_self⟩, ⟨⟨⟨hpre.2.1, _, ⟨mvE, hw, rfl⟩, _, _, hs.1, hs.2,
      ⟨⟨m₁, rfl, hP⟩, rfl, hax⟩, rfl⟩, (hpre.2.2.1 h hwf.inout).trans hw⟩, rfl⟩,
      keepEntry_of_pre (readAtEntry_not_old hcl hoh) hPe⟩
  · -- The exit: the fragment the ensures clauses describe and the same rest.
    rintro ⟨fz, mvE, m₁, m₂, σP⟩ ρ' ⟨hs, hpe, hσPh⟩ ⟨⟨⟨⟨hf', Hf, ⟨mv', hst', hHf⟩, H₁, H₂, hd, hj,
      ⟨mF, m₀, hmF, hm₀, hpostF⟩, hR⟩, hoρ'⟩, hfz⟩, hkp⟩
    subst hfz
    have hR' : H₂ = _ := hR
    subst hR' hmF hHf
    exact contractPost_of_fragExit hsep hsplit hand hcl hspec hhOld hf' hst' hoρ' ⟨hd, hj⟩ hs hm₀
      hpostF hσPh hkp hpe


/-- **The whole-heap contract of a separation specification, under partial correctness**:
    `Procedure.contractTripleTotal_of_contractSepTripleTotal` for `Procedure.contractSepTriple`
    and `Hoare.Procedure.contractTriple`. It also covers a body given as a control-flow graph,
    whose commands do not modify `old h` (`SeparationHeaderWF.keepsOldCFG`), from each entry
    environment, with the postcondition read on the final store projected onto the entry's
    variables. -/
theorem Procedure.contractTriple_of_contractSepTriple {p : Core.Program}
    {params : InitEnvWFParams} {κ : HeapKind} {h : Expression.Ident} {procName : String}
    {m : ExpressionMetadata} {reqs ens : ListMap CoreLabel Procedure.Check}
    {olds : List (Expression.Ident × LMonoTy)}
    (hsep : (p.factoryBeforeProcedure procName)["Map.sepConj"]? = some mapSepConjFunc.func)
    (hsplit : (p.factoryBeforeProcedure procName)["Map.split"]? = some mapSplitFunc.func)
    (hand : (p.factoryBeforeProcedure procName)["Bool.And"]? =
      some (Lambda.boolAndFunc (T := CoreLParams)).func)
    (hcl : SeparationClausesWF κ h (joinClauses s!"{procName}_requires_0" m reqs).2.expr
      (joinClauses s!"{procName}_ensures_0" m ens).2.expr)
    (hinst : ∀ proc₀, p.findProcByString? procName = some proc₀ → ∀ tys proc,
      proc₀.instantiateTypes tys = some proc →
      proc.spec = separationSpec m procName h κ.K κ.V κ.u reqs ens olds ∧
        SeparationHeaderWF κ h olds proc)
    (hT : Procedure.contractSepTriple p params κ h procName
      (fun _ => fragmentSpec m procName reqs ens)) :
    Hoare.Procedure.contractTriple p params procName := by
  obtain ⟨proc₀, hfind, hall⟩ := hT
  refine ⟨proc₀, hfind, fun tys proc hi => ?_⟩
  obtain ⟨hct, hbody⟩ := hall tys proc hi
  obtain ⟨hspec, hwf⟩ := hinst proc₀ hfind tys proc hi
  have hoh : ∀ p ∈ olds, p.1 ≠ h := fun p hp => (hwf.oldsInout p hp).2
  have hhOld : ∀ p ∈ olds, h ≠ CoreIdent.mkOld p.1.name := fun p hp he =>
    hwf.oldFresh.inout _ (hwf.oldsInout p hp).1 (he ▸ List.mem_append_left _
      ((proc.header.mem_keys_getInoutParams h).1 hwf.inout).1)
  refine ⟨hct, ?_⟩
  cases hb : proc.body with
  | abstract => trivial
  | structured bss b =>
  rw [hb] at hbody
  show Hoare.Triple _ _ _ _ _ (factory := _)
  have hkeep : CoreIdent.mkOld h.name ∉
      Imperative.Block.modifiedVars [(Imperative.Stmt.block "" bss #[] : Statement)] := by
    simpa using hwf.keepsOld bss b hb
  refine Hoare.of_storeWF_pre _ params ?_
  have hkeepP : ∀ y ∈ readsBesides h
      (readAtEntry m olds (joinClauses s!"{procName}_requires_0" m reqs).2.expr),
      y ∉ Imperative.Block.modifiedVars [(Imperative.Stmt.block "" bss #[] : Statement)] :=
    fun y hy => by
      obtain ⟨hyh, ty, hmem⟩ := of_mem_readsBesides hy
      rcases mem_freeVars_readAtEntry hmem with ⟨hP, hno⟩ | ⟨q, hq, rfl⟩
      · obtain ⟨c, hc, hyc⟩ := pre_reads_of_mem hspec hP hyh
        simpa using hwf.keepsPre bss b hb c hc _ hyc hyh hno
      · simpa using hwf.keepsOlds bss b hb q hq
  refine Hoare.ghost _ params (C := fun g : SepEntry κ =>
      HeapSplit (heapOf g.fz.model (κ.keySort g.fz) (κ.sort g.fz) (κ.key g.fz)
        (κ.unalloc g.fz) g.mvE)
        (heapOf g.fz.model (κ.keySort g.fz) (κ.sort g.fz) (κ.key g.fz) (κ.unalloc g.fz) g.m₁)
        (heapOf g.fz.model (κ.keySort g.fz) (κ.sort g.fz) (κ.key g.fz) (κ.unalloc g.fz) g.m₂) ∧
      Expression.eval g.fz g.σP
        (readAtEntry m olds (joinClauses s!"{procName}_requires_0" m reqs).2.expr) =
        some (HasBool.ttVal g.fz) ∧
      g.σP h = some (keyMapVal g.fz (κ.keySort g.fz) (κ.sort g.fz) g.m₁))
    (fun g _ => Hoare.keep_vars (σ := g.σP) _ params
      (Hoare.keep_factory (E := g.fz) _ params
      (Hoare.keep_var (v := keyMapVal g.fz (κ.keySort g.fz) (κ.sort g.fz) g.mvE) _ params
        (hbody (heapOf g.fz.model (κ.keySort g.fz) (κ.sort g.fz) (κ.key g.fz) (κ.unalloc g.fz) g.m₁)
          (· = heapOf g.fz.model (κ.keySort g.fz) (κ.sort g.fz) (κ.key g.fz)
            (κ.unalloc g.fz) g.m₂)) hkeep)) hkeepP) ?_ ?_
  · -- The entry splits into the fragment the requires clauses describe and a rest.
    rintro ρ ⟨⟨hpre, hax⟩, hwfs⟩
    obtain ⟨mvE, m₁, m₂, hw, hs, hP, hPe⟩ :=
      fragEntry_of_contractPre hsep hsplit hand hcl hspec hwf hpre hwfs
    exact ⟨⟨ρ.factory, mvE, m₁, m₂, (withHeapMaps κ h ρ m₁ m₁).store⟩,
      ⟨hs, hPe, withHeapMaps_store_self⟩, ⟨⟨⟨hpre.2.1, _, ⟨mvE, hw, rfl⟩, _, _, hs.1, hs.2,
      ⟨⟨m₁, rfl, hP⟩, rfl, hax⟩, rfl⟩, (hpre.2.2.1 h hwf.inout).trans hw⟩, rfl⟩,
      keepEntry_of_pre (readAtEntry_not_old hcl hoh) hPe⟩
  · -- The exit: the fragment the ensures clauses describe and the same rest.
    rintro ⟨fz, mvE, m₁, m₂, σP⟩ ρ' ⟨hs, hpe, hσPh⟩ ⟨⟨⟨⟨hf', Hf, ⟨mv', hst', hHf⟩, H₁, H₂, hd, hj,
      ⟨mF, m₀, hmF, hm₀, hpostF⟩, hR⟩, hoρ'⟩, hfz⟩, hkp⟩
    subst hfz
    have hR' : H₂ = _ := hR
    subst hR' hmF hHf
    exact contractPost_of_fragExit hsep hsplit hand hcl hspec hhOld hf' hst' hoρ' ⟨hd, hj⟩ hs hm₀
      hpostF hσPh hkp hpe
  | cfg cfg b =>
  rw [hb] at hbody
  intro ρEntry
  show Hoare.TripleUnstructured _ _ _ _ _ (factory := _)
  have hkeep := hwf.keepsOldCFG cfg b hb
  have hkeepP : ∀ y ∈ readsBesides h
      (readAtEntry m olds (joinClauses s!"{procName}_requires_0" m reqs).2.expr),
      y ∉ HasVarsImp.modifiedVars (P := Expression) cfg := fun y hy => by
    obtain ⟨hyh, ty, hmem⟩ := of_mem_readsBesides hy
    rcases mem_freeVars_readAtEntry hmem with ⟨hP, hno⟩ | ⟨q, hq, rfl⟩
    · obtain ⟨c, hc, hyc⟩ := pre_reads_of_mem hspec hP hyh
      exact hwf.keepsPreCFG cfg b hb c hc _ hyc hyh hno
    · exact hwf.keepsOldsCFG cfg b hb q hq
  refine Hoare.TripleUnstructured.of_storeWF_pre _ params ?_
  refine Strata.Logic.Hoare.ghost (EventLang.coreCFG _) params (C := fun g : SepEntry κ =>
      HeapSplit (heapOf g.fz.model (κ.keySort g.fz) (κ.sort g.fz) (κ.key g.fz)
        (κ.unalloc g.fz) g.mvE)
        (heapOf g.fz.model (κ.keySort g.fz) (κ.sort g.fz) (κ.key g.fz) (κ.unalloc g.fz) g.m₁)
        (heapOf g.fz.model (κ.keySort g.fz) (κ.sort g.fz) (κ.key g.fz) (κ.unalloc g.fz) g.m₂) ∧
      (ρEntry.store h).isSome ∧ (ρEntry.store (CoreIdent.mkOld h.name)).isSome ∧
      Expression.eval g.fz g.σP
        (readAtEntry m olds (joinClauses s!"{procName}_requires_0" m reqs).2.expr) =
        some (HasBool.ttVal g.fz) ∧
      g.σP h = some (keyMapVal g.fz (κ.keySort g.fz) (κ.sort g.fz) g.m₁) ∧
      ∀ y ∈ readsBesides h
        (readAtEntry m olds (joinClauses s!"{procName}_requires_0" m reqs).2.expr),
        (ρEntry.store y).isSome)
    (fun g _ => Hoare.TripleUnstructured.keep_vars (σ := g.σP) _ params
      (Hoare.TripleUnstructured.keep_factory (E := g.fz) _ params
      (Hoare.TripleUnstructured.keep_var (v := keyMapVal g.fz (κ.keySort g.fz)
        (κ.sort g.fz) g.mvE) _ params
        (hbody (heapOf g.fz.model (κ.keySort g.fz) (κ.sort g.fz) (κ.key g.fz)
          (κ.unalloc g.fz) g.m₁) ρEntry
          (· = heapOf g.fz.model (κ.keySort g.fz) (κ.sort g.fz) (κ.key g.fz)
            (κ.unalloc g.fz) g.m₂)) hkeep)) hkeepP) ?_ ?_
  · -- The entry splits into the fragment the requires clauses describe and a rest.
    rintro ρ ⟨⟨⟨hpre, hax⟩, rfl⟩, hwfs⟩
    obtain ⟨mvE, m₁, m₂, hw, hs, hP, hPe⟩ :=
      fragEntry_of_contractPre hsep hsplit hand hcl hspec hwf hpre hwfs
    have hke := keepEntry_of_pre (readAtEntry_not_old hcl hoh) hPe
    exact ⟨⟨ρ.factory, mvE, m₁, m₂, (withHeapMaps κ h ρ m₁ m₁).store⟩,
      ⟨hs, by simp [hw], by simp [(hpre.2.2.1 h hwf.inout).trans hw], hPe,
        withHeapMaps_store_self, fun y hy => (hke y hy).2 ▸ (hke y hy).1⟩,
      ⟨⟨⟨hpre.2.1, _, ⟨mvE, hw, rfl⟩, _, _, hs.1, hs.2,
      ⟨⟨⟨m₁, rfl, hP⟩, rfl, hax⟩, rfl⟩, rfl⟩, (hpre.2.2.1 h hwf.inout).trans hw⟩, rfl⟩, hke⟩
  · -- The exit: the fragment the ensures clauses describe and the same rest.
    rintro ⟨fz, mvE, m₁, m₂, σP⟩ ρ' ⟨hs, hdh, hdo, hpe, hσPh, hdP⟩ ⟨⟨⟨⟨hf', Hf, ⟨mv', hst', hHf⟩,
      H₁, H₂, hd, hj, ⟨mF, m₀, hmF, hm₀, hpostF⟩, hR⟩, hoρ'⟩, hfz⟩, hkp⟩
    subst hfz
    -- The final store, projected onto the entry's variables, keeps `h` and `old h`.
    have hst'p : (Imperative.projectStore ρEntry.store ρ'.store) h = ρ'.store h := by
      simp [Imperative.projectStore, hdh]
    have hoρ'p : (Imperative.projectStore ρEntry.store ρ'.store) (CoreIdent.mkOld h.name) =
        ρ'.store (CoreIdent.mkOld h.name) := by
      simp [Imperative.projectStore, hdo]
    have hR' : H₂ = _ := hR
    subst hR' hmF hHf
    exact contractPost_of_fragExit
      (ρ := { ρ' with store := Imperative.projectStore ρEntry.store ρ'.store })
      hsep hsplit hand hcl hspec hhOld hf' (hst'p.trans hst') (hoρ'p.trans hoρ') ⟨hd, hj⟩ hs hm₀
      hpostF
      hσPh (fun y hy => by simp [Imperative.projectStore, hdP y hy, hkp y hy]) hpe

end Core.Logic.Separation

end -- public section
