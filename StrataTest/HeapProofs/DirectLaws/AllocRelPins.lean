/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import all Strata.DL.Lambda.Denote.LExprDenote
import all Strata.DL.Lambda.Denote.LExprDenoteProps
import all Strata.DL.Lambda.Denote.LExprDenoteSubst
import all Strata.DL.Lambda.Denote.LExprDenoteCompute
import all Strata.DL.Lambda.FactoryProps
import all Strata.DL.Lambda.Factory
import all Strata.DL.Lambda.IntBoolFactory
import all Strata.Languages.Core.AggregateTypesFactory
import all Strata.Transform.ContextualRewrite.RulesCorrect.MapsSeqs
import Strata.Languages.Core.Identifiers
import all StrataTest.HeapProofs.DirectLaws.Pins

/-! # Relational allocation laws: shared interpretation pins

The generated allocator vocabulary, pinned as literal factory entries, and the
interpretation facts the five relational allocation laws share:

- the checked `$__heap.Alloc.freshFor`, `$__heap.Alloc.mark`,
  `$__heap.Alloc.allocated` (with its table read pinned, unlike
  `NullUnallocated`'s `allocAllocatedFn`, whose selector is existential) and
  `$__heap.Alloc.allocatesExactly` entries;
- the checked after-heap `$__heap.markHeap` entry and the 3-ary wrapper shape
  `w(x, y, z) := g(s(x), s(y), z)` of `Heap.allocatesExactly`;
- generated unsafe destructor shapes with their projection evaluators, and the
  retraction pins `Heap..alloc!($__heap.MkHeap(a, m)) = a` and
  `$__heapAlloc..members!($__heap.MkAlloc(m)) = m`;
- `Bool.Or`'s truth table (mirror of `interp_boolAnd`);
- the select/update theory of Core's `update` entry axioms, bridged through the
  upstream `law_updateSelect` / `law_updatePreserve` unfoldings.

Each pin is conditioned on a factory-lookup hypothesis, so the lemmas apply to
every prefix factory once layer 2 establishes the lookups. Everything is
metadata-agnostic: the literal entries take every expression metadata value as
a parameter (the semantics never reads it). -/

namespace Core.Heap.Proofs.DirectLaws

open Lambda

/-! ## Ground types of the allocator signature -/

/-- The generated `Tag` sort. -/
abbrev tagTyP : LMonoTy := .tcons "Tag" []
/-- The allocation-table representation `Map Ref bool`. -/
abbrev mapRBTy : LMonoTy := .tcons "Map" [refTy, .bool]
/-- The row-table representation `Map Ref $__heapRow`. -/
abbrev rowMapTy : LMonoTy := .tcons "Map" [refTy, .tcons "$__heapRow" []]

/-! ## The classical decision of an equality's denotation -/

/-- The classical decision of a proposition, as the denotational semantics
    takes it at `eq` nodes. -/
noncomputable def cdec (p : Prop) : Bool := @decide p (Classical.propDecidable p)

/-- `cdec` of a true proposition. -/
theorem cdec_true {p : Prop} (hp : p) : cdec p = true :=
  @decide_eq_true _ (Classical.propDecidable _) hp

/-- `cdec` of a false proposition. -/
theorem cdec_false {p : Prop} (hp : ¬ p) : cdec p = false :=
  @decide_eq_false _ (Classical.propDecidable _) hp

/-- A true `cdec` decision yields the proposition. -/
theorem of_cdec_true {p : Prop} (h : cdec p = true) : p :=
  @of_decide_eq_true _ (Classical.propDecidable _) h

/-- An equality node denotes the classical decision of its sides' denotations. -/
theorem denote_eq_cdec {T : LExprParams} {tcInterp : TyConstrInterp}
    {opInterp : OpInterp tcInterp} {fvarVal : FreeVarVal T tcInterp} {vt : TyVarVal}
    {m : T.Metadata} {e1 e2 : LExprM T} {τ : LMonoTy} {Δ : List LMonoTy}
    (bvarVal : BVarVal tcInterp vt Δ)
    (h1 : LExpr.HasTypeA Δ e1 τ) (h2 : LExpr.HasTypeA Δ e2 τ)
    (h : LExpr.HasTypeA Δ (.eq m e1 e2) .bool) :
    LExpr.denote tcInterp opInterp fvarVal vt bvarVal (.eq m e1 e2) .bool h
      = cdec (LExpr.denote tcInterp opInterp fvarVal vt bvarVal e1 τ h1
          = LExpr.denote tcInterp opInterp fvarVal vt bvarVal e2 τ h2) :=
  (Denotes_denote (Denotes.eq_decide
    (denote_Denotes tcInterp opInterp fvarVal vt bvarVal e1 τ h1)
    (denote_Denotes tcInterp opInterp fvarVal vt bvarVal e2 τ h2))).symm

/-! ## `Bool.Or` -/

/-- `Bool.Or` denotes Boolean disjunction under every consistent interpretation
    of a factory with Core's built-in entry (mirror of `interp_boolAnd`). -/
theorem interp_boolOr {F : Lambda.Factory CoreLParams} (I : Interp F)
    (hget : F["Bool.Or"]? = some (Lambda.boolOrFunc (T := CoreLParams)).func)
    (md : CoreExprMetadata) (vt : TyVarVal) :
    ∀ p q : Bool,
      I.opInterp "Bool.Or" (LMonoTy.substTyVars vt (.arrow .bool (.arrow .bool .bool))) p q
        = (p || q) := by
  have fvarVal := defaultFVar I
  obtain ⟨nce, hnce⟩ := Option.isSome_iff_exists.mp
    (show ((Lambda.boolOrFunc (T := CoreLParams)).func.concreteEval).isSome = true from rfl)
  have hor_mem : "Bool.Or" ∈ F := FactoryG.getElem?_some_implies_mem hget
  have hor_elem : F["Bool.Or"]'hor_mem = (Lambda.boolOrFunc (T := CoreLParams)).func :=
    FactoryG.getElem?_some_getElem hget
  have h_ic := I.interpConsistent.2 "Bool.Or" hor_mem nce (by rw [hor_elem]; exact hnce)
  rw [hor_elem] at h_ic
  unfold LFuncG.InterpConsistentEval at h_ic
  intro p q
  have h_eval : nce md
      (some ((Lambda.boolOrFunc (T := CoreLParams)).func.instTy Subst.empty))
      [.boolConst md p, .boolConst md q] = some (.boolConst md (p || q)) := by
    have hb : ((Lambda.boolOrFunc (T := CoreLParams)).func.concreteEval).bind
        (fun g => g md
          (some ((Lambda.boolOrFunc (T := CoreLParams)).func.instTy Subst.empty))
          [.boolConst md p, .boolConst md q]) = some (.boolConst md (p || q)) := by
      cases p <;> cases q <;> rfl
    rw [hnce] at hb
    simpa using hb
  have h := h_ic vt fvarVal md Subst.empty [.boolConst md p, .boolConst md q]
    (.boolConst md (p || q)) h_eval
    (by intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl <;> exact LExpr.ctorsIn_const.2 rfl)
    (LExpr.ctorsIn_const.2 rfl)
    (.cons (.const rfl) (.cons (.const rfl) .nil)) (.const rfl)
  simp only [LExpr.boolConst, denote_const] at h
  repeat erw [denoteArgs] at h
  simp only [denote_const] at h
  change (p || q) = I.opInterp "Bool.Or"
    (LMonoTy.substTyVars vt (.arrow .bool (.arrow .bool .bool))) p q at h
  exact h.symm

/-! ## Generated unsafe destructor shapes and retraction pins -/

/-- A generated unsafe destructor entry: no body, a concrete evaluator, no
    preconditions (single-constructor datatypes). The argument name, attributes
    and evaluator are parameters; the evaluator's projection behavior is pinned
    separately where used. -/
def dtorFnShape (fname : String) (xname : CoreIdent) (xty τ : LMonoTy)
    (battr : Array Strata.DL.Util.FuncAttr) (ce : ConcreteEval CoreLParams) :
    LFunc CoreLParams :=
  LFuncG.mk ⟨fname, ()⟩ [] false false [(xname, xty)] τ none battr (some ce)

/-- The retraction forced by a one-argument constructor's unsafe destructor:
    `d(c(x)) = x` (generic mirror of `interp_bits_selector`). -/
theorem interp_dtor1_selector {F : Lambda.Factory CoreLParams} (I : Interp F)
    {fname cname : String} {xname : CoreIdent} {xty τ : LMonoTy}
    {battr : Array Strata.DL.Util.FuncAttr} {ce : ConcreteEval CoreLParams}
    (hget : F[fname]? = some (dtorFnShape fname xname xty τ battr ce))
    (hceval : ∀ (md : CoreExprMetadata) (oty : Option LMonoTy) (m₁ m₂ : CoreExprMetadata)
      (ann : Option LMonoTy) (arg : LExprM CoreLParams),
      ce md oty [.app m₁ (.op m₂ ⟨cname, ()⟩ ann) arg] = some arg)
    (md : CoreExprMetadata) (vt : TyVarVal) :
    ∀ x : SortDenote I.tcInterp (LMonoTy.substTyVars vt τ),
      I.opInterp fname (LMonoTy.substTyVars vt (.arrow xty τ))
        (I.opInterp cname (LMonoTy.substTyVars vt (.arrow τ xty)) x)
        = x := by
  intro x
  have fvarVal := defaultFVar I
  have hmem : fname ∈ F := FactoryG.getElem?_some_implies_mem hget
  have helem : F[fname]'hmem = dtorFnShape fname xname xty τ battr ce :=
    FactoryG.getElem?_some_getElem hget
  have h_ic := I.interpConsistent.2 fname hmem ce (by rw [helem]; rfl)
  rw [helem] at h_ic
  unfold LFuncG.InterpConsistentEval at h_ic
  have t_x : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.read md ⟨"x", ()⟩ (some τ)) τ := .read (fun _ hc => by simp at hc)
  have t_ctor : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.app md (.op md ⟨cname, ()⟩ (some (.arrow τ xty)))
        (.read md ⟨"x", ()⟩ (some τ))) xty := .app .op t_x
  have h := h_ic vt
    (fvarVal.withArgs [(⟨"x", ()⟩, LMonoTy.substTyVars vt τ)] (.cons x .nil))
    md Subst.empty
    [.app md (.op md ⟨cname, ()⟩ (some (.arrow τ xty)))
      (.read md ⟨"x", ()⟩ (some τ))]
    (.read md ⟨"x", ()⟩ (some τ))
    (hceval md _ md md (some (.arrow τ xty)) (.read md ⟨"x", ()⟩ (some τ)))
    (by intro a ha
        simp only [List.mem_singleton] at ha
        subst ha
        simp [LExpr.CtorsIn, LExpr.getConsts])
    (by simp [LExpr.CtorsIn, LExpr.getConsts])
    (.cons t_ctor .nil) t_x
  have hxread : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
      (fvarVal.withArgs [(⟨"x", ()⟩, LMonoTy.substTyVars vt τ)] (.cons x .nil))
      vt .nil (.read md ⟨"x", ()⟩ (some τ)) τ t_x = x := by
    rw [denote_fvar]
    exact IdentInterp.withArgs_cons_self fvarVal ⟨"x", ()⟩ (LMonoTy.substTyVars vt τ)
      [] x .nil
  have hctor_val : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
      (fvarVal.withArgs [(⟨"x", ()⟩, LMonoTy.substTyVars vt τ)] (.cons x .nil))
      vt .nil
      (.app md (.op md ⟨cname, ()⟩ (some (.arrow τ xty)))
        (.read md ⟨"x", ()⟩ (some τ))) xty t_ctor
      = I.opInterp cname (LMonoTy.substTyVars vt (.arrow τ xty)) x := by
    rw [denote_app .nil .op t_x, denote_op, hxread]
  have h' : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
      (fvarVal.withArgs [(⟨"x", ()⟩, LMonoTy.substTyVars vt τ)] (.cons x .nil))
      vt .nil (.read md ⟨"x", ()⟩ (some τ)) τ t_x
      = I.opInterp fname (LMonoTy.substTyVars vt (.arrow xty τ))
          (LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
            (fvarVal.withArgs [(⟨"x", ()⟩, LMonoTy.substTyVars vt τ)] (.cons x .nil))
            vt .nil
            (.app md (.op md ⟨cname, ()⟩ (some (.arrow τ xty)))
              (.read md ⟨"x", ()⟩ (some τ))) xty t_ctor) := h
  rw [hxread, hctor_val] at h'
  exact h'.symm

/-- The first-component retraction forced by a two-argument constructor's unsafe
    destructor: `d(c(x, y)) = x`. -/
theorem interp_dtor2_selector0 {F : Lambda.Factory CoreLParams} (I : Interp F)
    {fname cname : String} {xname : CoreIdent} {xty σ₁ σ₂ : LMonoTy}
    {battr : Array Strata.DL.Util.FuncAttr} {ce : ConcreteEval CoreLParams}
    (hget : F[fname]? = some (dtorFnShape fname xname xty σ₁ battr ce))
    (hceval : ∀ (md : CoreExprMetadata) (oty : Option LMonoTy)
      (m₁ m₂ m₃ : CoreExprMetadata) (ann : Option LMonoTy)
      (arg₁ arg₂ : LExprM CoreLParams),
      ce md oty [.app m₁ (.app m₂ (.op m₃ ⟨cname, ()⟩ ann) arg₁) arg₂] = some arg₁)
    (md : CoreExprMetadata) (vt : TyVarVal) :
    ∀ (x : SortDenote I.tcInterp (LMonoTy.substTyVars vt σ₁))
      (y : SortDenote I.tcInterp (LMonoTy.substTyVars vt σ₂)),
      I.opInterp fname (LMonoTy.substTyVars vt (.arrow xty σ₁))
        (I.opInterp cname (LMonoTy.substTyVars vt (.arrow σ₁ (.arrow σ₂ xty))) x y)
        = x := by
  intro x y
  have fvarVal := defaultFVar I
  have hne_yx : (⟨"y", ()⟩ : CoreIdent) ≠ ⟨"x", ()⟩ :=
    fun h => absurd (congrArg Identifier.name h) (by decide)
  have hmem : fname ∈ F := FactoryG.getElem?_some_implies_mem hget
  have helem : F[fname]'hmem = dtorFnShape fname xname xty σ₁ battr ce :=
    FactoryG.getElem?_some_getElem hget
  have h_ic := I.interpConsistent.2 fname hmem ce (by rw [helem]; rfl)
  rw [helem] at h_ic
  unfold LFuncG.InterpConsistentEval at h_ic
  have t_x : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.read md ⟨"x", ()⟩ (some σ₁)) σ₁ := .read (fun _ hc => by simp at hc)
  have t_y : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.read md ⟨"y", ()⟩ (some σ₂)) σ₂ := .read (fun _ hc => by simp at hc)
  have t_c1 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.app md (.op md ⟨cname, ()⟩ (some (.arrow σ₁ (.arrow σ₂ xty))))
        (.read md ⟨"x", ()⟩ (some σ₁))) (.arrow σ₂ xty) := .app .op t_x
  have t_ctor : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.app md (.app md (.op md ⟨cname, ()⟩ (some (.arrow σ₁ (.arrow σ₂ xty))))
        (.read md ⟨"x", ()⟩ (some σ₁))) (.read md ⟨"y", ()⟩ (some σ₂))) xty :=
    .app t_c1 t_y
  have h := h_ic vt
    (fvarVal.withArgs
      [(⟨"x", ()⟩, LMonoTy.substTyVars vt σ₁), (⟨"y", ()⟩, LMonoTy.substTyVars vt σ₂)]
      (.cons x (.cons y .nil)))
    md Subst.empty
    [.app md (.app md (.op md ⟨cname, ()⟩ (some (.arrow σ₁ (.arrow σ₂ xty))))
      (.read md ⟨"x", ()⟩ (some σ₁))) (.read md ⟨"y", ()⟩ (some σ₂))]
    (.read md ⟨"x", ()⟩ (some σ₁))
    (hceval md _ md md md (some (.arrow σ₁ (.arrow σ₂ xty)))
      (.read md ⟨"x", ()⟩ (some σ₁)) (.read md ⟨"y", ()⟩ (some σ₂)))
    (by intro a ha
        simp only [List.mem_singleton] at ha
        subst ha
        simp [LExpr.CtorsIn, LExpr.getConsts])
    (by simp [LExpr.CtorsIn, LExpr.getConsts])
    (.cons t_ctor .nil) t_x
  have hxread : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
      (fvarVal.withArgs
        [(⟨"x", ()⟩, LMonoTy.substTyVars vt σ₁), (⟨"y", ()⟩, LMonoTy.substTyVars vt σ₂)]
        (.cons x (.cons y .nil)))
      vt .nil (.read md ⟨"x", ()⟩ (some σ₁)) σ₁ t_x = x := by
    rw [denote_fvar]
    exact IdentInterp.withArgs_cons_self fvarVal ⟨"x", ()⟩ (LMonoTy.substTyVars vt σ₁)
      [(⟨"y", ()⟩, LMonoTy.substTyVars vt σ₂)] x (.cons y .nil)
  have hyread : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
      (fvarVal.withArgs
        [(⟨"x", ()⟩, LMonoTy.substTyVars vt σ₁), (⟨"y", ()⟩, LMonoTy.substTyVars vt σ₂)]
        (.cons x (.cons y .nil)))
      vt .nil (.read md ⟨"y", ()⟩ (some σ₂)) σ₂ t_y = y := by
    rw [denote_fvar]
    show (fvarVal.withArgs
        [(⟨"x", ()⟩, LMonoTy.substTyVars vt σ₁), (⟨"y", ()⟩, LMonoTy.substTyVars vt σ₂)]
        (.cons x (.cons y .nil))) ⟨"y", ()⟩ (LMonoTy.substTyVars vt σ₂) = y
    rw [IdentInterp.withArgs_cons_of_ne (T := CoreLParams) _ _ _ _ _ hne_yx]
    exact IdentInterp.withArgs_cons_self fvarVal ⟨"y", ()⟩ (LMonoTy.substTyVars vt σ₂)
      [] y .nil
  have hctor_val : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
      (fvarVal.withArgs
        [(⟨"x", ()⟩, LMonoTy.substTyVars vt σ₁), (⟨"y", ()⟩, LMonoTy.substTyVars vt σ₂)]
        (.cons x (.cons y .nil)))
      vt .nil
      (.app md (.app md (.op md ⟨cname, ()⟩ (some (.arrow σ₁ (.arrow σ₂ xty))))
        (.read md ⟨"x", ()⟩ (some σ₁))) (.read md ⟨"y", ()⟩ (some σ₂))) xty t_ctor
      = I.opInterp cname (LMonoTy.substTyVars vt (.arrow σ₁ (.arrow σ₂ xty))) x y := by
    rw [denote_app .nil t_c1 t_y, denote_app .nil .op t_x, denote_op, hxread, hyread]
  have h' : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
      (fvarVal.withArgs
        [(⟨"x", ()⟩, LMonoTy.substTyVars vt σ₁), (⟨"y", ()⟩, LMonoTy.substTyVars vt σ₂)]
        (.cons x (.cons y .nil)))
      vt .nil (.read md ⟨"x", ()⟩ (some σ₁)) σ₁ t_x
      = I.opInterp fname (LMonoTy.substTyVars vt (.arrow xty σ₁))
          (LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
            (fvarVal.withArgs
              [(⟨"x", ()⟩, LMonoTy.substTyVars vt σ₁),
               (⟨"y", ()⟩, LMonoTy.substTyVars vt σ₂)]
              (.cons x (.cons y .nil)))
            vt .nil
            (.app md (.app md (.op md ⟨cname, ()⟩ (some (.arrow σ₁ (.arrow σ₂ xty))))
              (.read md ⟨"x", ()⟩ (some σ₁))) (.read md ⟨"y", ()⟩ (some σ₂)))
            xty t_ctor) := h
  rw [hxread, hctor_val] at h'
  exact h'.symm

/-! ## The select/update theory off Core's `update` entry axioms -/

/-- A read at the written key is the written value, under every consistent
    interpretation of a factory carrying Core's `update` entry (whose first
    axiom states exactly this; unfolded by the upstream `law_updateSelect`). -/
theorem interp_update_select_same {F : Lambda.Factory CoreLParams} (I : Interp F)
    (hget : F["update"]? = some mapUpdateFunc.func) (vt : TyVarVal)
    (kty vty : LMonoTy) :
    ∀ (m : SortDenote I.tcInterp
        (LMonoTy.substTyVars vt (.tcons "Map" [kty, vty])))
      (k : SortDenote I.tcInterp (LMonoTy.substTyVars vt kty))
      (v : SortDenote I.tcInterp (LMonoTy.substTyVars vt vty)),
      I.opInterp "select"
        (.tcons "arrow" [LMonoTy.substTyVars vt (.tcons "Map" [kty, vty]),
          .tcons "arrow" [LMonoTy.substTyVars vt kty, LMonoTy.substTyVars vt vty]])
        (I.opInterp "update"
          (.tcons "arrow" [LMonoTy.substTyVars vt (.tcons "Map" [kty, vty]),
            .tcons "arrow" [LMonoTy.substTyVars vt kty,
              .tcons "arrow" [LMonoTy.substTyVars vt vty,
                LMonoTy.substTyVars vt (.tcons "Map" [kty, vty])]]])
          m k v) k
        = v := by
  intro m k v
  have fvarVal := defaultFVar I
  have hmem : "update" ∈ F := FactoryG.getElem?_some_implies_mem hget
  have helem : F["update"]'hmem = mapUpdateFunc.func :=
    FactoryG.getElem?_some_getElem hget
  have hax0 : mapUpdateFunc.func.axioms[0]! ∈ (F["update"]'hmem).axioms := by
    rw [helem, getElem!_pos mapUpdateFunc.func.axioms 0 (by decide)]
    exact List.getElem_mem _
  have hsat := I.axiomsSatisfied "update" hmem _ hax0
  let vtm : TyVarVal := fun s =>
    if s = "k" then LMonoTy.substTyVars vt kty else LMonoTy.substTyVars vt vty
  have hlaw := Core.ContextualRewrite.law_updateSelect
    (tc := I.tcInterp) (op := I.opInterp) (vt := vtm)
    (fv := fvarVal) (fun hty => hsat vtm fvarVal hty) m k v
  exact hlaw

/-- A read at another key reads the map below the update, under every
    consistent interpretation of a factory carrying Core's `update` entry
    (its second axiom; unfolded by the upstream `law_updatePreserve`). -/
theorem interp_update_select_other {F : Lambda.Factory CoreLParams} (I : Interp F)
    (hget : F["update"]? = some mapUpdateFunc.func) (vt : TyVarVal)
    (kty vty : LMonoTy) :
    ∀ (m : SortDenote I.tcInterp
        (LMonoTy.substTyVars vt (.tcons "Map" [kty, vty])))
      (k z : SortDenote I.tcInterp (LMonoTy.substTyVars vt kty))
      (v : SortDenote I.tcInterp (LMonoTy.substTyVars vt vty)),
      z ≠ k →
      I.opInterp "select"
        (.tcons "arrow" [LMonoTy.substTyVars vt (.tcons "Map" [kty, vty]),
          .tcons "arrow" [LMonoTy.substTyVars vt kty, LMonoTy.substTyVars vt vty]])
        (I.opInterp "update"
          (.tcons "arrow" [LMonoTy.substTyVars vt (.tcons "Map" [kty, vty]),
            .tcons "arrow" [LMonoTy.substTyVars vt kty,
              .tcons "arrow" [LMonoTy.substTyVars vt vty,
                LMonoTy.substTyVars vt (.tcons "Map" [kty, vty])]]])
          m k v) z
        = I.opInterp "select"
            (.tcons "arrow" [LMonoTy.substTyVars vt (.tcons "Map" [kty, vty]),
              .tcons "arrow" [LMonoTy.substTyVars vt kty, LMonoTy.substTyVars vt vty]])
            m z := by
  intro m k z v hne
  have fvarVal := defaultFVar I
  have hmem : "update" ∈ F := FactoryG.getElem?_some_implies_mem hget
  have helem : F["update"]'hmem = mapUpdateFunc.func :=
    FactoryG.getElem?_some_getElem hget
  have hax1 : mapUpdateFunc.func.axioms[1]! ∈ (F["update"]'hmem).axioms := by
    rw [helem, getElem!_pos mapUpdateFunc.func.axioms 1 (by decide)]
    exact List.getElem_mem _
  have hsat := I.axiomsSatisfied "update" hmem _ hax1
  let vtm : TyVarVal := fun s =>
    if s = "k" then LMonoTy.substTyVars vt kty else LMonoTy.substTyVars vt vty
  have hlaw := Core.ContextualRewrite.law_updatePreserve
    (tc := I.tcInterp) (op := I.opInterp) (vt := vtm)
    (fv := fvarVal) (fun hty => hsat vtm fvarVal hty) m k z v hne
  exact hlaw

/-! ## The checked allocator entries, as literals

Transcribed from the checked program: the type checker fills every
operator annotation; `Bool.*` nodes carry Core's built-in metadata, every other
node the synthesized-heap location. All metadata values are parameters. -/

/-- The body of the checked `$__heap.Alloc.freshFor(a, t, r)`:
    `(!(r == Ref.null) && Ref.tag(r) == t) && !$__heap.Alloc.allocated(a, r)`. -/
def freshForBody (n₁ n₂ n₃ n₄ n₅ n₆ n₇ n₈ n₉ n₁₀ n₁₁ n₁₂ n₁₃ n₁₄ n₁₅ n₁₆ n₁₇ n₁₈ n₁₉ n₂₀ n₂₁ n₂₂
    n₂₃ : CoreExprMetadata) : LExprM CoreLParams :=
  .app n₁
    (.app n₂ (.op n₃ ⟨"Bool.And", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
      (.app n₄
        (.app n₅ (.op n₆ ⟨"Bool.And", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
          (.app n₇ (.op n₈ ⟨"Bool.Not", ()⟩ (some (.arrow .bool .bool)))
            (.eq n₉ (.read n₁₀ ⟨"r", ()⟩ (some refTy)) (.op n₁₁ ⟨"Ref.null", ()⟩ (some refTy)))))
        (.eq n₁₂
          (.app n₁₃ (.op n₁₄ ⟨"Ref.tag", ()⟩ (some (.arrow refTy tagTyP)))
            (.read n₁₅ ⟨"r", ()⟩ (some refTy)))
          (.read n₁₆ ⟨"t", ()⟩ (some tagTyP)))))
    (.app n₁₇ (.op n₁₈ ⟨"Bool.Not", ()⟩ (some (.arrow .bool .bool)))
      (.app n₁₉
        (.app n₂₀ (.op n₂₁ ⟨"$__heap.Alloc.allocated", ()⟩
          (some (.arrow allocTy (.arrow refTy .bool))))
          (.read n₂₂ ⟨"a", ()⟩ (some allocTy)))
        (.read n₂₃ ⟨"r", ()⟩ (some refTy))))

/-- The checked `$__heap.Alloc.freshFor` factory entry. -/
def freshForFn (n₁ n₂ n₃ n₄ n₅ n₆ n₇ n₈ n₉ n₁₀ n₁₁ n₁₂ n₁₃ n₁₄ n₁₅ n₁₆ n₁₇ n₁₈ n₁₉ n₂₀ n₂₁ n₂₂
    n₂₃ : CoreExprMetadata) : LFunc CoreLParams :=
  LFuncG.mk ⟨"$__heap.Alloc.freshFor", ()⟩ [] false false
    [(⟨"a", ()⟩, allocTy), (⟨"t", ()⟩, tagTyP), (⟨"r", ()⟩, refTy)] .bool
    (some (freshForBody n₁ n₂ n₃ n₄ n₅ n₆ n₇ n₈ n₉ n₁₀ n₁₁ n₁₂ n₁₃ n₁₄ n₁₅ n₁₆ n₁₇ n₁₈ n₁₉ n₂₀
      n₂₁ n₂₂ n₂₃))

/-- The body of the checked `$__heap.Alloc.mark(a, r)`:
    `$__heap.MkAlloc(update($__heapAlloc..members!(a), r, true))`. -/
def markBody (m₁ m₂ m₃ m₄ m₅ m₆ m₇ m₈ m₉ m₁₀ m₁₁ : CoreExprMetadata) :
    LExprM CoreLParams :=
  .app m₁ (.op m₂ ⟨"$__heap.MkAlloc", ()⟩ (some (.arrow mapRBTy allocTy)))
    (.app m₃
      (.app m₄
        (.app m₅ (.op m₆ ⟨"update", ()⟩
          (some (.arrow mapRBTy (.arrow refTy (.arrow .bool mapRBTy)))))
          (.app m₇ (.op m₈ ⟨"$__heapAlloc..members!", ()⟩ (some (.arrow allocTy mapRBTy)))
            (.read m₉ ⟨"a", ()⟩ (some allocTy))))
        (.read m₁₀ ⟨"r", ()⟩ (some refTy)))
      (.const m₁₁ (.boolConst true)))

/-- The checked `$__heap.Alloc.mark` factory entry. -/
def markFn (m₁ m₂ m₃ m₄ m₅ m₆ m₇ m₈ m₉ m₁₀ m₁₁ : CoreExprMetadata) : LFunc CoreLParams :=
  LFuncG.mk ⟨"$__heap.Alloc.mark", ()⟩ [] false false
    [(⟨"a", ()⟩, allocTy), (⟨"r", ()⟩, refTy)] allocTy
    (some (markBody m₁ m₂ m₃ m₄ m₅ m₆ m₇ m₈ m₉ m₁₀ m₁₁))

/-- The body of the checked `$__heap.Alloc.allocated(a, r)`:
    `!(r == Ref.null) && select($__heapAlloc..members!(a), r)`. -/
def allocatedFullBody (z₁ z₂ z₃ z₄ z₅ z₆ z₇ z₈ z₉ z₁₀ z₁₁ z₁₂ z₁₃ z₁₄ z₁₅ : CoreExprMetadata) :
    LExprM CoreLParams :=
  .app z₁
    (.app z₂ (.op z₃ ⟨"Bool.And", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
      (.app z₄ (.op z₅ ⟨"Bool.Not", ()⟩ (some (.arrow .bool .bool)))
        (.eq z₆ (.read z₇ ⟨"r", ()⟩ (some refTy)) (.op z₈ ⟨"Ref.null", ()⟩ (some refTy)))))
    (.app z₉
      (.app z₁₀ (.op z₁₁ ⟨"select", ()⟩ (some (.arrow mapRBTy (.arrow refTy .bool))))
        (.app z₁₂ (.op z₁₃ ⟨"$__heapAlloc..members!", ()⟩ (some (.arrow allocTy mapRBTy)))
          (.read z₁₄ ⟨"a", ()⟩ (some allocTy))))
      (.read z₁₅ ⟨"r", ()⟩ (some refTy)))

/-- The checked `$__heap.Alloc.allocated` factory entry (the full literal;
    `NullUnallocated`'s `allocAllocatedFn` pins the same entry with an
    existential table read). -/
def allocatedFullFn (z₁ z₂ z₃ z₄ z₅ z₆ z₇ z₈ z₉ z₁₀ z₁₁ z₁₂ z₁₃ z₁₄ z₁₅ : CoreExprMetadata) :
    LFunc CoreLParams :=
  LFuncG.mk ⟨"$__heap.Alloc.allocated", ()⟩ [] false false
    [(⟨"a", ()⟩, allocTy), (⟨"r", ()⟩, refTy)] .bool
    (some (allocatedFullBody z₁ z₂ z₃ z₄ z₅ z₆ z₇ z₈ z₉ z₁₀ z₁₁ z₁₂ z₁₃ z₁₄ z₁₅))

/-- The body of the checked `$__heap.markHeap(h, r)`:
    `$__heap.MkHeap($__heap.Alloc.mark(Heap..alloc!(h), r), Heap..rows!(h))`. -/
def markHeapBody (k₁ k₂ k₃ k₄ k₅ k₆ k₇ k₈ k₉ k₁₀ k₁₁ k₁₂ k₁₃ : CoreExprMetadata) :
    LExprM CoreLParams :=
  .app k₁
    (.app k₂ (.op k₃ ⟨"$__heap.MkHeap", ()⟩
      (some (.arrow allocTy (.arrow rowMapTy heapTy))))
      (.app k₄
        (.app k₅ (.op k₆ ⟨"$__heap.Alloc.mark", ()⟩
          (some (.arrow allocTy (.arrow refTy allocTy))))
          (.app k₇ (.op k₈ ⟨"Heap..alloc!", ()⟩ (some (.arrow heapTy allocTy)))
            (.read k₉ ⟨"h", ()⟩ (some heapTy))))
        (.read k₁₀ ⟨"r", ()⟩ (some refTy))))
    (.app k₁₁ (.op k₁₂ ⟨"Heap..rows!", ()⟩ (some (.arrow heapTy rowMapTy)))
      (.read k₁₃ ⟨"h", ()⟩ (some heapTy)))

/-- The checked `$__heap.markHeap` factory entry. -/
def markHeapFn (k₁ k₂ k₃ k₄ k₅ k₆ k₇ k₈ k₉ k₁₀ k₁₁ k₁₂ k₁₃ : CoreExprMetadata) :
    LFunc CoreLParams :=
  LFuncG.mk ⟨"$__heap.markHeap", ()⟩ [] false false
    [(⟨"h", ()⟩, heapTy), (⟨"r", ()⟩, refTy)] heapTy
    (some (markHeapBody k₁ k₂ k₃ k₄ k₅ k₆ k₇ k₈ k₉ k₁₀ k₁₁ k₁₂ k₁₃))

/-- A generic 3-ary wrapper entry `w(x : xty, y : xty, z : zty) : τ := g(s(x), s(y), z)`,
    the shape of the generated
    `Heap.allocatesExactly(h0, h1, r) :=
       $__heap.Alloc.allocatesExactly(Heap..alloc!(h0), Heap..alloc!(h1), r)`. -/
def wrap3Fn (wname gname sname : String) (xname yname zname : CoreIdent)
    (xty zty σ τ : LMonoTy) (u₁ u₂ u₃ u₄ u₅ u₆ u₇ u₈ u₉ u₁₀ u₁₁ : CoreExprMetadata) :
    LFunc CoreLParams :=
  LFuncG.mk ⟨wname, ()⟩ [] false false [(xname, xty), (yname, xty), (zname, zty)] τ
    (some (.app u₁
      (.app u₂
        (.app u₃ (.op u₄ ⟨gname, ()⟩ (some (.arrow σ (.arrow σ (.arrow zty τ)))))
          (.app u₅ (.op u₆ ⟨sname, ()⟩ (some (.arrow xty σ))) (.read u₇ xname (some xty))))
        (.app u₈ (.op u₉ ⟨sname, ()⟩ (some (.arrow xty σ))) (.read u₁₀ yname (some xty))))
      (.read u₁₁ zname (some zty))))

/-! ## Body pins of the checked allocator entries -/

/-- `$__heap.Alloc.freshFor` denotes the checked conjunction of non-nullity, the
    requested tag, and non-allocation (`Bool.*`, `Ref.tag`, `Ref.null` and
    `$__heap.Alloc.allocated` stay opaque; the equality nodes denote classical
    decisions). -/
theorem interp_freshFor {F : Lambda.Factory CoreLParams} (I : Interp F)
    {n₁ n₂ n₃ n₄ n₅ n₆ n₇ n₈ n₉ n₁₀ n₁₁ n₁₂ n₁₃ n₁₄ n₁₅ n₁₆ n₁₇ n₁₈ n₁₉ n₂₀ n₂₁ n₂₂
      n₂₃ : CoreExprMetadata}
    (hget : F["$__heap.Alloc.freshFor"]? = some (freshForFn n₁ n₂ n₃ n₄ n₅ n₆ n₇ n₈ n₉ n₁₀ n₁₁
      n₁₂ n₁₃ n₁₄ n₁₅ n₁₆ n₁₇ n₁₈ n₁₉ n₂₀ n₂₁ n₂₂ n₂₃))
    (vt : TyVarVal) :
    ∀ (a : SortDenote I.tcInterp (LMonoTy.substTyVars vt allocTy))
      (t : SortDenote I.tcInterp (LMonoTy.substTyVars vt tagTyP))
      (r : SortDenote I.tcInterp (LMonoTy.substTyVars vt refTy)),
      I.opInterp "$__heap.Alloc.freshFor"
        (LMonoTy.substTyVars vt (.arrow allocTy (.arrow tagTyP (.arrow refTy .bool)))) a t r
        = I.opInterp "Bool.And" (LMonoTy.substTyVars vt (.arrow .bool (.arrow .bool .bool)))
            (I.opInterp "Bool.And" (LMonoTy.substTyVars vt (.arrow .bool (.arrow .bool .bool)))
              (I.opInterp "Bool.Not" (LMonoTy.substTyVars vt (.arrow .bool .bool))
                (cdec (r = I.opInterp "Ref.null" (LMonoTy.substTyVars vt refTy))))
              (cdec (I.opInterp "Ref.tag" (LMonoTy.substTyVars vt (.arrow refTy tagTyP)) r = t)))
            (I.opInterp "Bool.Not" (LMonoTy.substTyVars vt (.arrow .bool .bool))
              (I.opInterp "$__heap.Alloc.allocated"
                (LMonoTy.substTyVars vt (.arrow allocTy (.arrow refTy .bool))) a r)) := by
  intro a t r
  have fvarVal := defaultFVar I
  have hne_ta : (⟨"t", ()⟩ : CoreIdent) ≠ ⟨"a", ()⟩ :=
    fun h => absurd (congrArg Identifier.name h) (by decide)
  have hne_ra : (⟨"r", ()⟩ : CoreIdent) ≠ ⟨"a", ()⟩ :=
    fun h => absurd (congrArg Identifier.name h) (by decide)
  have hne_rt : (⟨"r", ()⟩ : CoreIdent) ≠ ⟨"t", ()⟩ :=
    fun h => absurd (congrArg Identifier.name h) (by decide)
  -- Typings (Δ = []).
  have t_r10 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.read n₁₀ ⟨"r", ()⟩ (some refTy)) refTy := .read (fun _ hc => by simp at hc)
  have t_null : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.op n₁₁ ⟨"Ref.null", ()⟩ (some refTy)) refTy := .op
  have t_eq1 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.eq n₉ (.read n₁₀ ⟨"r", ()⟩ (some refTy)) (.op n₁₁ ⟨"Ref.null", ()⟩ (some refTy)))
      .bool := .eq t_r10 t_null
  have t_P : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.app n₇ (.op n₈ ⟨"Bool.Not", ()⟩ (some (.arrow .bool .bool)))
        (.eq n₉ (.read n₁₀ ⟨"r", ()⟩ (some refTy)) (.op n₁₁ ⟨"Ref.null", ()⟩ (some refTy))))
      .bool := .app .op t_eq1
  have t_r15 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.read n₁₅ ⟨"r", ()⟩ (some refTy)) refTy := .read (fun _ hc => by simp at hc)
  have t_tagr : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.app n₁₃ (.op n₁₄ ⟨"Ref.tag", ()⟩ (some (.arrow refTy tagTyP)))
        (.read n₁₅ ⟨"r", ()⟩ (some refTy))) tagTyP := .app .op t_r15
  have t_t16 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.read n₁₆ ⟨"t", ()⟩ (some tagTyP)) tagTyP := .read (fun _ hc => by simp at hc)
  have t_eq2 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.eq n₁₂
        (.app n₁₃ (.op n₁₄ ⟨"Ref.tag", ()⟩ (some (.arrow refTy tagTyP)))
          (.read n₁₅ ⟨"r", ()⟩ (some refTy)))
        (.read n₁₆ ⟨"t", ()⟩ (some tagTyP))) .bool := .eq t_tagr t_t16
  have t_X1 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.app n₅ (.op n₆ ⟨"Bool.And", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
        (.app n₇ (.op n₈ ⟨"Bool.Not", ()⟩ (some (.arrow .bool .bool)))
          (.eq n₉ (.read n₁₀ ⟨"r", ()⟩ (some refTy)) (.op n₁₁ ⟨"Ref.null", ()⟩ (some refTy)))))
      (.arrow .bool .bool) := .app .op t_P
  have t_X : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.app n₄
        (.app n₅ (.op n₆ ⟨"Bool.And", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
          (.app n₇ (.op n₈ ⟨"Bool.Not", ()⟩ (some (.arrow .bool .bool)))
            (.eq n₉ (.read n₁₀ ⟨"r", ()⟩ (some refTy)) (.op n₁₁ ⟨"Ref.null", ()⟩ (some refTy)))))
        (.eq n₁₂
          (.app n₁₃ (.op n₁₄ ⟨"Ref.tag", ()⟩ (some (.arrow refTy tagTyP)))
            (.read n₁₅ ⟨"r", ()⟩ (some refTy)))
          (.read n₁₆ ⟨"t", ()⟩ (some tagTyP)))) .bool := .app t_X1 t_eq2
  have t_a22 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.read n₂₂ ⟨"a", ()⟩ (some allocTy)) allocTy := .read (fun _ hc => by simp at hc)
  have t_r23 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.read n₂₃ ⟨"r", ()⟩ (some refTy)) refTy := .read (fun _ hc => by simp at hc)
  have t_al1 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.app n₂₀ (.op n₂₁ ⟨"$__heap.Alloc.allocated", ()⟩
        (some (.arrow allocTy (.arrow refTy .bool))))
        (.read n₂₂ ⟨"a", ()⟩ (some allocTy))) (.arrow refTy .bool) := .app .op t_a22
  have t_al2 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.app n₁₉
        (.app n₂₀ (.op n₂₁ ⟨"$__heap.Alloc.allocated", ()⟩
          (some (.arrow allocTy (.arrow refTy .bool))))
          (.read n₂₂ ⟨"a", ()⟩ (some allocTy)))
        (.read n₂₃ ⟨"r", ()⟩ (some refTy))) .bool := .app t_al1 t_r23
  have t_Y : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.app n₁₇ (.op n₁₈ ⟨"Bool.Not", ()⟩ (some (.arrow .bool .bool)))
        (.app n₁₉
          (.app n₂₀ (.op n₂₁ ⟨"$__heap.Alloc.allocated", ()⟩
            (some (.arrow allocTy (.arrow refTy .bool))))
            (.read n₂₂ ⟨"a", ()⟩ (some allocTy)))
          (.read n₂₃ ⟨"r", ()⟩ (some refTy)))) .bool := .app .op t_al2
  have t_and1 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.app n₂ (.op n₃ ⟨"Bool.And", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
        (.app n₄
          (.app n₅ (.op n₆ ⟨"Bool.And", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
            (.app n₇ (.op n₈ ⟨"Bool.Not", ()⟩ (some (.arrow .bool .bool)))
              (.eq n₉ (.read n₁₀ ⟨"r", ()⟩ (some refTy)) (.op n₁₁ ⟨"Ref.null", ()⟩ (some refTy)))))
          (.eq n₁₂
            (.app n₁₃ (.op n₁₄ ⟨"Ref.tag", ()⟩ (some (.arrow refTy tagTyP)))
              (.read n₁₅ ⟨"r", ()⟩ (some refTy)))
            (.read n₁₆ ⟨"t", ()⟩ (some tagTyP))))) (.arrow .bool .bool) := .app .op t_X
  have t_body : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (freshForBody n₁ n₂ n₃ n₄ n₅ n₆ n₇ n₈ n₉ n₁₀ n₁₁ n₁₂ n₁₃ n₁₄ n₁₅ n₁₆ n₁₇ n₁₈ n₁₉ n₂₀ n₂₁
        n₂₂ n₂₃) .bool := .app t_and1 t_Y
  -- The body-consistency instance at (a, t, r).
  have hmem : "$__heap.Alloc.freshFor" ∈ F := FactoryG.getElem?_some_implies_mem hget
  have helem : F["$__heap.Alloc.freshFor"]'hmem = freshForFn n₁ n₂ n₃ n₄ n₅ n₆ n₇ n₈ n₉ n₁₀ n₁₁
      n₁₂ n₁₃ n₁₄ n₁₅ n₁₆ n₁₇ n₁₈ n₁₉ n₂₀ n₂₁ n₂₂ n₂₃ :=
    FactoryG.getElem?_some_getElem hget
  have h_ic := I.interpConsistent.1 "$__heap.Alloc.freshFor" hmem _ (by rw [helem]; rfl)
  rw [helem] at h_ic
  unfold LFuncG.InterpConsistentBody at h_ic
  have h := h_ic vt fvarVal t_body (.cons a (.cons t (.cons r .nil)))
  have h' : I.opInterp "$__heap.Alloc.freshFor"
      (LMonoTy.substTyVars vt (.arrow allocTy (.arrow tagTyP (.arrow refTy .bool)))) a t r
      = LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
          (fvarVal.withArgs
            [(⟨"a", ()⟩, LMonoTy.substTyVars vt allocTy),
             (⟨"t", ()⟩, LMonoTy.substTyVars vt tagTyP),
             (⟨"r", ()⟩, LMonoTy.substTyVars vt refTy)]
            (.cons a (.cons t (.cons r .nil))))
          vt .nil
          (freshForBody n₁ n₂ n₃ n₄ n₅ n₆ n₇ n₈ n₉ n₁₀ n₁₁ n₁₂ n₁₃ n₁₄ n₁₅ n₁₆ n₁₇ n₁₈ n₁₉ n₂₀
            n₂₁ n₂₂ n₂₃)
          .bool t_body := h
  -- Argument reads.
  have hAr : (fvarVal.withArgs
      [(⟨"a", ()⟩, LMonoTy.substTyVars vt allocTy),
       (⟨"t", ()⟩, LMonoTy.substTyVars vt tagTyP),
       (⟨"r", ()⟩, LMonoTy.substTyVars vt refTy)]
      (.cons a (.cons t (.cons r .nil)))) ⟨"a", ()⟩ (LMonoTy.substTyVars vt allocTy) = a :=
    IdentInterp.withArgs_cons_self fvarVal ⟨"a", ()⟩ (LMonoTy.substTyVars vt allocTy)
      [(⟨"t", ()⟩, LMonoTy.substTyVars vt tagTyP),
       (⟨"r", ()⟩, LMonoTy.substTyVars vt refTy)] a (.cons t (.cons r .nil))
  have hTr : (fvarVal.withArgs
      [(⟨"a", ()⟩, LMonoTy.substTyVars vt allocTy),
       (⟨"t", ()⟩, LMonoTy.substTyVars vt tagTyP),
       (⟨"r", ()⟩, LMonoTy.substTyVars vt refTy)]
      (.cons a (.cons t (.cons r .nil)))) ⟨"t", ()⟩ (LMonoTy.substTyVars vt tagTyP) = t := by
    rw [IdentInterp.withArgs_cons_of_ne (T := CoreLParams) _ _ _ _ _ hne_ta]
    exact IdentInterp.withArgs_cons_self fvarVal ⟨"t", ()⟩ (LMonoTy.substTyVars vt tagTyP)
      [(⟨"r", ()⟩, LMonoTy.substTyVars vt refTy)] t (.cons r .nil)
  have hRr : (fvarVal.withArgs
      [(⟨"a", ()⟩, LMonoTy.substTyVars vt allocTy),
       (⟨"t", ()⟩, LMonoTy.substTyVars vt tagTyP),
       (⟨"r", ()⟩, LMonoTy.substTyVars vt refTy)]
      (.cons a (.cons t (.cons r .nil)))) ⟨"r", ()⟩ (LMonoTy.substTyVars vt refTy) = r := by
    rw [IdentInterp.withArgs_cons_of_ne (T := CoreLParams) _ _ _ _ _ hne_ra,
        IdentInterp.withArgs_cons_of_ne (T := CoreLParams) _ _ _ _ _ hne_rt]
    exact IdentInterp.withArgs_cons_self fvarVal ⟨"r", ()⟩ (LMonoTy.substTyVars vt refTy)
      [] r .nil
  rw [h']
  show LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp _ vt .nil _ .bool
      (t_and1.app t_Y) = _
  rw [denote_app .nil t_and1 t_Y, denote_app .nil .op t_X, denote_op,
      denote_app .nil t_X1 t_eq2, denote_app .nil .op t_P, denote_op,
      denote_app .nil .op t_eq1, denote_op,
      denote_eq_cdec .nil t_r10 t_null t_eq1, denote_fvar, denote_op, hRr,
      denote_eq_cdec .nil t_tagr t_t16 t_eq2, denote_app .nil .op t_r15, denote_op,
      denote_fvar, denote_fvar, hRr, hTr,
      denote_app .nil .op t_al2, denote_op,
      denote_app .nil t_al1 t_r23, denote_app .nil .op t_a22, denote_op,
      denote_fvar, denote_fvar, hAr, hRr]

/-- `$__heap.Alloc.mark` denotes the checked table write
    `$__heap.MkAlloc(update($__heapAlloc..members!(a), r, true))`. -/
theorem interp_mark {F : Lambda.Factory CoreLParams} (I : Interp F)
    {m₁ m₂ m₃ m₄ m₅ m₆ m₇ m₈ m₉ m₁₀ m₁₁ : CoreExprMetadata}
    (hget : F["$__heap.Alloc.mark"]? = some (markFn m₁ m₂ m₃ m₄ m₅ m₆ m₇ m₈ m₉ m₁₀ m₁₁))
    (vt : TyVarVal) :
    ∀ (a : SortDenote I.tcInterp (LMonoTy.substTyVars vt allocTy))
      (r : SortDenote I.tcInterp (LMonoTy.substTyVars vt refTy)),
      I.opInterp "$__heap.Alloc.mark"
        (LMonoTy.substTyVars vt (.arrow allocTy (.arrow refTy allocTy))) a r
        = I.opInterp "$__heap.MkAlloc" (LMonoTy.substTyVars vt (.arrow mapRBTy allocTy))
            (I.opInterp "update"
              (LMonoTy.substTyVars vt (.arrow mapRBTy (.arrow refTy (.arrow .bool mapRBTy))))
              (I.opInterp "$__heapAlloc..members!"
                (LMonoTy.substTyVars vt (.arrow allocTy mapRBTy)) a)
              r true) := by
  intro a r
  have fvarVal := defaultFVar I
  have hne_ra : (⟨"r", ()⟩ : CoreIdent) ≠ ⟨"a", ()⟩ :=
    fun h => absurd (congrArg Identifier.name h) (by decide)
  have t_a9 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.read m₉ ⟨"a", ()⟩ (some allocTy)) allocTy := .read (fun _ hc => by simp at hc)
  have t_r10 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.read m₁₀ ⟨"r", ()⟩ (some refTy)) refTy := .read (fun _ hc => by simp at hc)
  have t_true : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.const m₁₁ (.boolConst true)) .bool := .const rfl
  have t_mem : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.app m₇ (.op m₈ ⟨"$__heapAlloc..members!", ()⟩ (some (.arrow allocTy mapRBTy)))
        (.read m₉ ⟨"a", ()⟩ (some allocTy))) mapRBTy := .app .op t_a9
  have t_u1 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.app m₅ (.op m₆ ⟨"update", ()⟩
        (some (.arrow mapRBTy (.arrow refTy (.arrow .bool mapRBTy)))))
        (.app m₇ (.op m₈ ⟨"$__heapAlloc..members!", ()⟩ (some (.arrow allocTy mapRBTy)))
          (.read m₉ ⟨"a", ()⟩ (some allocTy))))
      (.arrow refTy (.arrow .bool mapRBTy)) := .app .op t_mem
  have t_u2 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.app m₄
        (.app m₅ (.op m₆ ⟨"update", ()⟩
          (some (.arrow mapRBTy (.arrow refTy (.arrow .bool mapRBTy)))))
          (.app m₇ (.op m₈ ⟨"$__heapAlloc..members!", ()⟩ (some (.arrow allocTy mapRBTy)))
            (.read m₉ ⟨"a", ()⟩ (some allocTy))))
        (.read m₁₀ ⟨"r", ()⟩ (some refTy))) (.arrow .bool mapRBTy) := .app t_u1 t_r10
  have t_u3 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.app m₃
        (.app m₄
          (.app m₅ (.op m₆ ⟨"update", ()⟩
            (some (.arrow mapRBTy (.arrow refTy (.arrow .bool mapRBTy)))))
            (.app m₇ (.op m₈ ⟨"$__heapAlloc..members!", ()⟩ (some (.arrow allocTy mapRBTy)))
              (.read m₉ ⟨"a", ()⟩ (some allocTy))))
          (.read m₁₀ ⟨"r", ()⟩ (some refTy)))
        (.const m₁₁ (.boolConst true))) mapRBTy := .app t_u2 t_true
  have t_body : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (markBody m₁ m₂ m₃ m₄ m₅ m₆ m₇ m₈ m₉ m₁₀ m₁₁) allocTy := .app .op t_u3
  have hmem : "$__heap.Alloc.mark" ∈ F := FactoryG.getElem?_some_implies_mem hget
  have helem : F["$__heap.Alloc.mark"]'hmem = markFn m₁ m₂ m₃ m₄ m₅ m₆ m₇ m₈ m₉ m₁₀ m₁₁ :=
    FactoryG.getElem?_some_getElem hget
  have h_ic := I.interpConsistent.1 "$__heap.Alloc.mark" hmem _ (by rw [helem]; rfl)
  rw [helem] at h_ic
  unfold LFuncG.InterpConsistentBody at h_ic
  have h := h_ic vt fvarVal t_body (.cons a (.cons r .nil))
  have h' : I.opInterp "$__heap.Alloc.mark"
      (LMonoTy.substTyVars vt (.arrow allocTy (.arrow refTy allocTy))) a r
      = LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
          (fvarVal.withArgs
            [(⟨"a", ()⟩, LMonoTy.substTyVars vt allocTy),
             (⟨"r", ()⟩, LMonoTy.substTyVars vt refTy)]
            (.cons a (.cons r .nil)))
          vt .nil (markBody m₁ m₂ m₃ m₄ m₅ m₆ m₇ m₈ m₉ m₁₀ m₁₁) allocTy t_body := h
  have hAr : (fvarVal.withArgs
      [(⟨"a", ()⟩, LMonoTy.substTyVars vt allocTy),
       (⟨"r", ()⟩, LMonoTy.substTyVars vt refTy)]
      (.cons a (.cons r .nil))) ⟨"a", ()⟩ (LMonoTy.substTyVars vt allocTy) = a :=
    IdentInterp.withArgs_cons_self fvarVal ⟨"a", ()⟩ (LMonoTy.substTyVars vt allocTy)
      [(⟨"r", ()⟩, LMonoTy.substTyVars vt refTy)] a (.cons r .nil)
  have hRr : (fvarVal.withArgs
      [(⟨"a", ()⟩, LMonoTy.substTyVars vt allocTy),
       (⟨"r", ()⟩, LMonoTy.substTyVars vt refTy)]
      (.cons a (.cons r .nil))) ⟨"r", ()⟩ (LMonoTy.substTyVars vt refTy) = r := by
    rw [IdentInterp.withArgs_cons_of_ne (T := CoreLParams) _ _ _ _ _ hne_ra]
    exact IdentInterp.withArgs_cons_self fvarVal ⟨"r", ()⟩ (LMonoTy.substTyVars vt refTy)
      [] r .nil
  have hTrue : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
      (fvarVal.withArgs
        [(⟨"a", ()⟩, LMonoTy.substTyVars vt allocTy),
         (⟨"r", ()⟩, LMonoTy.substTyVars vt refTy)]
        (.cons a (.cons r .nil)))
      vt .nil (.const m₁₁ (.boolConst true)) .bool t_true = true :=
    denote_boolConst _ _ _ _ _ t_true
  rw [h']
  show LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp _ vt .nil _ allocTy
      (LExpr.HasTypeA.app .op t_u3) = _
  rw [denote_app .nil .op t_u3, denote_op,
      denote_app .nil t_u2 t_true, denote_app .nil t_u1 t_r10, denote_app .nil .op t_mem,
      denote_op, denote_app .nil .op t_a9, denote_op,
      hTrue, denote_fvar, denote_fvar, hAr, hRr]

/-- `$__heap.Alloc.allocated` denotes the checked
    `!(r == Ref.null) && select($__heapAlloc..members!(a), r)`. -/
theorem interp_allocatedFull {F : Lambda.Factory CoreLParams} (I : Interp F)
    {z₁ z₂ z₃ z₄ z₅ z₆ z₇ z₈ z₉ z₁₀ z₁₁ z₁₂ z₁₃ z₁₄ z₁₅ : CoreExprMetadata}
    (hget : F["$__heap.Alloc.allocated"]?
      = some (allocatedFullFn z₁ z₂ z₃ z₄ z₅ z₆ z₇ z₈ z₉ z₁₀ z₁₁ z₁₂ z₁₃ z₁₄ z₁₅))
    (vt : TyVarVal) :
    ∀ (a : SortDenote I.tcInterp (LMonoTy.substTyVars vt allocTy))
      (r : SortDenote I.tcInterp (LMonoTy.substTyVars vt refTy)),
      I.opInterp "$__heap.Alloc.allocated"
        (LMonoTy.substTyVars vt (.arrow allocTy (.arrow refTy .bool))) a r
        = I.opInterp "Bool.And" (LMonoTy.substTyVars vt (.arrow .bool (.arrow .bool .bool)))
            (I.opInterp "Bool.Not" (LMonoTy.substTyVars vt (.arrow .bool .bool))
              (cdec (r = I.opInterp "Ref.null" (LMonoTy.substTyVars vt refTy))))
            (I.opInterp "select" (LMonoTy.substTyVars vt (.arrow mapRBTy (.arrow refTy .bool)))
              (I.opInterp "$__heapAlloc..members!"
                (LMonoTy.substTyVars vt (.arrow allocTy mapRBTy)) a)
              r) := by
  intro a r
  have fvarVal := defaultFVar I
  have hne_ra : (⟨"r", ()⟩ : CoreIdent) ≠ ⟨"a", ()⟩ :=
    fun h => absurd (congrArg Identifier.name h) (by decide)
  have t_r7 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.read z₇ ⟨"r", ()⟩ (some refTy)) refTy := .read (fun _ hc => by simp at hc)
  have t_null : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.op z₈ ⟨"Ref.null", ()⟩ (some refTy)) refTy := .op
  have t_eq : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.eq z₆ (.read z₇ ⟨"r", ()⟩ (some refTy)) (.op z₈ ⟨"Ref.null", ()⟩ (some refTy)))
      .bool := .eq t_r7 t_null
  have t_P : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.app z₄ (.op z₅ ⟨"Bool.Not", ()⟩ (some (.arrow .bool .bool)))
        (.eq z₆ (.read z₇ ⟨"r", ()⟩ (some refTy)) (.op z₈ ⟨"Ref.null", ()⟩ (some refTy))))
      .bool := .app .op t_eq
  have t_a14 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.read z₁₄ ⟨"a", ()⟩ (some allocTy)) allocTy := .read (fun _ hc => by simp at hc)
  have t_r15 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.read z₁₅ ⟨"r", ()⟩ (some refTy)) refTy := .read (fun _ hc => by simp at hc)
  have t_mem : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.app z₁₂ (.op z₁₃ ⟨"$__heapAlloc..members!", ()⟩ (some (.arrow allocTy mapRBTy)))
        (.read z₁₄ ⟨"a", ()⟩ (some allocTy))) mapRBTy := .app .op t_a14
  have t_s1 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.app z₁₀ (.op z₁₁ ⟨"select", ()⟩ (some (.arrow mapRBTy (.arrow refTy .bool))))
        (.app z₁₂ (.op z₁₃ ⟨"$__heapAlloc..members!", ()⟩ (some (.arrow allocTy mapRBTy)))
          (.read z₁₄ ⟨"a", ()⟩ (some allocTy)))) (.arrow refTy .bool) := .app .op t_mem
  have t_Y : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.app z₉
        (.app z₁₀ (.op z₁₁ ⟨"select", ()⟩ (some (.arrow mapRBTy (.arrow refTy .bool))))
          (.app z₁₂ (.op z₁₃ ⟨"$__heapAlloc..members!", ()⟩ (some (.arrow allocTy mapRBTy)))
            (.read z₁₄ ⟨"a", ()⟩ (some allocTy))))
        (.read z₁₅ ⟨"r", ()⟩ (some refTy))) .bool := .app t_s1 t_r15
  have t_and1 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.app z₂ (.op z₃ ⟨"Bool.And", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
        (.app z₄ (.op z₅ ⟨"Bool.Not", ()⟩ (some (.arrow .bool .bool)))
          (.eq z₆ (.read z₇ ⟨"r", ()⟩ (some refTy)) (.op z₈ ⟨"Ref.null", ()⟩ (some refTy)))))
      (.arrow .bool .bool) := .app .op t_P
  have t_body : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (allocatedFullBody z₁ z₂ z₃ z₄ z₅ z₆ z₇ z₈ z₉ z₁₀ z₁₁ z₁₂ z₁₃ z₁₄ z₁₅) .bool :=
    .app t_and1 t_Y
  have hmem : "$__heap.Alloc.allocated" ∈ F := FactoryG.getElem?_some_implies_mem hget
  have helem : F["$__heap.Alloc.allocated"]'hmem
      = allocatedFullFn z₁ z₂ z₃ z₄ z₅ z₆ z₇ z₈ z₉ z₁₀ z₁₁ z₁₂ z₁₃ z₁₄ z₁₅ :=
    FactoryG.getElem?_some_getElem hget
  have h_ic := I.interpConsistent.1 "$__heap.Alloc.allocated" hmem _ (by rw [helem]; rfl)
  rw [helem] at h_ic
  unfold LFuncG.InterpConsistentBody at h_ic
  have h := h_ic vt fvarVal t_body (.cons a (.cons r .nil))
  have h' : I.opInterp "$__heap.Alloc.allocated"
      (LMonoTy.substTyVars vt (.arrow allocTy (.arrow refTy .bool))) a r
      = LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
          (fvarVal.withArgs
            [(⟨"a", ()⟩, LMonoTy.substTyVars vt allocTy),
             (⟨"r", ()⟩, LMonoTy.substTyVars vt refTy)]
            (.cons a (.cons r .nil)))
          vt .nil (allocatedFullBody z₁ z₂ z₃ z₄ z₅ z₆ z₇ z₈ z₉ z₁₀ z₁₁ z₁₂ z₁₃ z₁₄ z₁₅)
          .bool t_body := h
  have hAr : (fvarVal.withArgs
      [(⟨"a", ()⟩, LMonoTy.substTyVars vt allocTy),
       (⟨"r", ()⟩, LMonoTy.substTyVars vt refTy)]
      (.cons a (.cons r .nil))) ⟨"a", ()⟩ (LMonoTy.substTyVars vt allocTy) = a :=
    IdentInterp.withArgs_cons_self fvarVal ⟨"a", ()⟩ (LMonoTy.substTyVars vt allocTy)
      [(⟨"r", ()⟩, LMonoTy.substTyVars vt refTy)] a (.cons r .nil)
  have hRr : (fvarVal.withArgs
      [(⟨"a", ()⟩, LMonoTy.substTyVars vt allocTy),
       (⟨"r", ()⟩, LMonoTy.substTyVars vt refTy)]
      (.cons a (.cons r .nil))) ⟨"r", ()⟩ (LMonoTy.substTyVars vt refTy) = r := by
    rw [IdentInterp.withArgs_cons_of_ne (T := CoreLParams) _ _ _ _ _ hne_ra]
    exact IdentInterp.withArgs_cons_self fvarVal ⟨"r", ()⟩ (LMonoTy.substTyVars vt refTy)
      [] r .nil
  rw [h']
  show LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp _ vt .nil _ .bool
      (t_and1.app t_Y) = _
  rw [denote_app .nil t_and1 t_Y, denote_app .nil .op t_P, denote_op,
      denote_app .nil .op t_eq, denote_op,
      denote_eq_cdec .nil t_r7 t_null t_eq, denote_fvar, denote_op, hRr,
      denote_app .nil t_s1 t_r15, denote_app .nil .op t_mem, denote_op,
      denote_app .nil .op t_a14, denote_op,
      denote_fvar, denote_fvar, hAr, hRr]

/-- `$__heap.markHeap` denotes the checked
    `$__heap.MkHeap($__heap.Alloc.mark(Heap..alloc!(h), r), Heap..rows!(h))`. -/
theorem interp_markHeap {F : Lambda.Factory CoreLParams} (I : Interp F)
    {k₁ k₂ k₃ k₄ k₅ k₆ k₇ k₈ k₉ k₁₀ k₁₁ k₁₂ k₁₃ : CoreExprMetadata}
    (hget : F["$__heap.markHeap"]?
      = some (markHeapFn k₁ k₂ k₃ k₄ k₅ k₆ k₇ k₈ k₉ k₁₀ k₁₁ k₁₂ k₁₃))
    (vt : TyVarVal) :
    ∀ (h : SortDenote I.tcInterp (LMonoTy.substTyVars vt heapTy))
      (r : SortDenote I.tcInterp (LMonoTy.substTyVars vt refTy)),
      I.opInterp "$__heap.markHeap"
        (LMonoTy.substTyVars vt (.arrow heapTy (.arrow refTy heapTy))) h r
        = I.opInterp "$__heap.MkHeap"
            (LMonoTy.substTyVars vt (.arrow allocTy (.arrow rowMapTy heapTy)))
            (I.opInterp "$__heap.Alloc.mark"
              (LMonoTy.substTyVars vt (.arrow allocTy (.arrow refTy allocTy)))
              (I.opInterp "Heap..alloc!" (LMonoTy.substTyVars vt (.arrow heapTy allocTy)) h)
              r)
            (I.opInterp "Heap..rows!" (LMonoTy.substTyVars vt (.arrow heapTy rowMapTy)) h) := by
  intro h r
  have fvarVal := defaultFVar I
  have hne_rh : (⟨"r", ()⟩ : CoreIdent) ≠ ⟨"h", ()⟩ :=
    fun hc => absurd (congrArg Identifier.name hc) (by decide)
  have t_h9 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.read k₉ ⟨"h", ()⟩ (some heapTy)) heapTy := .read (fun _ hc => by simp at hc)
  have t_r10 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.read k₁₀ ⟨"r", ()⟩ (some refTy)) refTy := .read (fun _ hc => by simp at hc)
  have t_h13 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.read k₁₃ ⟨"h", ()⟩ (some heapTy)) heapTy := .read (fun _ hc => by simp at hc)
  have t_al : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.app k₇ (.op k₈ ⟨"Heap..alloc!", ()⟩ (some (.arrow heapTy allocTy)))
        (.read k₉ ⟨"h", ()⟩ (some heapTy))) allocTy := .app .op t_h9
  have t_mk1 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.app k₅ (.op k₆ ⟨"$__heap.Alloc.mark", ()⟩
        (some (.arrow allocTy (.arrow refTy allocTy))))
        (.app k₇ (.op k₈ ⟨"Heap..alloc!", ()⟩ (some (.arrow heapTy allocTy)))
          (.read k₉ ⟨"h", ()⟩ (some heapTy)))) (.arrow refTy allocTy) := .app .op t_al
  have t_mk2 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.app k₄
        (.app k₅ (.op k₆ ⟨"$__heap.Alloc.mark", ()⟩
          (some (.arrow allocTy (.arrow refTy allocTy))))
          (.app k₇ (.op k₈ ⟨"Heap..alloc!", ()⟩ (some (.arrow heapTy allocTy)))
            (.read k₉ ⟨"h", ()⟩ (some heapTy))))
        (.read k₁₀ ⟨"r", ()⟩ (some refTy))) allocTy := .app t_mk1 t_r10
  have t_mh1 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.app k₂ (.op k₃ ⟨"$__heap.MkHeap", ()⟩
        (some (.arrow allocTy (.arrow rowMapTy heapTy))))
        (.app k₄
          (.app k₅ (.op k₆ ⟨"$__heap.Alloc.mark", ()⟩
            (some (.arrow allocTy (.arrow refTy allocTy))))
            (.app k₇ (.op k₈ ⟨"Heap..alloc!", ()⟩ (some (.arrow heapTy allocTy)))
              (.read k₉ ⟨"h", ()⟩ (some heapTy))))
          (.read k₁₀ ⟨"r", ()⟩ (some refTy)))) (.arrow rowMapTy heapTy) := .app .op t_mk2
  have t_rows : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.app k₁₁ (.op k₁₂ ⟨"Heap..rows!", ()⟩ (some (.arrow heapTy rowMapTy)))
        (.read k₁₃ ⟨"h", ()⟩ (some heapTy))) rowMapTy := .app .op t_h13
  have t_body : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (markHeapBody k₁ k₂ k₃ k₄ k₅ k₆ k₇ k₈ k₉ k₁₀ k₁₁ k₁₂ k₁₃) heapTy := .app t_mh1 t_rows
  have hmem : "$__heap.markHeap" ∈ F := FactoryG.getElem?_some_implies_mem hget
  have helem : F["$__heap.markHeap"]'hmem
      = markHeapFn k₁ k₂ k₃ k₄ k₅ k₆ k₇ k₈ k₉ k₁₀ k₁₁ k₁₂ k₁₃ :=
    FactoryG.getElem?_some_getElem hget
  have h_ic := I.interpConsistent.1 "$__heap.markHeap" hmem _ (by rw [helem]; rfl)
  rw [helem] at h_ic
  unfold LFuncG.InterpConsistentBody at h_ic
  have hh := h_ic vt fvarVal t_body (.cons h (.cons r .nil))
  have h' : I.opInterp "$__heap.markHeap"
      (LMonoTy.substTyVars vt (.arrow heapTy (.arrow refTy heapTy))) h r
      = LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
          (fvarVal.withArgs
            [(⟨"h", ()⟩, LMonoTy.substTyVars vt heapTy),
             (⟨"r", ()⟩, LMonoTy.substTyVars vt refTy)]
            (.cons h (.cons r .nil)))
          vt .nil (markHeapBody k₁ k₂ k₃ k₄ k₅ k₆ k₇ k₈ k₉ k₁₀ k₁₁ k₁₂ k₁₃) heapTy t_body := hh
  have hHr : (fvarVal.withArgs
      [(⟨"h", ()⟩, LMonoTy.substTyVars vt heapTy),
       (⟨"r", ()⟩, LMonoTy.substTyVars vt refTy)]
      (.cons h (.cons r .nil))) ⟨"h", ()⟩ (LMonoTy.substTyVars vt heapTy) = h :=
    IdentInterp.withArgs_cons_self fvarVal ⟨"h", ()⟩ (LMonoTy.substTyVars vt heapTy)
      [(⟨"r", ()⟩, LMonoTy.substTyVars vt refTy)] h (.cons r .nil)
  have hRr : (fvarVal.withArgs
      [(⟨"h", ()⟩, LMonoTy.substTyVars vt heapTy),
       (⟨"r", ()⟩, LMonoTy.substTyVars vt refTy)]
      (.cons h (.cons r .nil))) ⟨"r", ()⟩ (LMonoTy.substTyVars vt refTy) = r := by
    rw [IdentInterp.withArgs_cons_of_ne (T := CoreLParams) _ _ _ _ _ hne_rh]
    exact IdentInterp.withArgs_cons_self fvarVal ⟨"r", ()⟩ (LMonoTy.substTyVars vt refTy)
      [] r .nil
  rw [h']
  show LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp _ vt .nil _ heapTy
      (t_mh1.app t_rows) = _
  rw [denote_app .nil t_mh1 t_rows, denote_app .nil .op t_mk2, denote_op,
      denote_app .nil t_mk1 t_r10, denote_app .nil .op t_al, denote_op,
      denote_app .nil .op t_h9, denote_op,
      denote_app .nil .op t_h13, denote_op,
      denote_fvar, denote_fvar, denote_fvar, hHr, hRr]

/-- A 3-ary wrapper `w(x, y, z) := g(s(x), s(y), z)` denotes the composition. -/
theorem interp_wrap3 {F : Lambda.Factory CoreLParams} (I : Interp F)
    {wname gname sname : String} {xname yname zname : CoreIdent} {xty zty σ τ : LMonoTy}
    {u₁ u₂ u₃ u₄ u₅ u₆ u₇ u₈ u₉ u₁₀ u₁₁ : CoreExprMetadata}
    (hne_yx : yname ≠ xname) (hne_zx : zname ≠ xname) (hne_zy : zname ≠ yname)
    (hget : F[wname]? = some (wrap3Fn wname gname sname xname yname zname xty zty σ τ
      u₁ u₂ u₃ u₄ u₅ u₆ u₇ u₈ u₉ u₁₀ u₁₁))
    (vt : TyVarVal) :
    ∀ (x y : SortDenote I.tcInterp (LMonoTy.substTyVars vt xty))
      (z : SortDenote I.tcInterp (LMonoTy.substTyVars vt zty)),
      I.opInterp wname (LMonoTy.substTyVars vt (.arrow xty (.arrow xty (.arrow zty τ)))) x y z
        = I.opInterp gname (LMonoTy.substTyVars vt (.arrow σ (.arrow σ (.arrow zty τ))))
            (I.opInterp sname (LMonoTy.substTyVars vt (.arrow xty σ)) x)
            (I.opInterp sname (LMonoTy.substTyVars vt (.arrow xty σ)) y)
            z := by
  intro x y z
  have fvarVal := defaultFVar I
  have t_x : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [] (.read u₇ xname
      (some xty)) xty := .read (fun _ hc => by simp at hc)
  have t_y : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [] (.read u₁₀ yname
      (some xty)) xty := .read (fun _ hc => by simp at hc)
  have t_z : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) [] (.read u₁₁ zname
      (some zty)) zty := .read (fun _ hc => by simp at hc)
  have t_sx : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.app u₅ (.op u₆ ⟨sname, ()⟩ (some (.arrow xty σ))) (.read u₇ xname (some xty))) σ :=
    .app .op t_x
  have t_sy : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.app u₈ (.op u₉ ⟨sname, ()⟩ (some (.arrow xty σ))) (.read u₁₀ yname (some xty))) σ :=
    .app .op t_y
  have t_g1 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.app u₃ (.op u₄ ⟨gname, ()⟩ (some (.arrow σ (.arrow σ (.arrow zty τ)))))
        (.app u₅ (.op u₆ ⟨sname, ()⟩ (some (.arrow xty σ))) (.read u₇ xname (some xty))))
      (.arrow σ (.arrow zty τ)) := .app .op t_sx
  have t_g2 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.app u₂
        (.app u₃ (.op u₄ ⟨gname, ()⟩ (some (.arrow σ (.arrow σ (.arrow zty τ)))))
          (.app u₅ (.op u₆ ⟨sname, ()⟩ (some (.arrow xty σ))) (.read u₇ xname (some xty))))
        (.app u₈ (.op u₉ ⟨sname, ()⟩ (some (.arrow xty σ))) (.read u₁₀ yname (some xty))))
      (.arrow zty τ) := .app t_g1 t_sy
  have t_body : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.app u₁
        (.app u₂
          (.app u₃ (.op u₄ ⟨gname, ()⟩ (some (.arrow σ (.arrow σ (.arrow zty τ)))))
            (.app u₅ (.op u₆ ⟨sname, ()⟩ (some (.arrow xty σ))) (.read u₇ xname (some xty))))
          (.app u₈ (.op u₉ ⟨sname, ()⟩ (some (.arrow xty σ))) (.read u₁₀ yname (some xty))))
        (.read u₁₁ zname (some zty))) τ := .app t_g2 t_z
  have hw_mem : wname ∈ F := FactoryG.getElem?_some_implies_mem hget
  have hw_elem : F[wname]'hw_mem = wrap3Fn wname gname sname xname yname zname xty zty σ τ
      u₁ u₂ u₃ u₄ u₅ u₆ u₇ u₈ u₉ u₁₀ u₁₁ :=
    FactoryG.getElem?_some_getElem hget
  have h_ic := I.interpConsistent.1 wname hw_mem _ (by rw [hw_elem]; rfl)
  rw [hw_elem] at h_ic
  unfold LFuncG.InterpConsistentBody at h_ic
  have h := h_ic vt fvarVal t_body (.cons x (.cons y (.cons z .nil)))
  have h' : I.opInterp wname
      (LMonoTy.substTyVars vt (.arrow xty (.arrow xty (.arrow zty τ)))) x y z
      = LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
          (fvarVal.withArgs
            [(xname, LMonoTy.substTyVars vt xty), (yname, LMonoTy.substTyVars vt xty),
             (zname, LMonoTy.substTyVars vt zty)]
            (.cons x (.cons y (.cons z .nil))))
          vt .nil
          (.app u₁
            (.app u₂
              (.app u₃ (.op u₄ ⟨gname, ()⟩ (some (.arrow σ (.arrow σ (.arrow zty τ)))))
                (.app u₅ (.op u₆ ⟨sname, ()⟩ (some (.arrow xty σ))) (.read u₇ xname (some xty))))
              (.app u₈ (.op u₉ ⟨sname, ()⟩ (some (.arrow xty σ)))
                (.read u₁₀ yname (some xty))))
            (.read u₁₁ zname (some zty)))
          τ t_body := h
  have hXr : (fvarVal.withArgs
      [(xname, LMonoTy.substTyVars vt xty), (yname, LMonoTy.substTyVars vt xty),
       (zname, LMonoTy.substTyVars vt zty)]
      (.cons x (.cons y (.cons z .nil)))) xname (LMonoTy.substTyVars vt xty) = x :=
    IdentInterp.withArgs_cons_self fvarVal xname (LMonoTy.substTyVars vt xty)
      [(yname, LMonoTy.substTyVars vt xty), (zname, LMonoTy.substTyVars vt zty)] x
      (.cons y (.cons z .nil))
  have hYr : (fvarVal.withArgs
      [(xname, LMonoTy.substTyVars vt xty), (yname, LMonoTy.substTyVars vt xty),
       (zname, LMonoTy.substTyVars vt zty)]
      (.cons x (.cons y (.cons z .nil)))) yname (LMonoTy.substTyVars vt xty) = y := by
    rw [IdentInterp.withArgs_cons_of_ne (T := CoreLParams) _ _ _ _ _ hne_yx]
    exact IdentInterp.withArgs_cons_self fvarVal yname (LMonoTy.substTyVars vt xty)
      [(zname, LMonoTy.substTyVars vt zty)] y (.cons z .nil)
  have hZr : (fvarVal.withArgs
      [(xname, LMonoTy.substTyVars vt xty), (yname, LMonoTy.substTyVars vt xty),
       (zname, LMonoTy.substTyVars vt zty)]
      (.cons x (.cons y (.cons z .nil)))) zname (LMonoTy.substTyVars vt zty) = z := by
    rw [IdentInterp.withArgs_cons_of_ne (T := CoreLParams) _ _ _ _ _ hne_zx,
        IdentInterp.withArgs_cons_of_ne (T := CoreLParams) _ _ _ _ _ hne_zy]
    exact IdentInterp.withArgs_cons_self fvarVal zname (LMonoTy.substTyVars vt zty)
      [] z .nil
  rw [h', denote_app .nil t_g2 t_z, denote_app .nil t_g1 t_sy, denote_app .nil .op t_sx,
      denote_op, denote_app .nil .op t_x, denote_op, denote_app .nil .op t_y, denote_op,
      denote_fvar, denote_fvar, denote_fvar, hXr, hYr, hZr]

end Core.Heap.Proofs.DirectLaws
