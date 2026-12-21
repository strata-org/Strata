/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import all Strata.DL.Lambda.Denote.LExprDenote
import all Strata.DL.Lambda.Denote.LExprDenoteProps
import all Strata.DL.Lambda.Denote.LExprDenoteSubst
import all Strata.DL.Lambda.FactoryProps
import all Strata.DL.Lambda.Factory
import all Strata.DL.Lambda.IntBoolFactory
import Strata.Languages.Core.Identifiers

/-! # Direct heap laws: shared interpretation pins

The generated heap vocabulary, pinned as literal factory entries, and the
interpretation facts the law proofs share: `Locs.mem` denotes the `Locs..bits!`
projection, the destructor's evaluator forces `bits!(mkFootprint f) = f`,
`Bool.Not` denotes Boolean negation, and the two wrapper shapes the heap block
uses (`w(x) := g(s(x))` and `w(x,y) := g(s(x),y)`) denote the matching
compositions. Each pin is conditioned on a factory-lookup hypothesis, so the
lemmas apply to every prefix factory once layer 2 establishes the lookups.

Everything is metadata-agnostic: the literal entries take every expression
metadata value as a parameter (the semantics never reads it). -/

namespace Core.Heap.Proofs.DirectLaws

open Lambda

/- NOTE: `Lambda.Valid`, `Lambda.Interp` and the denotation machinery are not
`public` in `Strata.DL.Lambda.Denote.LExprDenote`, so the declarations below are
module-private as well; consumers use `import all`. These modules deliberately
add no `public` markers to the upstream chain. -/

/-! ## Ground types of the generated heap signature -/

/-- The generated `Locs` sort. -/
abbrev locsTy : LMonoTy := .tcons "Locs" []
/-- The generated `Ref` sort. -/
abbrev refTy : LMonoTy := .tcons "Ref" []
/-- The generated `FieldId` sort. -/
abbrev fieldIdTy : LMonoTy := .tcons "FieldId" []
/-- The generated `Heap` sort (schema storage datatype). -/
abbrev heapTy : LMonoTy := .tcons "Heap" []
/-- The generated allocation-table sort. -/
abbrev allocTy : LMonoTy := .tcons "$__heapAlloc" []
/-- The footprint-characteristic-function type `Ref → FieldId → bool`: the single
    field of the `Locs` datatype (`Locs` stays arrow-typed under the Map-tables
    conversion). -/
abbrev bitsTy : LMonoTy := .arrow refTy (.arrow fieldIdTy .bool)
/-- The trigger-group sort used by translated quantifier triggers. -/
abbrev tgTy : LMonoTy := .tcons "TriggerGroup" []
/-- The triggers sort used by translated quantifier triggers. -/
abbrev trsTy : LMonoTy := .tcons "Triggers" []

/-! ## The generated `Locs.mem` and `Locs.none`, as literals -/

/-- The body of the generated `Locs.mem`: `Locs..bits!(L)(o)(k)`. -/
def memBody (m₁ m₂ m₃ m₄ m₅ m₆ m₇ : CoreExprMetadata) : LExprM CoreLParams :=
  .app m₁
    (.app m₂
      (.app m₃
        (.op m₄ ⟨"Locs..bits!", ()⟩ (some (.arrow locsTy bitsTy)))
        (.read m₅ ⟨"L", ()⟩ (some locsTy)))
      (.read m₆ ⟨"o", ()⟩ (some refTy)))
    (.read m₇ ⟨"k", ()⟩ (some fieldIdTy))

/-- The generated `Locs.mem` factory entry:
    `function Locs.mem(L : Locs, o : Ref, k : FieldId) : bool := Locs..bits!(L)(o)(k)`. -/
def memFn (m₁ m₂ m₃ m₄ m₅ m₆ m₇ : CoreExprMetadata) : LFunc CoreLParams :=
  LFuncG.mk ⟨"Locs.mem", ()⟩ [] false false
    [(⟨"L", ()⟩, locsTy), (⟨"o", ()⟩, refTy), (⟨"k", ()⟩, fieldIdTy)] .bool
    (some (memBody m₁ m₂ m₃ m₄ m₅ m₆ m₇))

/-- The body of the generated `Locs.none`: `$__heap.mkFootprint(λ o. λ k. false)`. -/
def noneBody (n₁ n₂ n₃ n₄ n₅ : CoreExprMetadata) : LExprM CoreLParams :=
  .app n₁
    (.op n₂ ⟨"$__heap.mkFootprint", ()⟩ (some (.arrow bitsTy locsTy)))
    (.abs n₃ "o" (some refTy)
      (.abs n₄ "k" (some fieldIdTy)
        (.const n₅ (.boolConst false))))

/-- The generated `Locs.none` factory entry:
    `function Locs.none() : Locs := $__heap.mkFootprint(λ o. λ k. false)`. -/
def noneFn (n₁ n₂ n₃ n₄ n₅ : CoreExprMetadata) : LFunc CoreLParams :=
  LFuncG.mk ⟨"Locs.none", ()⟩ [] false false [] locsTy
    (some (noneBody n₁ n₂ n₃ n₄ n₅))

/-- The generated destructor entry `Locs..bits!(x : Locs) : Ref → FieldId → bool`:
    no body, a concrete evaluator, and no preconditions (single-constructor
    datatype). The parameter name, attributes and evaluator function are
    parameters; the evaluator's behavior is pinned separately where used. -/
def bitsFnShape (xname : CoreIdent) (battr : Array Strata.DL.Util.FuncAttr)
    (ce : ConcreteEval CoreLParams) : LFunc CoreLParams :=
  LFuncG.mk ⟨"Locs..bits!", ()⟩ [] false false [(xname, locsTy)] bitsTy none battr (some ce)

/-- A generic 1-ary wrapper entry `w(x : xty) : τ := g(s(x))`, the shape the heap
    block uses for `Locs.unallocated(h) := $__heap.Alloc.unallocated(Heap..alloc!(h))`. -/
def wrapFn1 (wname gname sname : String) (xname : CoreIdent) (xty σ τ : LMonoTy)
    (u₁ u₂ u₃ u₄ u₅ : CoreExprMetadata) : LFunc CoreLParams :=
  LFuncG.mk ⟨wname, ()⟩ [] false false [(xname, xty)] τ
    (some (.app u₁
      (.op u₂ ⟨gname, ()⟩ (some (.arrow σ τ)))
      (.app u₃ (.op u₄ ⟨sname, ()⟩ (some (.arrow xty σ))) (.read u₅ xname (some xty)))))

/-- A generic 2-ary wrapper entry `w(x : xty, y : yty) : τ := g(s(x), y)`, the shape
    the heap block uses for `Heap.allocated(h,r) := $__heap.Alloc.allocated(Heap..alloc!(h),r)`
    and `Locs.unallocatedAt(h,k) := $__heap.Alloc.unallocatedAt(Heap..alloc!(h),k)`. -/
def wrapFn2 (wname gname sname : String) (xname yname : CoreIdent) (xty yty σ τ : LMonoTy)
    (u₁ u₂ u₃ u₄ u₅ u₆ u₇ : CoreExprMetadata) : LFunc CoreLParams :=
  LFuncG.mk ⟨wname, ()⟩ [] false false [(xname, xty), (yname, yty)] τ
    (some (.app u₁
      (.app u₂
        (.op u₃ ⟨gname, ()⟩ (some (.arrow σ (.arrow yty τ))))
        (.app u₄ (.op u₅ ⟨sname, ()⟩ (some (.arrow xty σ))) (.read u₆ xname (some xty))))
      (.read u₇ yname (some yty))))

/-! ## Interpretation pins -/

/-- A free-variable valuation existing for every interpretation (all sorts are
    inhabited); the body/evaluator consistency conditions hold at every valuation,
    so any one will do. -/
def defaultFVar {F : Factory CoreLParams} (I : Interp F) : FreeVarVal CoreLParams I.tcInterp :=
  fun _ s => @default _ (@SortDenote.instInhabited I.tcInterp I.allInhabited s)

/-- `Locs.mem` denotes the `Locs..bits!` projection. -/
theorem interp_mem {F : Factory CoreLParams} (I : Interp F)
    {m₁ m₂ m₃ m₄ m₅ m₆ m₇ : CoreExprMetadata}
    (hget : F["Locs.mem"]? = some (memFn m₁ m₂ m₃ m₄ m₅ m₆ m₇)) (vt : TyVarVal) :
    ∀ (L : SortDenote I.tcInterp (LMonoTy.substTyVars vt locsTy))
      (o : SortDenote I.tcInterp (LMonoTy.substTyVars vt refTy))
      (k : SortDenote I.tcInterp (LMonoTy.substTyVars vt fieldIdTy)),
      I.opInterp "Locs.mem" (LMonoTy.substTyVars vt (.arrow locsTy bitsTy)) L o k
        = I.opInterp "Locs..bits!" (LMonoTy.substTyVars vt (.arrow locsTy bitsTy)) L o k := by
  intro L o k
  have fvarVal := defaultFVar I
  have t_bop : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.op m₄ ⟨"Locs..bits!", ()⟩ (some (.arrow locsTy bitsTy))) (.arrow locsTy bitsTy) := .op
  have t_bL : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.read m₅ ⟨"L", ()⟩ (some locsTy)) locsTy := .read (fun _ hc => by simp at hc)
  have t_bo : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.read m₆ ⟨"o", ()⟩ (some refTy)) refTy := .read (fun _ hc => by simp at hc)
  have t_bk : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.read m₇ ⟨"k", ()⟩ (some fieldIdTy)) fieldIdTy := .read (fun _ hc => by simp at hc)
  have t_b1 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.app m₃ (.op m₄ ⟨"Locs..bits!", ()⟩ (some (.arrow locsTy bitsTy)))
        (.read m₅ ⟨"L", ()⟩ (some locsTy))) bitsTy := .app t_bop t_bL
  have t_b2 : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.app m₂ (.app m₃ (.op m₄ ⟨"Locs..bits!", ()⟩ (some (.arrow locsTy bitsTy)))
        (.read m₅ ⟨"L", ()⟩ (some locsTy))) (.read m₆ ⟨"o", ()⟩ (some refTy)))
      (.arrow fieldIdTy .bool) := .app t_b1 t_bo
  have t_memBody : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.app m₁ (.app m₂ (.app m₃ (.op m₄ ⟨"Locs..bits!", ()⟩ (some (.arrow locsTy bitsTy)))
        (.read m₅ ⟨"L", ()⟩ (some locsTy))) (.read m₆ ⟨"o", ()⟩ (some refTy)))
        (.read m₇ ⟨"k", ()⟩ (some fieldIdTy))) .bool := .app t_b2 t_bk
  have hne_oL : (⟨"o", ()⟩ : CoreIdent) ≠ ⟨"L", ()⟩ :=
    fun h => absurd (congrArg Identifier.name h) (by decide)
  have hne_kL : (⟨"k", ()⟩ : CoreIdent) ≠ ⟨"L", ()⟩ :=
    fun h => absurd (congrArg Identifier.name h) (by decide)
  have hne_ko : (⟨"k", ()⟩ : CoreIdent) ≠ ⟨"o", ()⟩ :=
    fun h => absurd (congrArg Identifier.name h) (by decide)
  have hmem_mem : "Locs.mem" ∈ F := FactoryG.getElem?_some_implies_mem hget
  have hmem_elem : F["Locs.mem"]'hmem_mem = memFn m₁ m₂ m₃ m₄ m₅ m₆ m₇ :=
    FactoryG.getElem?_some_getElem hget
  have h_mem_ic := I.interpConsistent.1 "Locs.mem" hmem_mem (memBody m₁ m₂ m₃ m₄ m₅ m₆ m₇)
    (by rw [hmem_elem]; rfl)
  rw [hmem_elem] at h_mem_ic
  unfold LFuncG.InterpConsistentBody at h_mem_ic
  have h := h_mem_ic vt fvarVal t_memBody (.cons L (.cons o (.cons k .nil)))
  have h' : I.opInterp "Locs.mem" (LMonoTy.substTyVars vt (.arrow locsTy bitsTy)) L o k
      = LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
          (fvarVal.withArgs
            [(⟨"L", ()⟩, LMonoTy.substTyVars vt locsTy),
             (⟨"o", ()⟩, LMonoTy.substTyVars vt refTy),
             (⟨"k", ()⟩, LMonoTy.substTyVars vt fieldIdTy)]
            (.cons L (.cons o (.cons k .nil))))
          vt .nil
          (.app m₁ (.app m₂ (.app m₃ (.op m₄ ⟨"Locs..bits!", ()⟩ (some (.arrow locsTy bitsTy)))
            (.read m₅ ⟨"L", ()⟩ (some locsTy))) (.read m₆ ⟨"o", ()⟩ (some refTy)))
            (.read m₇ ⟨"k", ()⟩ (some fieldIdTy)))
          .bool t_memBody := h
  have hLread : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
      (fvarVal.withArgs
        [(⟨"L", ()⟩, LMonoTy.substTyVars vt locsTy),
         (⟨"o", ()⟩, LMonoTy.substTyVars vt refTy),
         (⟨"k", ()⟩, LMonoTy.substTyVars vt fieldIdTy)]
        (.cons L (.cons o (.cons k .nil))))
      vt .nil (.read m₅ ⟨"L", ()⟩ (some locsTy)) locsTy t_bL = L := by
    rw [denote_fvar]
    show (fvarVal.withArgs
        [(⟨"L", ()⟩, LMonoTy.substTyVars vt locsTy),
         (⟨"o", ()⟩, LMonoTy.substTyVars vt refTy),
         (⟨"k", ()⟩, LMonoTy.substTyVars vt fieldIdTy)]
        (.cons L (.cons o (.cons k .nil)))) ⟨"L", ()⟩ (LMonoTy.substTyVars vt locsTy) = L
    exact IdentInterp.withArgs_cons_self fvarVal ⟨"L", ()⟩ (LMonoTy.substTyVars vt locsTy)
      [(⟨"o", ()⟩, LMonoTy.substTyVars vt refTy),
       (⟨"k", ()⟩, LMonoTy.substTyVars vt fieldIdTy)] L (.cons o (.cons k .nil))
  have hOread : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
      (fvarVal.withArgs
        [(⟨"L", ()⟩, LMonoTy.substTyVars vt locsTy),
         (⟨"o", ()⟩, LMonoTy.substTyVars vt refTy),
         (⟨"k", ()⟩, LMonoTy.substTyVars vt fieldIdTy)]
        (.cons L (.cons o (.cons k .nil))))
      vt .nil (.read m₆ ⟨"o", ()⟩ (some refTy)) refTy t_bo = o := by
    rw [denote_fvar]
    show (fvarVal.withArgs
        [(⟨"L", ()⟩, LMonoTy.substTyVars vt locsTy),
         (⟨"o", ()⟩, LMonoTy.substTyVars vt refTy),
         (⟨"k", ()⟩, LMonoTy.substTyVars vt fieldIdTy)]
        (.cons L (.cons o (.cons k .nil)))) ⟨"o", ()⟩ (LMonoTy.substTyVars vt refTy) = o
    rw [IdentInterp.withArgs_cons_of_ne (T := CoreLParams) _ _ _ _ _ hne_oL]
    exact IdentInterp.withArgs_cons_self fvarVal ⟨"o", ()⟩ (LMonoTy.substTyVars vt refTy)
      [(⟨"k", ()⟩, LMonoTy.substTyVars vt fieldIdTy)] o (.cons k .nil)
  have hKread : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
      (fvarVal.withArgs
        [(⟨"L", ()⟩, LMonoTy.substTyVars vt locsTy),
         (⟨"o", ()⟩, LMonoTy.substTyVars vt refTy),
         (⟨"k", ()⟩, LMonoTy.substTyVars vt fieldIdTy)]
        (.cons L (.cons o (.cons k .nil))))
      vt .nil (.read m₇ ⟨"k", ()⟩ (some fieldIdTy)) fieldIdTy t_bk = k := by
    rw [denote_fvar]
    show (fvarVal.withArgs
        [(⟨"L", ()⟩, LMonoTy.substTyVars vt locsTy),
         (⟨"o", ()⟩, LMonoTy.substTyVars vt refTy),
         (⟨"k", ()⟩, LMonoTy.substTyVars vt fieldIdTy)]
        (.cons L (.cons o (.cons k .nil)))) ⟨"k", ()⟩ (LMonoTy.substTyVars vt fieldIdTy) = k
    rw [IdentInterp.withArgs_cons_of_ne (T := CoreLParams) _ _ _ _ _ hne_kL,
        IdentInterp.withArgs_cons_of_ne (T := CoreLParams) _ _ _ _ _ hne_ko]
    exact IdentInterp.withArgs_cons_self fvarVal ⟨"k", ()⟩ (LMonoTy.substTyVars vt fieldIdTy)
      [] k .nil
  rw [h', denote_app _ t_b2 t_bk, denote_app _ t_b1 t_bo, denote_app _ t_bop t_bL,
      denote_op, hLread, hOread, hKread]

/-- The destructor's evaluator forces the selector law:
    `Locs..bits!($__heap.mkFootprint(f)) o k = f o k`. -/
theorem interp_bits_selector {F : Factory CoreLParams} (I : Interp F)
    {xname : CoreIdent} {battr : Array Strata.DL.Util.FuncAttr} {ce : ConcreteEval CoreLParams}
    (hget : F["Locs..bits!"]? = some (bitsFnShape xname battr ce))
    (hceval : ∀ (md : CoreExprMetadata) (oty : Option LMonoTy) (m₁ m₂ : CoreExprMetadata)
      (ann : Option LMonoTy) (arg : LExprM CoreLParams),
      ce md oty [.app m₁ (.op m₂ ⟨"$__heap.mkFootprint", ()⟩ ann) arg] = some arg)
    (md : CoreExprMetadata) (vt : TyVarVal) :
    ∀ (f : SortDenote I.tcInterp (LMonoTy.substTyVars vt bitsTy))
      (o : SortDenote I.tcInterp (LMonoTy.substTyVars vt refTy))
      (k : SortDenote I.tcInterp (LMonoTy.substTyVars vt fieldIdTy)),
      I.opInterp "Locs..bits!" (LMonoTy.substTyVars vt (.arrow locsTy bitsTy))
        (I.opInterp "$__heap.mkFootprint" (LMonoTy.substTyVars vt (.arrow bitsTy locsTy)) f) o k
        = f o k := by
  intro f o k
  have fvarVal := defaultFVar I
  have hbits_mem : "Locs..bits!" ∈ F := FactoryG.getElem?_some_implies_mem hget
  have hbits_elem : F["Locs..bits!"]'hbits_mem = bitsFnShape xname battr ce :=
    FactoryG.getElem?_some_getElem hget
  have h_bits_ic := I.interpConsistent.2 "Locs..bits!" hbits_mem ce
    (by rw [hbits_elem]; rfl)
  rw [hbits_elem] at h_bits_ic
  unfold LFuncG.InterpConsistentEval at h_bits_ic
  have t_x : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.read md ⟨"x", ()⟩ (some bitsTy)) bitsTy := .read (fun _ hc => by simp at hc)
  have t_ctor : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.app md (.op md ⟨"$__heap.mkFootprint", ()⟩ (some (.arrow bitsTy locsTy)))
        (.read md ⟨"x", ()⟩ (some bitsTy))) locsTy := .app .op t_x
  have h := h_bits_ic vt
    (fvarVal.withArgs [(⟨"x", ()⟩, LMonoTy.substTyVars vt bitsTy)] (.cons f .nil))
    md Subst.empty
    [.app md (.op md ⟨"$__heap.mkFootprint", ()⟩ (some (.arrow bitsTy locsTy)))
      (.read md ⟨"x", ()⟩ (some bitsTy))]
    (.read md ⟨"x", ()⟩ (some bitsTy))
    (hceval md _ md md (some (.arrow bitsTy locsTy)) (.read md ⟨"x", ()⟩ (some bitsTy)))
    (by intro a ha
        simp only [List.mem_singleton] at ha
        subst ha
        simp [LExpr.CtorsIn, LExpr.getConsts])
    (by simp [LExpr.CtorsIn, LExpr.getConsts])
    (.cons t_ctor .nil) t_x
  have h' : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
      (fvarVal.withArgs [(⟨"x", ()⟩, LMonoTy.substTyVars vt bitsTy)] (.cons f .nil))
      vt .nil (.read md ⟨"x", ()⟩ (some bitsTy)) bitsTy t_x
      = I.opInterp "Locs..bits!" (LMonoTy.substTyVars vt (.arrow locsTy bitsTy))
          (LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
            (fvarVal.withArgs [(⟨"x", ()⟩, LMonoTy.substTyVars vt bitsTy)] (.cons f .nil))
            vt .nil
            (.app md (.op md ⟨"$__heap.mkFootprint", ()⟩ (some (.arrow bitsTy locsTy)))
              (.read md ⟨"x", ()⟩ (some bitsTy))) locsTy t_ctor) := h
  have hxread : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
      (fvarVal.withArgs [(⟨"x", ()⟩, LMonoTy.substTyVars vt bitsTy)] (.cons f .nil))
      vt .nil (.read md ⟨"x", ()⟩ (some bitsTy)) bitsTy t_x = f := by
    rw [denote_fvar]
    show (fvarVal.withArgs [(⟨"x", ()⟩, LMonoTy.substTyVars vt bitsTy)] (.cons f .nil))
        ⟨"x", ()⟩ (LMonoTy.substTyVars vt bitsTy) = f
    exact IdentInterp.withArgs_cons_self fvarVal ⟨"x", ()⟩ (LMonoTy.substTyVars vt bitsTy)
      [] f .nil
  have hctor_val : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
      (fvarVal.withArgs [(⟨"x", ()⟩, LMonoTy.substTyVars vt bitsTy)] (.cons f .nil))
      vt .nil
      (.app md (.op md ⟨"$__heap.mkFootprint", ()⟩ (some (.arrow bitsTy locsTy)))
        (.read md ⟨"x", ()⟩ (some bitsTy))) locsTy t_ctor
      = I.opInterp "$__heap.mkFootprint" (LMonoTy.substTyVars vt (.arrow bitsTy locsTy)) f := by
    rw [denote_app .nil .op t_x, denote_op, hxread]
  rw [hxread, hctor_val] at h'
  exact congrFun (congrFun h'.symm o) k

/-- `Bool.Not` denotes Boolean negation under every consistent interpretation of a
    factory with Core's built-in entry. -/
theorem interp_boolNot {F : Factory CoreLParams} (I : Interp F)
    (hget : F["Bool.Not"]? = some (Lambda.boolNotFunc (T := CoreLParams)).func)
    (md : CoreExprMetadata) (vt : TyVarVal) :
    ∀ b : Bool, I.opInterp "Bool.Not" (LMonoTy.substTyVars vt (.arrow .bool .bool)) b = !b := by
  have fvarVal := defaultFVar I
  obtain ⟨nce, hnce⟩ := Option.isSome_iff_exists.mp
    (show ((Lambda.boolNotFunc (T := CoreLParams)).func.concreteEval).isSome = true from rfl)
  have hnot_mem : "Bool.Not" ∈ F := FactoryG.getElem?_some_implies_mem hget
  have hnot_elem : F["Bool.Not"]'hnot_mem = (Lambda.boolNotFunc (T := CoreLParams)).func :=
    FactoryG.getElem?_some_getElem hget
  have h_ic := I.interpConsistent.2 "Bool.Not" hnot_mem nce (by rw [hnot_elem]; exact hnce)
  rw [hnot_elem] at h_ic
  unfold LFuncG.InterpConsistentEval at h_ic
  intro b
  have h_eval : nce md
      (some ((Lambda.boolNotFunc (T := CoreLParams)).func.instTy Subst.empty))
      [.boolConst md b] = some (.boolConst md (!b)) := by
    have hb : ((Lambda.boolNotFunc (T := CoreLParams)).func.concreteEval).bind
        (fun g => g md
          (some ((Lambda.boolNotFunc (T := CoreLParams)).func.instTy Subst.empty))
          [.boolConst md b]) = some (.boolConst md (!b)) := by
      cases b <;> rfl
    rw [hnce] at hb
    simpa using hb
  have h := h_ic vt fvarVal md Subst.empty [.boolConst md b] (.boolConst md (!b)) h_eval
    (by intro a ha
        simp only [List.mem_singleton] at ha
        subst ha
        exact LExpr.ctorsIn_const.2 rfl)
    (LExpr.ctorsIn_const.2 rfl)
    (.cons (.const rfl) .nil) (.const rfl)
  simp only [LExpr.boolConst, denote_const] at h
  repeat erw [denoteArgs] at h
  simp only [denote_const] at h
  change (!b) = I.opInterp "Bool.Not" (LMonoTy.substTyVars vt (.arrow .bool .bool)) b at h
  exact h.symm

/-- `Bool.And` denotes Boolean conjunction under every consistent interpretation of
    a factory with Core's built-in entry. The entry's evaluator short-circuits on a
    literal first operand, which decides all four literal pairs. -/
theorem interp_boolAnd {F : Factory CoreLParams} (I : Interp F)
    (hget : F["Bool.And"]? = some (Lambda.boolAndFunc (T := CoreLParams)).func)
    (md : CoreExprMetadata) (vt : TyVarVal) :
    ∀ p q : Bool,
      I.opInterp "Bool.And" (LMonoTy.substTyVars vt (.arrow .bool (.arrow .bool .bool))) p q
        = (p && q) := by
  have fvarVal := defaultFVar I
  obtain ⟨nce, hnce⟩ := Option.isSome_iff_exists.mp
    (show ((Lambda.boolAndFunc (T := CoreLParams)).func.concreteEval).isSome = true from rfl)
  have hand_mem : "Bool.And" ∈ F := FactoryG.getElem?_some_implies_mem hget
  have hand_elem : F["Bool.And"]'hand_mem = (Lambda.boolAndFunc (T := CoreLParams)).func :=
    FactoryG.getElem?_some_getElem hget
  have h_ic := I.interpConsistent.2 "Bool.And" hand_mem nce (by rw [hand_elem]; exact hnce)
  rw [hand_elem] at h_ic
  unfold LFuncG.InterpConsistentEval at h_ic
  intro p q
  have h_eval : nce md
      (some ((Lambda.boolAndFunc (T := CoreLParams)).func.instTy Subst.empty))
      [.boolConst md p, .boolConst md q] = some (.boolConst md (p && q)) := by
    have hb : ((Lambda.boolAndFunc (T := CoreLParams)).func.concreteEval).bind
        (fun g => g md
          (some ((Lambda.boolAndFunc (T := CoreLParams)).func.instTy Subst.empty))
          [.boolConst md p, .boolConst md q]) = some (.boolConst md (p && q)) := by
      cases p <;> cases q <;> rfl
    rw [hnce] at hb
    simpa using hb
  have h := h_ic vt fvarVal md Subst.empty [.boolConst md p, .boolConst md q]
    (.boolConst md (p && q)) h_eval
    (by intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl <;> exact LExpr.ctorsIn_const.2 rfl)
    (LExpr.ctorsIn_const.2 rfl)
    (.cons (.const rfl) (.cons (.const rfl) .nil)) (.const rfl)
  simp only [LExpr.boolConst, denote_const] at h
  repeat erw [denoteArgs] at h
  simp only [denote_const] at h
  change (p && q) = I.opInterp "Bool.And"
    (LMonoTy.substTyVars vt (.arrow .bool (.arrow .bool .bool))) p q at h
  exact h.symm

/-- `Bool.Or` denotes Boolean disjunction under every consistent interpretation
    of a factory with Core's built-in entry. The entry's evaluator short-circuits
    on a literal first operand, which decides all four literal pairs. -/
theorem interp_boolOr {F : Factory CoreLParams} (I : Interp F)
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

/-- `Bool.Implies` denotes Boolean implication under every consistent
    interpretation of a factory with Core's built-in entry. The entry's evaluator
    short-circuits on a literal first operand, which decides all four literal
    pairs. -/
theorem interp_boolImplies {F : Factory CoreLParams} (I : Interp F)
    (hget : F["Bool.Implies"]? = some (Lambda.boolImpliesFunc (T := CoreLParams)).func)
    (md : CoreExprMetadata) (vt : TyVarVal) :
    ∀ p q : Bool,
      I.opInterp "Bool.Implies" (LMonoTy.substTyVars vt (.arrow .bool (.arrow .bool .bool))) p q
        = (!p || q) := by
  have fvarVal := defaultFVar I
  obtain ⟨nce, hnce⟩ := Option.isSome_iff_exists.mp
    (show ((Lambda.boolImpliesFunc (T := CoreLParams)).func.concreteEval).isSome = true from rfl)
  have himp_mem : "Bool.Implies" ∈ F := FactoryG.getElem?_some_implies_mem hget
  have himp_elem : F["Bool.Implies"]'himp_mem
      = (Lambda.boolImpliesFunc (T := CoreLParams)).func :=
    FactoryG.getElem?_some_getElem hget
  have h_ic := I.interpConsistent.2 "Bool.Implies" himp_mem nce (by rw [himp_elem]; exact hnce)
  rw [himp_elem] at h_ic
  unfold LFuncG.InterpConsistentEval at h_ic
  intro p q
  have h_eval : nce md
      (some ((Lambda.boolImpliesFunc (T := CoreLParams)).func.instTy Subst.empty))
      [.boolConst md p, .boolConst md q] = some (.boolConst md (!p || q)) := by
    have hb : ((Lambda.boolImpliesFunc (T := CoreLParams)).func.concreteEval).bind
        (fun g => g md
          (some ((Lambda.boolImpliesFunc (T := CoreLParams)).func.instTy Subst.empty))
          [.boolConst md p, .boolConst md q]) = some (.boolConst md (!p || q)) := by
      cases p <;> cases q <;> rfl
    rw [hnce] at hb
    simpa using hb
  have h := h_ic vt fvarVal md Subst.empty [.boolConst md p, .boolConst md q]
    (.boolConst md (!p || q)) h_eval
    (by intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl <;> exact LExpr.ctorsIn_const.2 rfl)
    (LExpr.ctorsIn_const.2 rfl)
    (.cons (.const rfl) (.cons (.const rfl) .nil)) (.const rfl)
  simp only [LExpr.boolConst, denote_const] at h
  repeat erw [denoteArgs] at h
  simp only [denote_const] at h
  change (!p || q) = I.opInterp "Bool.Implies"
    (LMonoTy.substTyVars vt (.arrow .bool (.arrow .bool .bool))) p q at h
  exact h.symm

/-- A 1-ary wrapper `w(x) := g(s(x))` denotes the composition. -/
theorem interp_wrapFn1 {F : Factory CoreLParams} (I : Interp F)
    {wname gname sname : String} {xname : CoreIdent} {xty σ τ : LMonoTy}
    {u₁ u₂ u₃ u₄ u₅ : CoreExprMetadata}
    (hget : F[wname]? = some (wrapFn1 wname gname sname xname xty σ τ u₁ u₂ u₃ u₄ u₅))
    (vt : TyVarVal) :
    ∀ x : SortDenote I.tcInterp (LMonoTy.substTyVars vt xty),
      I.opInterp wname (LMonoTy.substTyVars vt (.arrow xty τ)) x
        = I.opInterp gname (LMonoTy.substTyVars vt (.arrow σ τ))
            (I.opInterp sname (LMonoTy.substTyVars vt (.arrow xty σ)) x) := by
  intro x
  have fvarVal := defaultFVar I
  have t_x : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.read u₅ xname (some xty)) xty := .read (fun _ hc => by simp at hc)
  have t_s : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.app u₃ (.op u₄ ⟨sname, ()⟩ (some (.arrow xty σ))) (.read u₅ xname (some xty))) σ :=
    .app .op t_x
  have t_body : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.app u₁ (.op u₂ ⟨gname, ()⟩ (some (.arrow σ τ)))
        (.app u₃ (.op u₄ ⟨sname, ()⟩ (some (.arrow xty σ))) (.read u₅ xname (some xty)))) τ :=
    .app .op t_s
  have hw_mem : wname ∈ F := FactoryG.getElem?_some_implies_mem hget
  have hw_elem : F[wname]'hw_mem = wrapFn1 wname gname sname xname xty σ τ u₁ u₂ u₃ u₄ u₅ :=
    FactoryG.getElem?_some_getElem hget
  have h_ic := I.interpConsistent.1 wname hw_mem _ (by rw [hw_elem]; rfl)
  rw [hw_elem] at h_ic
  unfold LFuncG.InterpConsistentBody at h_ic
  have h := h_ic vt fvarVal t_body (.cons x .nil)
  have h' : I.opInterp wname (LMonoTy.substTyVars vt (.arrow xty τ)) x
      = LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
          (fvarVal.withArgs [(xname, LMonoTy.substTyVars vt xty)] (.cons x .nil))
          vt .nil
          (.app u₁ (.op u₂ ⟨gname, ()⟩ (some (.arrow σ τ)))
            (.app u₃ (.op u₄ ⟨sname, ()⟩ (some (.arrow xty σ))) (.read u₅ xname (some xty))))
          τ t_body := h
  have hxread : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
      (fvarVal.withArgs [(xname, LMonoTy.substTyVars vt xty)] (.cons x .nil))
      vt .nil (.read u₅ xname (some xty)) xty t_x = x := by
    rw [denote_fvar]
    show (fvarVal.withArgs [(xname, LMonoTy.substTyVars vt xty)] (.cons x .nil))
        xname (LMonoTy.substTyVars vt xty) = x
    exact IdentInterp.withArgs_cons_self fvarVal xname (LMonoTy.substTyVars vt xty) [] x .nil
  rw [h', denote_app .nil .op t_s, denote_app .nil .op t_x, denote_op, denote_op, hxread]

/-- A 2-ary wrapper `w(x,y) := g(s(x),y)` denotes the composition. -/
theorem interp_wrapFn2 {F : Factory CoreLParams} (I : Interp F)
    {wname gname sname : String} {xname yname : CoreIdent} {xty yty σ τ : LMonoTy}
    {u₁ u₂ u₃ u₄ u₅ u₆ u₇ : CoreExprMetadata}
    (hne_yx : yname ≠ xname)
    (hget : F[wname]? =
      some (wrapFn2 wname gname sname xname yname xty yty σ τ u₁ u₂ u₃ u₄ u₅ u₆ u₇))
    (vt : TyVarVal) :
    ∀ (x : SortDenote I.tcInterp (LMonoTy.substTyVars vt xty))
      (y : SortDenote I.tcInterp (LMonoTy.substTyVars vt yty)),
      I.opInterp wname (LMonoTy.substTyVars vt (.arrow xty (.arrow yty τ))) x y
        = I.opInterp gname (LMonoTy.substTyVars vt (.arrow σ (.arrow yty τ)))
            (I.opInterp sname (LMonoTy.substTyVars vt (.arrow xty σ)) x) y := by
  intro x y
  have fvarVal := defaultFVar I
  have t_x : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.read u₆ xname (some xty)) xty := .read (fun _ hc => by simp at hc)
  have t_y : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.read u₇ yname (some yty)) yty := .read (fun _ hc => by simp at hc)
  have t_s : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.app u₄ (.op u₅ ⟨sname, ()⟩ (some (.arrow xty σ))) (.read u₆ xname (some xty))) σ :=
    .app .op t_x
  have t_g : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.app u₂ (.op u₃ ⟨gname, ()⟩ (some (.arrow σ (.arrow yty τ))))
        (.app u₄ (.op u₅ ⟨sname, ()⟩ (some (.arrow xty σ))) (.read u₆ xname (some xty))))
      (.arrow yty τ) := .app .op t_s
  have t_body : LExpr.HasTypeA (T := CoreLParams) (L := CoreIdent) (I := Unit) []
      (.app u₁
        (.app u₂ (.op u₃ ⟨gname, ()⟩ (some (.arrow σ (.arrow yty τ))))
          (.app u₄ (.op u₅ ⟨sname, ()⟩ (some (.arrow xty σ))) (.read u₆ xname (some xty))))
        (.read u₇ yname (some yty))) τ := .app t_g t_y
  have hw_mem : wname ∈ F := FactoryG.getElem?_some_implies_mem hget
  have hw_elem : F[wname]'hw_mem
      = wrapFn2 wname gname sname xname yname xty yty σ τ u₁ u₂ u₃ u₄ u₅ u₆ u₇ :=
    FactoryG.getElem?_some_getElem hget
  have h_ic := I.interpConsistent.1 wname hw_mem _ (by rw [hw_elem]; rfl)
  rw [hw_elem] at h_ic
  unfold LFuncG.InterpConsistentBody at h_ic
  have h := h_ic vt fvarVal t_body (.cons x (.cons y .nil))
  have h' : I.opInterp wname (LMonoTy.substTyVars vt (.arrow xty (.arrow yty τ))) x y
      = LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
          (fvarVal.withArgs
            [(xname, LMonoTy.substTyVars vt xty), (yname, LMonoTy.substTyVars vt yty)]
            (.cons x (.cons y .nil)))
          vt .nil
          (.app u₁
            (.app u₂ (.op u₃ ⟨gname, ()⟩ (some (.arrow σ (.arrow yty τ))))
              (.app u₄ (.op u₅ ⟨sname, ()⟩ (some (.arrow xty σ))) (.read u₆ xname (some xty))))
            (.read u₇ yname (some yty)))
          τ t_body := h
  have hxread : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
      (fvarVal.withArgs
        [(xname, LMonoTy.substTyVars vt xty), (yname, LMonoTy.substTyVars vt yty)]
        (.cons x (.cons y .nil)))
      vt .nil (.read u₆ xname (some xty)) xty t_x = x := by
    rw [denote_fvar]
    show (fvarVal.withArgs
        [(xname, LMonoTy.substTyVars vt xty), (yname, LMonoTy.substTyVars vt yty)]
        (.cons x (.cons y .nil))) xname (LMonoTy.substTyVars vt xty) = x
    exact IdentInterp.withArgs_cons_self fvarVal xname (LMonoTy.substTyVars vt xty)
      [(yname, LMonoTy.substTyVars vt yty)] x (.cons y .nil)
  have hyread : LExpr.denote (T := CoreLParams) (L := CoreIdent) I.tcInterp I.opInterp
      (fvarVal.withArgs
        [(xname, LMonoTy.substTyVars vt xty), (yname, LMonoTy.substTyVars vt yty)]
        (.cons x (.cons y .nil)))
      vt .nil (.read u₇ yname (some yty)) yty t_y = y := by
    rw [denote_fvar]
    show (fvarVal.withArgs
        [(xname, LMonoTy.substTyVars vt xty), (yname, LMonoTy.substTyVars vt yty)]
        (.cons x (.cons y .nil))) yname (LMonoTy.substTyVars vt yty) = y
    rw [IdentInterp.withArgs_cons_of_ne (T := CoreLParams) _ _ _ _ _ hne_yx]
    exact IdentInterp.withArgs_cons_self fvarVal yname (LMonoTy.substTyVars vt yty) [] y .nil
  rw [h', denote_app .nil t_g t_y, denote_app .nil .op t_s, denote_app .nil .op t_x,
      denote_op, denote_op, hxread, hyread]

end Core.Heap.Proofs.DirectLaws
