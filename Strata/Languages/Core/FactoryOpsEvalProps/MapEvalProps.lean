/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

module

public import Strata.Languages.Core.InstWellFormedSemanticsEval
public import Strata.DL.Lambda.Denote.LExprDenote
import all Strata.DL.Lambda.Denote.LExprDenote
import all Strata.DL.Lambda.Denote.LExprDenoteCompute
import all Strata.DL.Lambda.Factory
import all Strata.Languages.Core.Factory
import all Strata.Languages.Core.AggregateTypesFactory

set_option allowUnsafeReducibility true

attribute [local semireducible] Lambda.LExpr.typeCheck

/-! # Map operator interpretation properties

A model of a factory need not interpret `select` as applying a map, a function, to a key: on
values that are not literals, only the axioms of the factory constrain it. The axioms of
`update` say how reading a map after a write behaves, and the results here read them off
for maps from keys of a sort `K` to values of a sort `S`, in every model of a factory that
resolves `update` to Core's built-in function.

Key results:
- `Core.select_update_same` and `Core.select_update_ne`, the two axioms of `update`, and
  `Core.select_update`, which combines them;
- `Core.select_mapConst`, the axiom of `mapConst`: a constant map holds its value at every key;
- `Core.eval_select` and `Core.eval_update` (instances of `Core.eval_app2_op` and
  `Core.eval_app3_op`) give Core's evaluation of `select` and `update` on maps from keys of a
  ground type `K` to values of a ground type `V`.
-/

public section

namespace Core

open _root_.Lambda

/-- The type of maps from keys of type `K` to values of type `V`. -/
abbrev keyMapTy (K V : LMonoTy) : LMonoTy := .tcons "Map" [K, V]

/-- The type of `select` on maps from keys of type `K` to values of type `V`. -/
abbrev keySelectTy (K V : LMonoTy) : LMonoTy := .arrow (keyMapTy K V) (.arrow K V)

/-- The type of `update` on maps from keys of type `K` to values of type `V`. -/
abbrev keyUpdateTy (K V : LMonoTy) : LMonoTy :=
  .arrow (keyMapTy K V) (.arrow K (.arrow V (keyMapTy K V)))

/-- The type of maps between ground types is ground. -/
theorem keyMapTy_isGround {K V : LMonoTy} (hK : K.IsGround) (hV : V.IsGround) :
    (keyMapTy K V).IsGround := by
  show LMonoTy.tcons "Map" [(K.substTyVars refTyVarVal).toMonoTy,
    (V.substTyVars refTyVarVal).toMonoTy] = _
  rw [hK, hV]

/-- The valuation instantiating the key type variable `k` of `select` and `update` at `K`
    and their value type variable `v` at `S`. -/
abbrev keyTyVars (K S : LSort) : TyVarVal := fun x => if x = "k" then K else S

/-- The interpretation of `select` on maps from keys of the sort `K` to values of the sort
    `S`. -/
noncomputable abbrev selectInterp {factory : Lambda.Factory CoreLParams}
    (model : Lambda.Interp factory) (K S : LSort) :
    (SortDenote model.tcInterp K → SortDenote model.tcInterp S) → SortDenote model.tcInterp K →
      SortDenote model.tcInterp S :=
  model.opInterp "select" (.tcons "arrow" [.tcons "Map" [K, S], .tcons "arrow" [K, S]])

/-- The interpretation of `update` on maps from keys of the sort `K` to values of the sort
    `S`. -/
noncomputable abbrev updateInterp {factory : Lambda.Factory CoreLParams}
    (model : Lambda.Interp factory) (K S : LSort) :
    (SortDenote model.tcInterp K → SortDenote model.tcInterp S) → SortDenote model.tcInterp K →
      SortDenote model.tcInterp S →
      (SortDenote model.tcInterp K → SortDenote model.tcInterp S) :=
  model.opInterp "update" (.tcons "arrow" [.tcons "Map" [K, S],
    .tcons "arrow" [K, .tcons "arrow" [S, .tcons "Map" [K, S]]]])

/-- Every axiom of `update` holds in a model of a factory resolving `update` to Core's built-in
    function. -/
private theorem update_axioms_hold {factory : Lambda.Factory CoreLParams}
    (model : Lambda.Interp factory)
    (hlookup : factory["update"]? = some mapUpdateFunc.func) :
    ∀ ax ∈ mapUpdateFunc.func.axioms, ∀ (vt : TyVarVal)
      (fvarVal : FreeVarVal CoreLParams model.tcInterp) (h : LExpr.HasTypeA [] ax .bool),
      (LExpr.denote model.tcInterp model.opInterp fvarVal vt .nil ax .bool h : Bool) = true := by
  have hmem : "update" ∈ factory := Lambda.FactoryG.getElem?_some_implies_mem hlookup
  have hget : factory["update"]'hmem = mapUpdateFunc.func :=
    Lambda.FactoryG.getElem?_some_getElem hlookup
  have hax := model.axiomsSatisfied "update" hmem
  rw [hget] at hax
  exact hax

/-- A free-variable valuation; the axioms of `update` are closed, so which one does not
    matter. -/
private noncomputable def someFvarVal {factory : Lambda.Factory CoreLParams}
    (model : Lambda.Interp factory) : FreeVarVal CoreLParams model.tcInterp :=
  fun _ s => @default _ (@Lambda.SortDenote.instInhabited model.tcInterp model.allInhabited s)

/-- Reading a map at the key just written gives the value written. -/
theorem select_update_same {factory : Lambda.Factory CoreLParams}
    (model : Lambda.Interp factory)
    (hlookup : factory["update"]? = some mapUpdateFunc.func) {K S : LSort}
    (m : SortDenote model.tcInterp K → SortDenote model.tcInterp S)
      (k : SortDenote model.tcInterp K)
    (v : SortDenote model.tcInterp S) :
    selectInterp model K S (updateInterp model K S m k v) k = v := by
  have hax := update_axioms_hold model hlookup
  simp only [mapUpdateFunc, polyLitOp, List.forall_mem_cons] at hax
  have h := hax.1 (keyTyVars K S) (someFvarVal model) (LExpr.typeCheck_to_HasTypeA rfl)
  have h1 := Eq.mp (denote_true_iff_of_Denotes (by denotes)) h
  rw [classical_decide_eq_true] at h1
  dsimp only [TyDenote, LMonoTy.substTyVars, LMonoTy.substTyVars.map] at h1
  have h2 := Eq.mp (denote_true_iff_of_Denotes (by denotes)) (h1 m)
  rw [classical_decide_eq_true] at h2
  dsimp only [TyDenote, LMonoTy.substTyVars, LMonoTy.substTyVars.map] at h2
  have h3 := Eq.mp (denote_true_iff_of_Denotes (by denotes)) (h2 k)
  rw [classical_decide_eq_true] at h3
  dsimp only [TyDenote, LMonoTy.substTyVars, LMonoTy.substTyVars.map] at h3
  have h4 := Eq.mp (denote_true_iff_of_Denotes (by denotes)) (h3 v)
  rw [classical_decide_eq_true] at h4
  exact h4

/-- Reading a map at a key other than the one just written gives what the map held there. -/
theorem select_update_ne {factory : Lambda.Factory CoreLParams}
    (model : Lambda.Interp factory)
    (hlookup : factory["update"]? = some mapUpdateFunc.func) {K S : LSort}
    (m : SortDenote model.tcInterp K → SortDenote model.tcInterp S)
    {k k' : SortDenote model.tcInterp K} (v : SortDenote model.tcInterp S) (hne : k' ≠ k) :
    selectInterp model K S (updateInterp model K S m k v) k' = selectInterp model K S m k' := by
  have hax := update_axioms_hold model hlookup
  simp only [mapUpdateFunc, polyLitOp, List.forall_mem_cons] at hax
  have h := hax.2.1 (keyTyVars K S) (someFvarVal model) (LExpr.typeCheck_to_HasTypeA rfl)
  have h1 := Eq.mp (denote_true_iff_of_Denotes (by denotes)) h
  rw [classical_decide_eq_true] at h1
  dsimp only [TyDenote, LMonoTy.substTyVars, LMonoTy.substTyVars.map] at h1
  have h2 := Eq.mp (denote_true_iff_of_Denotes (by denotes)) (h1 m)
  rw [classical_decide_eq_true] at h2
  dsimp only [TyDenote, LMonoTy.substTyVars, LMonoTy.substTyVars.map] at h2
  have h3 := Eq.mp (denote_true_iff_of_Denotes (by denotes)) (h2 k')
  rw [classical_decide_eq_true] at h3
  dsimp only [TyDenote, LMonoTy.substTyVars, LMonoTy.substTyVars.map] at h3
  have h4 := Eq.mp (denote_true_iff_of_Denotes (by denotes)) (h3 k)
  rw [classical_decide_eq_true] at h4
  dsimp only [TyDenote, LMonoTy.substTyVars, LMonoTy.substTyVars.map] at h4
  have h5 := Eq.mp (denote_true_iff_of_Denotes (by denotes)) (h4 v)
  have h6 : (bif @decide (k' = k) (Classical.propDecidable _) then true
      else @decide (selectInterp model K S (updateInterp model K S m k v) k' =
        selectInterp model K S m k') (Classical.propDecidable _)) = true := h5
  rw [@decide_eq_false _ (Classical.propDecidable _) hne, Bool.cond_false,
    classical_decide_eq_true] at h6
  exact h6

/-- Reading a map after a write: the value written at the key written, and what the map held
    elsewhere. -/
theorem select_update {factory : Lambda.Factory CoreLParams}
    (model : Lambda.Interp factory)
    (hlookup : factory["update"]? = some mapUpdateFunc.func) {K S : LSort}
    (m : SortDenote model.tcInterp K → SortDenote model.tcInterp S)
      (k : SortDenote model.tcInterp K)
    (v : SortDenote model.tcInterp S) (k' : SortDenote model.tcInterp K)
    [hdec : Decidable (k' = k)] :
    selectInterp model K S (updateInterp model K S m k v) k' =
      if k' = k then v else selectInterp model K S m k' := by
  split
  · next h => rw [h]; exact select_update_same model hlookup m k v
  · exact select_update_ne model hlookup m v ‹_›

/-- The interpretation of `mapConst` on maps from keys of the sort `K` to values of the sort
    `S`. -/
noncomputable abbrev mapConstInterp {factory : Lambda.Factory CoreLParams}
    (model : Lambda.Interp factory) (K S : LSort) :
    SortDenote model.tcInterp S → (SortDenote model.tcInterp K → SortDenote model.tcInterp S) :=
  model.opInterp "mapConst" (.tcons "arrow" [S, .tcons "Map" [K, S]])

/-- **Reading a constant map** gives its value at every key, in every model of a factory
    resolving `mapConst` to Core's built-in function: the axiom of `mapConst`. -/
theorem select_mapConst {factory : Lambda.Factory CoreLParams}
    (model : Lambda.Interp factory)
    (hlookup : factory["mapConst"]? = some mapConstFunc.func) {K S : LSort}
    (d : SortDenote model.tcInterp S) (k : SortDenote model.tcInterp K) :
    selectInterp model K S (mapConstInterp model K S d) k = d := by
  have hmem : "mapConst" ∈ factory := Lambda.FactoryG.getElem?_some_implies_mem hlookup
  have hget : factory["mapConst"]'hmem = mapConstFunc.func :=
    Lambda.FactoryG.getElem?_some_getElem hlookup
  have hax := model.axiomsSatisfied "mapConst" hmem
  rw [hget] at hax
  simp only [mapConstFunc, polyLitOp, List.forall_mem_cons] at hax
  have h := hax.1 (keyTyVars K S) (someFvarVal model) (LExpr.typeCheck_to_HasTypeA rfl)
  have h1 := Eq.mp (denote_true_iff_of_Denotes (by denotes)) h
  rw [classical_decide_eq_true] at h1
  dsimp only [TyDenote, LMonoTy.substTyVars, LMonoTy.substTyVars.map] at h1
  have h2 := Eq.mp (denote_true_iff_of_Denotes (by denotes)) (h1 d)
  rw [classical_decide_eq_true] at h2
  dsimp only [TyDenote, LMonoTy.substTyVars, LMonoTy.substTyVars.map] at h2
  have h3 := Eq.mp (denote_true_iff_of_Denotes (by denotes)) (h2 k)
  rw [classical_decide_eq_true] at h3
  exact h3

/-- The map `m` from keys of the sort `K` to values of the sort `S`, as a value of the runtime
    factory `f`. -/
abbrev keyMapVal (f : Expression.Factory) (K S : LSort)
    (m : SortDenote f.model.tcInterp K → SortDenote f.model.tcInterp S) : Expression.Val :=
  ⟨f.model.tcInterp, .tcons "Map" [K, S], m⟩

/-- `select` applied to a map from keys of a ground type `K` to values of a ground type `V` and
    a key evaluates to the model's interpretation of `select` at them. -/
theorem eval_select {f : Expression.Factory} {m m' m'' : ExpressionMetadata}
    {σ : CoreStore} {e k : Expression.Expr} {K V : LMonoTy} (hK : K.IsGround) (hV : V.IsGround)
    {mv : SortDenote f.model.tcInterp (K.substTyVars f.tyVarVal) →
      SortDenote f.model.tcInterp (V.substTyVars f.tyVarVal)}
    {a : SortDenote f.model.tcInterp (K.substTyVars f.tyVarVal)}
    (he : Expression.eval f σ e =
      some (keyMapVal f (K.substTyVars f.tyVarVal) (V.substTyVars f.tyVarVal) mv))
    (hk : Expression.eval f σ k = some ⟨f.model.tcInterp, K.substTyVars f.tyVarVal, a⟩) :
    Expression.eval f σ
        (.app m (.app m' (.op m'' ⟨"select", ()⟩ (some (keySelectTy K V))) e) k) =
      some ⟨f.model.tcInterp, V.substTyVars f.tyVarVal,
        selectInterp f.model (K.substTyVars f.tyVarVal) (V.substTyVars f.tyVarVal) mv a⟩ :=
  eval_app2_op "select" (a := keyMapTy K V) (b := K) (c := V) (keyMapTy_isGround hK hV)
    hK hV he hk rfl

/-- `update` applied to a map from keys of a ground type `K` to values of a ground type `V`, a
    key and a value of type `V` evaluates to the model's interpretation of `update` at them. -/
theorem eval_update {f : Expression.Factory} {m m₁ m₂ m₃ : ExpressionMetadata}
    {σ : CoreStore} {e k x : Expression.Expr} {K V : LMonoTy} (hK : K.IsGround)
    (hV : V.IsGround)
    {mv : SortDenote f.model.tcInterp (K.substTyVars f.tyVarVal) →
      SortDenote f.model.tcInterp (V.substTyVars f.tyVarVal)}
    {a : SortDenote f.model.tcInterp (K.substTyVars f.tyVarVal)}
    {b : SortDenote f.model.tcInterp (V.substTyVars f.tyVarVal)}
    (he : Expression.eval f σ e =
      some (keyMapVal f (K.substTyVars f.tyVarVal) (V.substTyVars f.tyVarVal) mv))
    (hk : Expression.eval f σ k = some ⟨f.model.tcInterp, K.substTyVars f.tyVarVal, a⟩)
    (hx : Expression.eval f σ x = some ⟨f.model.tcInterp, V.substTyVars f.tyVarVal, b⟩) :
    Expression.eval f σ
        (.app m (.app m₁ (.app m₂ (.op m₃ ⟨"update", ()⟩ (some (keyUpdateTy K V))) e) k) x) =
      some (keyMapVal f (K.substTyVars f.tyVarVal) (V.substTyVars f.tyVarVal)
        (updateInterp f.model (K.substTyVars f.tyVarVal) (V.substTyVars f.tyVarVal) mv a b)) :=
  eval_app3_op "update" (a := keyMapTy K V) (b := K) (c := V) (d := keyMapTy K V)
    (keyMapTy_isGround hK hV) hK hV (keyMapTy_isGround hK hV) he hk hx rfl

end Core

end -- public section
