/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.FactoryOpsEvalProps.MapEvalProps
public import Strata.Languages.Core.Logic.SeparationUsingMapHeap
import all Strata.DL.Lambda.Denote.LExprDenoteCompute
import all Strata.DL.Lambda.Denote.LExprDenote
import all Strata.DL.Lambda.FactoryProps
import all Strata.Languages.Core.Logic.SeparationUsingMapHeap
import all Strata.DL.Lambda.IntBoolFactory

set_option allowUnsafeReducibility true

attribute [local semireducible] Lambda.LExpr.typeCheck

/-! # The separation-logic functions of `Core.Factory` in any model

`Map.split`, `Map.sepConj` and `Map.sepImp` (`Core.Logic.SeparationUsingMapHeap`) have no body,
only an axiom each.
This module reads the axioms in every model of a factory that resolves the functions to Core's,
for maps from keys of a sort `K` to values of a sort `S`:

- `mapSplit_iff_cells`: `Map.split(m, m₁, m₂, d)` holds exactly when every cell is split as the
  axiom says (`mapSplitCell`), the maps read with `select`'s interpretation;
- `mapSepConj_iff_split`: `Map.sepConj(m, P₁, P₂, d)` holds exactly when `Map.split` holds of
  maps satisfying `P₁` and `P₂`;
- `mapSepImp_iff_split`: `Map.sepImp(m, P₁, P₂, d)` holds exactly when every map that
  `Map.split` splits into `m` and a map satisfying `P₁` satisfies `P₂`;
- `eval_mapSplit`: a call of `Map.split` evaluates to its interpretation;
- the laws of a separation algebra, read through `select`: `mapSplit_comm`,
  `mapSplit_functional`, `mapSplit_cancel`, `mapSplit_unit` (with `mapConst(d)` as the unit),
  `mapSplit_empty_iff`, `mapSepConj_comm`, `mapSepConj_mono` and `mapSepConj_emp`, and, in a
  model with every map (`MapComprehension`), `mapSplit_assoc` and `mapSepConj_assoc`.

`Core.Logic.SeparationUsingMapHeapLogic` relates them to the heaps of separation logic.
-/

public section

namespace Core

/-- The interpretation of `Map.split` on maps from keys of the sort `K` to values of the
    sort `S`. -/
noncomputable abbrev mapSplitInterp {factory : Lambda.Factory CoreLParams}
    (model : Lambda.Interp factory) (K S : Lambda.LSort) :
    (Lambda.SortDenote model.tcInterp K → Lambda.SortDenote model.tcInterp S) →
      (Lambda.SortDenote model.tcInterp K → Lambda.SortDenote model.tcInterp S) →
      (Lambda.SortDenote model.tcInterp K → Lambda.SortDenote model.tcInterp S) →
        Lambda.SortDenote model.tcInterp S → Bool :=
  model.opInterp "Map.split" (.tcons "arrow" [.tcons "Map" [K, S], .tcons "arrow"
    [.tcons "Map" [K, S], .tcons "arrow" [.tcons "Map" [K, S], .tcons "arrow" [S, .bool]]]])

/-- The value the axiom of `Map.split` gives a cell holding `x` in `h`, `x₁` in `h1` and `x₂` in
    `h2`, `d` meaning "unallocated". -/
@[expose] noncomputable def mapSplitCell {α : Type} (x x₁ x₂ d : α) : Bool :=
  bif @decide (x₁ = d) (Classical.propDecidable _) then @decide (x = x₂) (Classical.propDecidable _)
  else bif @decide (x₂ = d) (Classical.propDecidable _) then
    @decide (x = x₁) (Classical.propDecidable _)
  else false

/-- In any model, a read `m[i]` of `Map.split`'s axiom, at the key sort `K` and the value
    sort `S`, denotes `select`'s interpretation. -/
private theorem denotes_selectKV {tc : Lambda.TyConstrInterp} {op : Lambda.OpInterp tc}
    {fv : Lambda.FreeVarVal CoreLParams tc} {K S : Lambda.LSort} {Δ : List Lambda.LMonoTy}
    {bv : Lambda.BVarVal tc (keyTyVars K S) Δ} {md : ExpressionMetadata}
    {e₁ e₂ : Expression.Expr}
    {h₁ : Lambda.LExpr.HasTypeA Δ e₁ (.tcons "Map" [.ftvar "k", .ftvar "v"])}
    {h₂ : Lambda.LExpr.HasTypeA Δ e₂ (.ftvar "k")}
    {h : Lambda.LExpr.HasTypeA Δ (.app md (.app md (.op md ⟨"select", ()⟩
      (some (.arrow (.tcons "Map" [.ftvar "k", .ftvar "v"]) (.arrow (.ftvar "k") (.ftvar "v")))))
      e₁) e₂) (.ftvar "v")}
    {m : Lambda.SortDenote tc K → Lambda.SortDenote tc S} {k : Lambda.SortDenote tc K}
    (hd₁ : Lambda.Denotes tc op fv (keyTyVars K S) bv e₁ _ h₁ m)
    (hd₂ : Lambda.Denotes tc op fv (keyTyVars K S) bv e₂ _ h₂ k) :
    Lambda.Denotes tc op fv (keyTyVars K S) bv (.app md (.app md (.op md ⟨"select", ()⟩
      (some (.arrow (.tcons "Map" [.ftvar "k", .ftvar "v"]) (.arrow (.ftvar "k") (.ftvar "v")))))
      e₁) e₂) (.ftvar "v") h
      (op "select" (.tcons "arrow" [.tcons "Map" [K, S], .tcons "arrow" [K, S]]) m k) :=
  Lambda.Denotes.app (h_fn := .app .op h₁) (h_arg := h₂) bv
    (Lambda.Denotes.app (h_fn := .op) (h_arg := h₁) bv Lambda.Denotes.op_ann hd₁) hd₂

/-- A free-variable valuation; the axiom of `Map.split` is closed, so which one does not
    matter. -/
private noncomputable def someFvarVal {factory : Lambda.Factory CoreLParams}
    (model : Lambda.Interp factory) : Lambda.FreeVarVal CoreLParams model.tcInterp :=
  fun _ s => @default _ (@Lambda.SortDenote.instInhabited model.tcInterp model.allInhabited s)

/-- **`Map.split` cell by cell.**  In every model of a factory resolving `Map.split` to Core's
    function, `Map.split(m, m₁, m₂, d)` holds exactly when every cell is split as its axiom
    says (`mapSplitCell`), reading the three maps with `select`'s interpretation. -/
theorem mapSplit_iff_cells {factory : Lambda.Factory CoreLParams}
    (model : Lambda.Interp factory)
    (hlookup : factory["Map.split"]? = some mapSplitFunc.func) (K S : Lambda.LSort)
    (m m₁ m₂ : Lambda.SortDenote model.tcInterp K → Lambda.SortDenote model.tcInterp S)
      (d : Lambda.SortDenote model.tcInterp S) :
    mapSplitInterp model K S m m₁ m₂ d = Bool.true ↔
      ∀ k, mapSplitCell (selectInterp model K S m k) (selectInterp model K S m₁ k)
        (selectInterp model K S m₂ k) d = Bool.true := by
  have hmem : "Map.split" ∈ factory := Lambda.FactoryG.getElem?_some_implies_mem hlookup
  have hget : factory["Map.split"]'hmem = mapSplitFunc.func :=
    Lambda.FactoryG.getElem?_some_getElem hlookup
  have hax := model.axiomsSatisfied "Map.split" hmem
  rw [hget] at hax
  simp only [mapSplitFunc, Lambda.polyUneval, List.forall_mem_cons] at hax
  have h := hax.1 (keyTyVars K S) (someFvarVal model) (Lambda.LExpr.typeCheck_to_HasTypeA rfl)
  have h1 := Eq.mp (Lambda.denote_true_iff_of_Denotes (by denotes)) h
  rw [Lambda.classical_decide_eq_true] at h1
  have h2 := Eq.mp (Lambda.denote_true_iff_of_Denotes (by denotes)) (h1 m)
  rw [Lambda.classical_decide_eq_true] at h2
  have h3 := Eq.mp (Lambda.denote_true_iff_of_Denotes (by denotes)) (h2 m₁)
  rw [Lambda.classical_decide_eq_true] at h3
  have h4 := Eq.mp (Lambda.denote_true_iff_of_Denotes (by denotes)) (h3 m₂)
  rw [Lambda.classical_decide_eq_true] at h4
  -- The axiom at the three maps and `d`: `Map.split(m, m₁, m₂, d)` is whether every cell is
  -- split.
  have h5 := Eq.mp (Lambda.denote_true_iff_of_Denotes (by denotes)) (h4 d)
  rw [Lambda.classical_decide_eq_true] at h5
  change mapSplitInterp model K S m m₁ m₂ d = _ at h5
  rw [h5, Lambda.classical_decide_eq_true]
  refine forall_congr' fun k => Iff.of_eq (Lambda.denote_true_iff_of_Denotes ?_)
  unfold mapSplitCell
  repeat (any_goals (first
    | exact Lambda.LExpr.typeCheck_to_HasTypeA rfl
    | apply denotes_selectKV
    | apply Lambda.Denotes.eq_decide (τ := .ftvar "v")
    | denotes_step))

/-- `Map.split` applied to three maps from keys of a ground type `K` to values of a ground type
    `V` and a value of type `V` evaluates to its interpretation at them. -/
theorem eval_mapSplit {f : Expression.Factory} {m m₁ m₂ m₃ m₄ : ExpressionMetadata}
    {σ : CoreStore} {e e₁ e₂ e₃ : Expression.Expr} {K V : Lambda.LMonoTy} (hK : K.IsGround)
    (hV : V.IsGround)
    {mv mv₁ mv₂ : Lambda.SortDenote f.model.tcInterp (K.substTyVars f.tyVarVal) →
      Lambda.SortDenote f.model.tcInterp (V.substTyVars f.tyVarVal)}
    {d : Lambda.SortDenote f.model.tcInterp (V.substTyVars f.tyVarVal)}
    (he : Expression.eval f σ e = some (keyMapVal f (K.substTyVars f.tyVarVal)
      (V.substTyVars f.tyVarVal) mv))
    (he₁ : Expression.eval f σ e₁ = some (keyMapVal f (K.substTyVars f.tyVarVal)
      (V.substTyVars f.tyVarVal) mv₁))
    (he₂ : Expression.eval f σ e₂ = some (keyMapVal f (K.substTyVars f.tyVarVal)
      (V.substTyVars f.tyVarVal) mv₂))
    (he₃ : Expression.eval f σ e₃ = some ⟨f.model.tcInterp, V.substTyVars f.tyVarVal, d⟩) :
    Expression.eval f σ
        (.app m (.app m₁ (.app m₂ (.app m₃ (.op m₄ ⟨"Map.split", ()⟩ (some (mapSplitTy K V))) e)
          e₁) e₂) e₃) =
      some (Lambda.SemValue.ofBool f.model.tcInterp
        (mapSplitInterp f.model (K.substTyVars f.tyVarVal) (V.substTyVars f.tyVarVal) mv mv₁ mv₂
          d)) :=
  eval_app4_op "Map.split" (a := keyMapTy K V) (b := keyMapTy K V) (c := keyMapTy K V)
    (d := V) (e := .bool) (keyMapTy_isGround hK hV) (keyMapTy_isGround hK hV)
    (keyMapTy_isGround hK hV) hV rfl he he₁ he₂ he₃ rfl

/-- The interpretation of `Map.sepConj` on maps from keys of the sort `K` to values of the
    sort `S`. -/
noncomputable abbrev mapSepConjInterp {factory : Lambda.Factory CoreLParams}
    (model : Lambda.Interp factory) (K S : Lambda.LSort) :
    (Lambda.SortDenote model.tcInterp K → Lambda.SortDenote model.tcInterp S) →
      ((Lambda.SortDenote model.tcInterp K → Lambda.SortDenote model.tcInterp S) → Bool) →
      ((Lambda.SortDenote model.tcInterp K → Lambda.SortDenote model.tcInterp S) → Bool) →
      Lambda.SortDenote model.tcInterp S → Bool :=
  model.opInterp "Map.sepConj" (.tcons "arrow" [.tcons "Map" [K, S], .tcons "arrow"
    [.tcons "arrow" [.tcons "Map" [K, S], .bool], .tcons "arrow"
      [.tcons "arrow" [.tcons "Map" [K, S], .bool], .tcons "arrow" [S, .bool]]]])

/-- **`Map.sepConj` through `Map.split`.**  In every model of a factory resolving `Map.sepConj`
    to Core's function and interpreting `Bool.And` as conjunction, `Map.sepConj(m, P₁, P₂, d)`
    holds exactly when `Map.split(m, m₁, m₂, d)` holds of maps `m₁` satisfying `P₁` and `m₂`
    satisfying `P₂`. -/
theorem mapSepConj_iff_split {factory : Lambda.Factory CoreLParams}
    (model : Lambda.Interp factory)
    (hsep : factory["Map.sepConj"]? = some mapSepConjFunc.func)
    (hand : ∀ a b : Bool,
      (model.opInterp "Bool.And" (Lambda.LSort.mkArrow .bool [.bool, .bool]) a b : Bool) =
        (a && b))
    (K S : Lambda.LSort) (m : Lambda.SortDenote model.tcInterp K →
      Lambda.SortDenote model.tcInterp S)
    (P₁ P₂ : (Lambda.SortDenote model.tcInterp K → Lambda.SortDenote model.tcInterp S) → Bool)
    (d : Lambda.SortDenote model.tcInterp S) :
    mapSepConjInterp model K S m P₁ P₂ d = Bool.true ↔
      ∃ m₁ m₂, mapSplitInterp model K S m m₁ m₂ d = Bool.true ∧
        P₁ m₁ = Bool.true ∧ P₂ m₂ = Bool.true := by
  have hmem : "Map.sepConj" ∈ factory := Lambda.FactoryG.getElem?_some_implies_mem hsep
  have hget : factory["Map.sepConj"]'hmem = mapSepConjFunc.func :=
    Lambda.FactoryG.getElem?_some_getElem hsep
  have hax := model.axiomsSatisfied "Map.sepConj" hmem
  rw [hget] at hax
  simp only [mapSepConjFunc, Lambda.polyUneval, List.forall_mem_cons] at hax
  have h := hax.1 (keyTyVars K S) (someFvarVal model) (Lambda.LExpr.typeCheck_to_HasTypeA rfl)
  have h1 := Eq.mp (Lambda.denote_true_iff_of_Denotes (by denotes)) h
  rw [Lambda.classical_decide_eq_true] at h1
  have h2 := Eq.mp (Lambda.denote_true_iff_of_Denotes (by denotes)) (h1 m)
  rw [Lambda.classical_decide_eq_true] at h2
  have h3 := Eq.mp (Lambda.denote_true_iff_of_Denotes (by denotes)) (h2 P₁)
  rw [Lambda.classical_decide_eq_true] at h3
  have h4 := Eq.mp (Lambda.denote_true_iff_of_Denotes (by denotes)) (h3 P₂)
  rw [Lambda.classical_decide_eq_true] at h4
  -- The axiom at `m`, `P₁`, `P₂` and `d`: `Map.sepConj(m, P₁, P₂, d)` is whether two maps split
  -- `m` and satisfy `P₁` and `P₂`.
  have h5 := Eq.mp (Lambda.denote_true_iff_of_Denotes (by denotes)) (h4 d)
  rw [Lambda.classical_decide_eq_true] at h5
  change mapSepConjInterp model K S m P₁ P₂ d = _ at h5
  rw [h5, Lambda.classical_decide_eq_true]
  refine exists_congr fun (m₁ : Lambda.SortDenote model.tcInterp K →
    Lambda.SortDenote model.tcInterp S) => ?_
  refine Iff.trans (Iff.of_eq (Lambda.denote_true_iff_of_Denotes (by denotes))) ?_
  rw [Lambda.classical_decide_eq_true]
  refine exists_congr fun (m₂ : Lambda.SortDenote model.tcInterp K →
    Lambda.SortDenote model.tcInterp S) => ?_
  refine Iff.trans (Iff.of_eq (Lambda.denote_true_iff_of_Denotes (by
    repeat (any_goals (first
      | exact Lambda.LExpr.typeCheck_to_HasTypeA rfl
      | denotes_step))))) ?_
  change (model.opInterp "Bool.And" (Lambda.LSort.mkArrow .bool [.bool, .bool])
    (model.opInterp "Bool.And" (Lambda.LSort.mkArrow .bool [.bool, .bool])
      (mapSplitInterp model K S m m₁ m₂ d) (P₁ m₁)) (P₂ m₂) : Bool) = Bool.true ↔ _
  rw [hand, hand]
  show ((mapSplitInterp model K S m m₁ m₂ d && P₁ m₁ && P₂ m₂ : Bool) = Bool.true) ↔ _
  rw [Bool.and_eq_true, Bool.and_eq_true, and_assoc]


/-- The interpretation of `Map.sepImp` on maps from keys of the sort `K` to values of the
    sort `S`. -/
noncomputable abbrev mapSepImpInterp {factory : Lambda.Factory CoreLParams}
    (model : Lambda.Interp factory) (K S : Lambda.LSort) :
    (Lambda.SortDenote model.tcInterp K → Lambda.SortDenote model.tcInterp S) →
      ((Lambda.SortDenote model.tcInterp K → Lambda.SortDenote model.tcInterp S) → Bool) →
      ((Lambda.SortDenote model.tcInterp K → Lambda.SortDenote model.tcInterp S) → Bool) →
      Lambda.SortDenote model.tcInterp S → Bool :=
  model.opInterp "Map.sepImp" (.tcons "arrow" [.tcons "Map" [K, S], .tcons "arrow"
    [.tcons "arrow" [.tcons "Map" [K, S], .bool], .tcons "arrow"
      [.tcons "arrow" [.tcons "Map" [K, S], .bool], .tcons "arrow" [S, .bool]]]])

/-- **`Map.sepImp` through `Map.split`.**  In every model of a factory resolving `Map.sepImp`
    to Core's function and interpreting `Bool.And` as conjunction and `Bool.Implies` as
    implication, `Map.sepImp(m, P₁, P₂, d)` holds exactly when every map `m₂` that
    `Map.split(m₂, m, m₁, d)` splits into `m` and a map `m₁` satisfying `P₁` satisfies `P₂`. -/
theorem mapSepImp_iff_split {factory : Lambda.Factory CoreLParams}
    (model : Lambda.Interp factory)
    (hwand : factory["Map.sepImp"]? = some mapSepImpFunc.func)
    (hand : ∀ a b : Bool,
      (model.opInterp "Bool.And" (Lambda.LSort.mkArrow .bool [.bool, .bool]) a b : Bool) =
        (a && b))
    (himp : ∀ a b : Bool,
      (model.opInterp "Bool.Implies" (Lambda.LSort.mkArrow .bool [.bool, .bool]) a b : Bool) =
        (!a || b))
    (K S : Lambda.LSort) (m : Lambda.SortDenote model.tcInterp K →
      Lambda.SortDenote model.tcInterp S)
    (P₁ P₂ : (Lambda.SortDenote model.tcInterp K → Lambda.SortDenote model.tcInterp S) → Bool)
    (d : Lambda.SortDenote model.tcInterp S) :
    mapSepImpInterp model K S m P₁ P₂ d = Bool.true ↔
      ∀ m₁ m₂, mapSplitInterp model K S m₂ m m₁ d = Bool.true →
        P₁ m₁ = Bool.true → P₂ m₂ = Bool.true := by
  have hmem : "Map.sepImp" ∈ factory := Lambda.FactoryG.getElem?_some_implies_mem hwand
  have hget : factory["Map.sepImp"]'hmem = mapSepImpFunc.func :=
    Lambda.FactoryG.getElem?_some_getElem hwand
  have hax := model.axiomsSatisfied "Map.sepImp" hmem
  rw [hget] at hax
  simp only [mapSepImpFunc, Lambda.polyUneval, List.forall_mem_cons] at hax
  have h := hax.1 (keyTyVars K S) (someFvarVal model) (Lambda.LExpr.typeCheck_to_HasTypeA rfl)
  have h1 := Eq.mp (Lambda.denote_true_iff_of_Denotes (by denotes)) h
  rw [Lambda.classical_decide_eq_true] at h1
  have h2 := Eq.mp (Lambda.denote_true_iff_of_Denotes (by denotes)) (h1 m)
  rw [Lambda.classical_decide_eq_true] at h2
  have h3 := Eq.mp (Lambda.denote_true_iff_of_Denotes (by denotes)) (h2 P₁)
  rw [Lambda.classical_decide_eq_true] at h3
  have h4 := Eq.mp (Lambda.denote_true_iff_of_Denotes (by denotes)) (h3 P₂)
  rw [Lambda.classical_decide_eq_true] at h4
  -- The axiom at `m`, `P₁`, `P₂` and `d`: `Map.sepImp(m, P₁, P₂, d)` is whether every map that
  -- splits into `m` and a map satisfying `P₁` satisfies `P₂`.
  have h5 := Eq.mp (Lambda.denote_true_iff_of_Denotes (by denotes)) (h4 d)
  rw [Lambda.classical_decide_eq_true] at h5
  change mapSepImpInterp model K S m P₁ P₂ d = _ at h5
  rw [h5, Lambda.classical_decide_eq_true]
  refine forall_congr' fun (m₁ : Lambda.SortDenote model.tcInterp K →
    Lambda.SortDenote model.tcInterp S) => ?_
  refine Iff.trans (Iff.of_eq (Lambda.denote_true_iff_of_Denotes (by denotes))) ?_
  rw [Lambda.classical_decide_eq_true]
  refine forall_congr' fun (m₂ : Lambda.SortDenote model.tcInterp K →
    Lambda.SortDenote model.tcInterp S) => ?_
  refine Iff.trans (Iff.of_eq (Lambda.denote_true_iff_of_Denotes (by
    repeat (any_goals (first
      | exact Lambda.LExpr.typeCheck_to_HasTypeA rfl
      | denotes_step))))) ?_
  change (model.opInterp "Bool.Implies" (Lambda.LSort.mkArrow .bool [.bool, .bool])
    (model.opInterp "Bool.And" (Lambda.LSort.mkArrow .bool [.bool, .bool])
      (mapSplitInterp model K S m₂ m m₁ d) (P₁ m₁)) (P₂ m₂) : Bool) = Bool.true ↔ _
  rw [hand, himp]
  cases mapSplitInterp model K S m₂ m m₁ d <;> cases P₁ m₁ <;> cases P₂ m₂ <;> simp <;> rfl

/-! ## The laws of a separation algebra

`Map.split` and `Map.sepConj` obey the laws of a separation algebra, read through `select`
(two maps that `select` reads alike are not known to be equal). Associativity needs a map
holding the join of two disjoint maps; a model need not have one, since its `select` is only
constrained by the axioms, so associativity is proved for models that have every map
(`MapComprehension`). The unit is the constant map `mapConst(d)` (`select_mapConst`). -/

/-- A cell of `Map.split`: unallocated in `h1`, and `h` holds what `h2` holds; or allocated in
    `h1`, unallocated in `h2`, and `h` holds what `h1` holds. -/
theorem mapSplitCell_eq_true {α : Type} {x x₁ x₂ d : α} :
    mapSplitCell x x₁ x₂ d = Bool.true ↔ (x₁ = d ∧ x = x₂) ∨ (x₁ ≠ d ∧ x₂ = d ∧ x = x₁) := by
  unfold mapSplitCell
  by_cases h₁ : x₁ = d
  · rw [@decide_eq_true _ (Classical.propDecidable _) h₁, Bool.cond_true,
      Lambda.classical_decide_eq_true]
    exact ⟨fun h => .inl ⟨h₁, h⟩, fun h => h.elim And.right fun h => absurd h₁ h.1⟩
  · rw [@decide_eq_false _ (Classical.propDecidable _) h₁, Bool.cond_false]
    by_cases h₂ : x₂ = d
    · rw [@decide_eq_true _ (Classical.propDecidable _) h₂, Bool.cond_true,
        Lambda.classical_decide_eq_true]
      exact ⟨fun h => .inr ⟨h₁, h₂, h⟩, fun h => h.elim (fun h => absurd h.1 h₁) (·.2.2)⟩
    · rw [@decide_eq_false _ (Classical.propDecidable _) h₂, Bool.cond_false]
      exact ⟨fun h => absurd h Bool.false_ne_true,
        fun h => h.elim (fun h => absurd h.1 h₁) fun h => absurd h.2.1 h₂⟩

/-- A cell splits into two parts exactly when it splits into them in the other order. -/
private theorem mapSplitCell_comm {α : Type} {x x₁ x₂ d : α} :
    mapSplitCell x x₁ x₂ d = Bool.true ↔ mapSplitCell x x₂ x₁ d = Bool.true := by
  rw [mapSplitCell_eq_true, mapSplitCell_eq_true]
  by_cases h₁ : x₁ = d <;> by_cases h₂ : x₂ = d <;> simp_all

/-- A model has every map from keys of the sort `K` to values of the sort `S`: every
    function is what `select` reads off some map. -/
@[expose] def MapComprehension {factory : Lambda.Factory CoreLParams}
    (model : Lambda.Interp factory) (K S : Lambda.LSort) : Prop :=
  ∀ g : Lambda.SortDenote model.tcInterp K → Lambda.SortDenote model.tcInterp S,
    ∃ m : Lambda.SortDenote model.tcInterp K → Lambda.SortDenote model.tcInterp S, ∀ k,
      selectInterp model K S m k = g k

section Laws

variable {factory : Lambda.Factory CoreLParams} (model : Lambda.Interp factory)
  (hsplit : factory["Map.split"]? = some mapSplitFunc.func) {K S : Lambda.LSort}

include hsplit

/-- **`Map.split` is commutative.** -/
theorem mapSplit_comm (m m₁ m₂ : Lambda.SortDenote model.tcInterp K →
  Lambda.SortDenote model.tcInterp S)
    (d : Lambda.SortDenote model.tcInterp S) :
    mapSplitInterp model K S m m₁ m₂ d = Bool.true ↔
      mapSplitInterp model K S m m₂ m₁ d = Bool.true := by
  rw [mapSplit_iff_cells model hsplit, mapSplit_iff_cells model hsplit]
  exact forall_congr' fun _ => mapSplitCell_comm

/-- **The join is determined**: two maps split into the same parts hold the same cells. -/
theorem mapSplit_functional {m m' m₁ m₂ : Lambda.SortDenote model.tcInterp K →
  Lambda.SortDenote model.tcInterp S}
    {d : Lambda.SortDenote model.tcInterp S}
    (h : mapSplitInterp model K S m m₁ m₂ d = Bool.true)
    (h' : mapSplitInterp model K S m' m₁ m₂ d = Bool.true)
      (k : Lambda.SortDenote model.tcInterp K) :
    selectInterp model K S m k = selectInterp model K S m' k := by
  have c := mapSplitCell_eq_true.mp ((mapSplit_iff_cells model hsplit _ _ _ _ _ _).mp h k)
  have c' := mapSplitCell_eq_true.mp ((mapSplit_iff_cells model hsplit _ _ _ _ _ _).mp h' k)
  rcases c with ⟨h₁, hx⟩ | ⟨h₁, -, hx⟩ <;> rcases c' with ⟨h₁', hx'⟩ | ⟨h₁', -, hx'⟩
  · rw [hx, hx']
  · exact absurd h₁ h₁'
  · exact absurd h₁' h₁
  · rw [hx, hx']

/-- **`Map.split` is cancellative**: the part beside a given one is determined. -/
theorem mapSplit_cancel {m m₁ m₂ m₂' : Lambda.SortDenote model.tcInterp K →
  Lambda.SortDenote model.tcInterp S}
    {d : Lambda.SortDenote model.tcInterp S}
    (h : mapSplitInterp model K S m m₁ m₂ d = Bool.true)
    (h' : mapSplitInterp model K S m m₁ m₂' d = Bool.true)
      (k : Lambda.SortDenote model.tcInterp K) :
    selectInterp model K S m₂ k = selectInterp model K S m₂' k := by
  have c := mapSplitCell_eq_true.mp ((mapSplit_iff_cells model hsplit _ _ _ _ _ _).mp h k)
  have c' := mapSplitCell_eq_true.mp ((mapSplit_iff_cells model hsplit _ _ _ _ _ _).mp h' k)
  rcases c with ⟨h₁, hx⟩ | ⟨h₁, h₂, -⟩ <;> rcases c' with ⟨h₁', hx'⟩ | ⟨h₁', h₂', -⟩
  · rw [← hx, ← hx']
  · exact absurd h₁ h₁'
  · exact absurd h₁' h₁
  · rw [h₂, h₂']

/-- **The unit**: a map splits into itself and the constant map `mapConst(d)`, in every model of
    a factory resolving `mapConst` to Core's function. -/
theorem mapSplit_unit (hconst : factory["mapConst"]? = some mapConstFunc.func)
    (m : Lambda.SortDenote model.tcInterp K → Lambda.SortDenote model.tcInterp S)
      (d : Lambda.SortDenote model.tcInterp S) :
    mapSplitInterp model K S m m (mapConstInterp model K S d) d = Bool.true := by
  refine (mapSplit_iff_cells model hsplit _ _ _ _ _ _).mpr fun k => ?_
  rw [select_mapConst model hconst, mapSplitCell_eq_true]
  by_cases h : selectInterp model K S m k = d
  · exact .inl ⟨h, h⟩
  · exact .inr ⟨h, rfl, rfl⟩

/-- **Splitting off an empty map**: a map splits into `m₁` and a map allocating nothing exactly
    when it holds the cells of `m₁`. -/
theorem mapSplit_empty_iff {m m₁ e : Lambda.SortDenote model.tcInterp K →
  Lambda.SortDenote model.tcInterp S}
    {d : Lambda.SortDenote model.tcInterp S} (he : ∀ k, selectInterp model K S e k = d) :
    mapSplitInterp model K S m m₁ e d = Bool.true ↔
      ∀ k, selectInterp model K S m k = selectInterp model K S m₁ k := by
  rw [mapSplit_iff_cells model hsplit]
  refine forall_congr' fun k => ?_
  rw [mapSplitCell_eq_true, he]
  by_cases h₁ : selectInterp model K S m₁ k = d
  · rw [h₁]; simp
  · simp [h₁]

/-- **`Map.split` is associative**, in a model that has every map: a map split into `m₁₂` and
    `m₃`, with `m₁₂` split into `m₁` and `m₂`, splits into `m₁` and a map `m₂₃` split into `m₂`
    and `m₃`. -/
theorem mapSplit_assoc (hcomp : MapComprehension model K S)
    {m m₁₂ m₁ m₂ m₃ : Lambda.SortDenote model.tcInterp K → Lambda.SortDenote model.tcInterp S}
    {d : Lambda.SortDenote model.tcInterp S}
    (h : mapSplitInterp model K S m m₁₂ m₃ d = Bool.true)
    (h₁₂ : mapSplitInterp model K S m₁₂ m₁ m₂ d = Bool.true) :
    ∃ m₂₃, mapSplitInterp model K S m m₁ m₂₃ d = Bool.true ∧
      mapSplitInterp model K S m₂₃ m₂ m₃ d = Bool.true := by
  classical
  obtain ⟨m₂₃, hm⟩ := hcomp fun k =>
    if selectInterp model K S m₂ k = d then selectInterp model K S m₃ k else selectInterp model K S
      m₂ k
  refine ⟨m₂₃, (mapSplit_iff_cells model hsplit _ _ _ _ _ _).mpr fun k => ?_,
    (mapSplit_iff_cells model hsplit _ _ _ _ _ _).mpr fun k => ?_⟩ <;>
  · have c := mapSplitCell_eq_true.mp ((mapSplit_iff_cells model hsplit _ _ _ _ _ _).mp h k)
    have c₁₂ := mapSplitCell_eq_true.mp ((mapSplit_iff_cells model hsplit _ _ _ _ _ _).mp h₁₂ k)
    rw [mapSplitCell_eq_true, hm]
    by_cases h₂ : selectInterp model K S m₂ k = d <;>
      simp only [h₂, ↓reduceIte] <;> grind

/-- **`Map.sepConj` is commutative**, in every model of a factory resolving `Map.sepConj` to
    Core's function and interpreting `Bool.And` as conjunction. -/
theorem mapSepConj_comm (hsep : factory["Map.sepConj"]? = some mapSepConjFunc.func)
    (hand : ∀ a b : Bool,
      (model.opInterp "Bool.And" (Lambda.LSort.mkArrow .bool [.bool, .bool]) a b : Bool) =
        (a && b))
    (m : Lambda.SortDenote model.tcInterp K → Lambda.SortDenote model.tcInterp S)
    (P₁ P₂ : (Lambda.SortDenote model.tcInterp K → Lambda.SortDenote model.tcInterp S) → Bool)
    (d : Lambda.SortDenote model.tcInterp S) :
    mapSepConjInterp model K S m P₁ P₂ d = Bool.true ↔
      mapSepConjInterp model K S m P₂ P₁ d = Bool.true := by
  rw [mapSepConj_iff_split model hsep hand, mapSepConj_iff_split model hsep hand]
  exact ⟨fun ⟨m₁, m₂, hs, h₁, h₂⟩ => ⟨m₂, m₁, (mapSplit_comm model hsplit _ _ _ _).mp hs, h₂, h₁⟩,
    fun ⟨m₁, m₂, hs, h₁, h₂⟩ => ⟨m₂, m₁, (mapSplit_comm model hsplit _ _ _ _).mp hs, h₂, h₁⟩⟩

/-- **`Map.sepConj` is associative**, in a model that has every map. -/
theorem mapSepConj_assoc (hsep : factory["Map.sepConj"]? = some mapSepConjFunc.func)
    (hand : ∀ a b : Bool,
      (model.opInterp "Bool.And" (Lambda.LSort.mkArrow .bool [.bool, .bool]) a b : Bool) =
        (a && b))
    (hcomp : MapComprehension model K S) (m : Lambda.SortDenote model.tcInterp K →
      Lambda.SortDenote model.tcInterp S)
    (P₁ P₂ P₃ : (Lambda.SortDenote model.tcInterp K → Lambda.SortDenote model.tcInterp S) → Bool)
    (d : Lambda.SortDenote model.tcInterp S)
    (h : mapSepConjInterp model K S m (fun m₁₂ => mapSepConjInterp model K S m₁₂ P₁ P₂ d) P₃ d =
      Bool.true) :
    mapSepConjInterp model K S m P₁ (fun m₂₃ => mapSepConjInterp model K S m₂₃ P₂ P₃ d) d =
      Bool.true := by
  obtain ⟨m₁₂, m₃, hs, h₁₂, h₃⟩ := (mapSepConj_iff_split model hsep hand _ _ _ _ _ _).mp h
  obtain ⟨m₁, m₂, hs₁₂, h₁, h₂⟩ := (mapSepConj_iff_split model hsep hand _ _ _ _ _ _).mp h₁₂
  obtain ⟨m₂₃, hs', hs₂₃⟩ := mapSplit_assoc model hsplit hcomp hs hs₁₂
  exact (mapSepConj_iff_split model hsep hand _ _ _ _ _ _).mpr ⟨m₁, m₂₃, hs', h₁,
    (mapSepConj_iff_split model hsep hand _ _ _ _ _ _).mpr ⟨m₂, m₃, hs₂₃, h₂, h₃⟩⟩

omit hsplit in
/-- **`Map.sepConj` is monotone** in its two predicates. -/
theorem mapSepConj_mono (hsep : factory["Map.sepConj"]? = some mapSepConjFunc.func)
    (hand : ∀ a b : Bool,
      (model.opInterp "Bool.And" (Lambda.LSort.mkArrow .bool [.bool, .bool]) a b : Bool) =
        (a && b))
    {m : Lambda.SortDenote model.tcInterp K → Lambda.SortDenote model.tcInterp S}
    {P₁ P₂ Q₁ Q₂ : (Lambda.SortDenote model.tcInterp K → Lambda.SortDenote model.tcInterp S) → Bool}
    {d : Lambda.SortDenote model.tcInterp S}
    (h₁ : ∀ m', P₁ m' = Bool.true → Q₁ m' = Bool.true)
    (h₂ : ∀ m', P₂ m' = Bool.true → Q₂ m' = Bool.true)
    (h : mapSepConjInterp model K S m P₁ P₂ d = Bool.true) :
    mapSepConjInterp model K S m Q₁ Q₂ d = Bool.true := by
  obtain ⟨m₁, m₂, hs, hp₁, hp₂⟩ := (mapSepConj_iff_split model hsep hand _ _ _ _ _ _).mp h
  exact (mapSepConj_iff_split model hsep hand _ _ _ _ _ _).mpr ⟨m₁, m₂, hs, h₁ _ hp₁, h₂ _ hp₂⟩

/-- **The unit of `Map.sepConj`**: `Map.sepConj(m, P, emp, d)`, with `emp` the maps allocating
    nothing, holds exactly when `P` holds of a map holding the cells of `m`, in every model of a
    factory resolving `mapConst` to Core's function. -/
theorem mapSepConj_emp (hsep : factory["Map.sepConj"]? = some mapSepConjFunc.func)
    (hand : ∀ a b : Bool,
      (model.opInterp "Bool.And" (Lambda.LSort.mkArrow .bool [.bool, .bool]) a b : Bool) =
        (a && b))
    (hconst : factory["mapConst"]? = some mapConstFunc.func)
    (m : Lambda.SortDenote model.tcInterp K → Lambda.SortDenote model.tcInterp S)
    (P : (Lambda.SortDenote model.tcInterp K → Lambda.SortDenote model.tcInterp S) → Bool)
    (d : Lambda.SortDenote model.tcInterp S) :
    mapSepConjInterp model K S m P
        (fun e => @decide (∀ k, selectInterp model K S e k = d) (Classical.propDecidable _)) d =
      Bool.true ↔
      ∃ m₁, P m₁ = Bool.true ∧ ∀ k, selectInterp model K S m k = selectInterp model K S m₁ k := by
  rw [mapSepConj_iff_split model hsep hand]
  constructor
  · rintro ⟨m₁, e, hs, hp, he⟩
    rw [Lambda.classical_decide_eq_true] at he
    exact ⟨m₁, hp, (mapSplit_empty_iff model hsplit he).mp hs⟩
  · rintro ⟨m₁, hp, hm⟩
    have he : ∀ k, selectInterp model K S (mapConstInterp model K S d) k = d :=
      select_mapConst model hconst d
    exact ⟨m₁, mapConstInterp model K S d, (mapSplit_empty_iff model hsplit he).mpr hm, hp,
      (Lambda.classical_decide_eq_true).mpr he⟩

end Laws

end Core

end -- public section
