/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Lambda.LConstData
import all Strata.DL.Lambda.LExpr

/-! # Properties of `ctorsIn` expressions

Properties of `LExpr.CtorsIn` and `LConst.ctorsIn` (`LConstData.lean`).

- `LExpr.ctorsIn_iff` — `LExpr.ctorsIn` decides `LExpr.CtorsIn`.
- `LConst.ctorsIn_of_hasData_false`, `LExpr.ctorsIn_of_hasData_false` — a constant, or an
  expression, with no datatype value is `ctorsIn` in every factory.
- `FactoryG.exists_of_isGroundConstr` — a ground constructor is a constructor function of the
  factory whose signature, with every type variable read as one sort, is that signature.
- `LConst.isGroundConstr_of_mem_dataOps` — the operators of the datatype values in a constant
  `ctorsIn` in a factory name its ground constructors.
-/

namespace Lambda

public section

variable {T : LExprParams} {L I : Type} [LocShape T.mono L I] [LawfulLocShape T.mono L I]

/-- `LExpr.ctorsIn` decides `LExpr.CtorsIn`. -/
theorem LExpr.ctorsIn_iff (F : Factory T) (e : LExpr T.mono L) :
    e.ctorsIn F = true ↔ e.CtorsIn F := by
  simp [LExpr.ctorsIn, LExpr.CtorsIn]

/-! ### `ctorsIn` of each expression form -/

/-- A constant expression is `ctorsIn` when its constant is. -/
theorem LExpr.ctorsIn_const {F : Factory T} {m : T.Metadata} {c : LConst} :
    (LExpr.const m c : LExpr T.mono L).CtorsIn F ↔ c.ctorsIn F = true := by
  simp [LExpr.CtorsIn]

/-- An operator holds no constant. -/
theorem LExpr.ctorsIn_op {F : Factory T} {m : T.Metadata} {o : T.Identifier}
    {ty : Option LMonoTy} : (LExpr.op m o ty : LExpr T.mono L).CtorsIn F := by
  simp [LExpr.CtorsIn]

/-- A read is `ctorsIn` when the expressions inside its location are. -/
theorem LExpr.ctorsIn_read {F : Factory T} {m : T.Metadata} {x : L}
    {ty : Option LMonoTy}
    (h : ∀ c ∈ LocShape.children (T := T.mono) (I := I) x, c.CtorsIn F) :
    (LExpr.read m x ty : LExpr T.mono L).CtorsIn F := by
  intro c hc
  simp only [LExpr.getConsts, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists] at hc
  obtain ⟨e, he, hc⟩ := hc
  exact h e he c hc

/-- A read of a variable holds no constant. -/
theorem LExpr.ctorsIn_readVar {F : Factory T} {m : T.Metadata} {I : Type} {x : Identifier I}
    {ty : Option LMonoTy} : (LExpr.read m x ty : LExpr T.mono (Identifier I)).CtorsIn F := by
  simp [LExpr.CtorsIn]

/-- A bound variable holds no constant. -/
theorem LExpr.ctorsIn_bvar {F : Factory T} {m : T.Metadata} {i : Nat} :
    (LExpr.bvar m i : LExpr T.mono L).CtorsIn F := by
  simp [LExpr.CtorsIn]

/-- An abstraction is `ctorsIn` when its body is. -/
theorem LExpr.ctorsIn_abs {F : Factory T} {m : T.Metadata} {n : String}
    {ty : Option LMonoTy} {b : LExpr T.mono L} :
    (LExpr.abs m n ty b).CtorsIn F ↔ b.CtorsIn F := by
  simp [LExpr.CtorsIn]

/-- A quantifier is `ctorsIn` when its trigger and its body are. -/
theorem LExpr.ctorsIn_quant {F : Factory T} {m : T.Metadata} {k : QuantifierKind}
    {n : String} {ty : Option LMonoTy} {tr b : LExpr T.mono L} :
    (LExpr.quant m k n ty tr b).CtorsIn F ↔ tr.CtorsIn F ∧ b.CtorsIn F := by
  simp [LExpr.CtorsIn, or_imp, forall_and]

/-- An application is `ctorsIn` when its function and its argument are. -/
theorem LExpr.ctorsIn_app {F : Factory T} {m : T.Metadata} {f a : LExpr T.mono L} :
    (LExpr.app m f a).CtorsIn F ↔ f.CtorsIn F ∧ a.CtorsIn F := by
  simp [LExpr.CtorsIn, or_imp, forall_and]

/-- A conditional is `ctorsIn` when its condition and its branches are. -/
theorem LExpr.ctorsIn_ite {F : Factory T} {m : T.Metadata} {c t e : LExpr T.mono L} :
    (LExpr.ite m c t e).CtorsIn F ↔
      c.CtorsIn F ∧ t.CtorsIn F ∧ e.CtorsIn F := by
  simp [LExpr.CtorsIn, or_imp, forall_and]

/-- An equation is `ctorsIn` when its two sides are. -/
theorem LExpr.ctorsIn_eq {F : Factory T} {m : T.Metadata} {a b : LExpr T.mono L} :
    (LExpr.eq m a b).CtorsIn F ↔ a.CtorsIn F ∧ b.CtorsIn F := by
  simp [LExpr.CtorsIn, or_imp, forall_and]

/-- A function applied to arguments (`LExpr.mkApp`) is `ctorsIn` when the function and the
    arguments are. -/
theorem LExpr.ctorsIn_mkApp {F : Factory T} (m : T.Metadata) :
    ∀ {f : LExpr T.mono L} {as : List (LExpr T.mono L)}, f.CtorsIn F →
      (∀ a ∈ as, a.CtorsIn F) → (f.mkApp m as).CtorsIn F
  | _, [], hf, _ => hf
  | f, a :: as, hf, has => LExpr.ctorsIn_mkApp m (f := .app m f a) (as := as)
      (LExpr.ctorsIn_app.2 ⟨hf, has a List.mem_cons_self⟩)
      fun b hb => has b (List.mem_cons_of_mem _ hb)

/-- Every expression of a list that `LExpr.ctorsIn` accepts is `ctorsIn`. -/
theorem LExpr.ctorsIn_all {F : Factory T} {as : List (LExpr T.mono L)}
    (h : as.all (·.ctorsIn F) = true) : ∀ a ∈ as, a.CtorsIn F :=
  fun a ha => (LExpr.ctorsIn_iff F a).1 (List.all_eq_true.1 h a ha)

/-! ### Constants without datatype values -/

mutual
/-- A constant holding no datatype value (`LConst.hasData`) is `ctorsIn` in every factory. -/
theorem LConst.ctorsIn_of_hasData_false (F : Factory T) :
    ∀ {c : LConst}, c.hasData = false → c.ctorsIn F = true
  | .intConst _, _ | .strConst _ _, _ | .rationalConst _, _ | .bitvecConst _ _, _
  | .boolConst _, _ => by simp [LConst.ctorsIn]
  | .mapConst _ _ d ⟨es⟩, h => by
    simp only [LConst.hasData, Bool.or_eq_false_iff] at h
    simp only [LConst.ctorsIn, LConst.ctorsIn_of_hasData_false F h.1,
      LConst.ctorsInEntries_of_hasData_false F h.2, Bool.and_self]
  | .sequenceConst _ ⟨es⟩, h => by
    simp only [LConst.hasData] at h
    simp only [LConst.ctorsIn, LConst.ctorsInElems_of_hasData_false F h]
  | .dataConst .., h => by simp [LConst.hasData] at h
/-- `LConst.ctorsIn_of_hasData_false` for the keys and values of map entries. -/
private theorem LConst.ctorsInEntries_of_hasData_false (F : Factory T) :
    ∀ {es : List (LConst × LConst)}, LConst.hasDataEntries es = false →
      LConst.ctorsInEntries F es = true
  | [], _ => by simp [LConst.ctorsInEntries]
  | (a, b) :: rest, h => by
    simp only [LConst.hasDataEntries, Bool.or_eq_false_iff] at h
    simp only [LConst.ctorsInEntries, LConst.ctorsIn_of_hasData_false F h.1.1,
      LConst.ctorsIn_of_hasData_false F h.1.2, LConst.ctorsInEntries_of_hasData_false F h.2,
      Bool.and_self]
/-- `LConst.ctorsIn_of_hasData_false` for the elements of a list. -/
private theorem LConst.ctorsInElems_of_hasData_false (F : Factory T) :
    ∀ {es : List LConst}, LConst.hasDataElems es = false → LConst.ctorsInElems F es = true
  | [], _ => by simp [LConst.ctorsInElems]
  | a :: rest, h => by
    simp only [LConst.hasDataElems, Bool.or_eq_false_iff] at h
    simp only [LConst.ctorsInElems, LConst.ctorsIn_of_hasData_false F h.1,
      LConst.ctorsInElems_of_hasData_false F h.2, Bool.and_self]
end

/-! ### Factories with the same constructors -/

mutual
/-- Two factories with the same constructors at every ground signature
    (`FactoryG.isGroundConstr`) have the same `ctorsIn` constants. -/
theorem LConst.ctorsIn_congr {F G : Factory T}
    (h : ∀ n as s, F.isGroundConstr n as s = G.isGroundConstr n as s) :
    ∀ c : LConst, c.ctorsIn F = c.ctorsIn G
  | .intConst _ | .strConst _ _ | .rationalConst _ | .bitvecConst _ _ | .boolConst _ => by
    simp [LConst.ctorsIn]
  | .mapConst _ _ d ⟨es⟩ => by
    simp only [LConst.ctorsIn, LConst.ctorsIn_congr h d, LConst.ctorsInEntries_congr h es]
  | .sequenceConst _ ⟨es⟩ => by simp only [LConst.ctorsIn, LConst.ctorsInElems_congr h es]
  | .dataConst n as s ⟨es⟩ => by
    simp only [LConst.ctorsIn, h n as s, LConst.ctorsInElems_congr h es]
/-- `LConst.ctorsIn_congr` for the keys and values of map entries. -/
private theorem LConst.ctorsInEntries_congr {F G : Factory T}
    (h : ∀ n as s, F.isGroundConstr n as s = G.isGroundConstr n as s) :
    ∀ es : List (LConst × LConst), LConst.ctorsInEntries F es = LConst.ctorsInEntries G es
  | [] => by simp [LConst.ctorsInEntries]
  | (a, b) :: rest => by
    simp only [LConst.ctorsInEntries, LConst.ctorsIn_congr h a, LConst.ctorsIn_congr h b,
      LConst.ctorsInEntries_congr h rest]
/-- `LConst.ctorsIn_congr` for the elements of a list. -/
private theorem LConst.ctorsInElems_congr {F G : Factory T}
    (h : ∀ n as s, F.isGroundConstr n as s = G.isGroundConstr n as s) :
    ∀ es : List LConst, LConst.ctorsInElems F es = LConst.ctorsInElems G es
  | [] => by simp [LConst.ctorsInElems]
  | a :: rest => by
    simp only [LConst.ctorsInElems, LConst.ctorsIn_congr h a, LConst.ctorsInElems_congr h rest]
end

/-- Two factories with the same constructors at every ground signature have the same `ctorsIn`
    expressions. -/
theorem LExpr.ctorsIn_congr {F G : Factory T}
    (h : ∀ n as s, F.isGroundConstr n as s = G.isGroundConstr n as s) (e : LExpr T.mono L) :
    e.CtorsIn F ↔ e.CtorsIn G := by
  simp only [LExpr.CtorsIn, LConst.ctorsIn_congr h]

mutual
/-- A constant `ctorsIn` in `F` is `ctorsIn` in a factory `G` that has every constructor of `F`
    at its ground signatures (`FactoryG.isGroundConstr`). -/
theorem LConst.ctorsIn_mono {F G : Factory T}
    (h : ∀ n as s, F.isGroundConstr n as s = true → G.isGroundConstr n as s = true) :
    ∀ c : LConst, c.ctorsIn F = true → c.ctorsIn G = true
  | .intConst _, _ | .strConst _ _, _ | .rationalConst _, _ | .bitvecConst _ _, _
  | .boolConst _, _ => rfl
  | .mapConst _ _ d ⟨es⟩, hc => by
    simp only [LConst.ctorsIn, Bool.and_eq_true] at hc ⊢
    exact ⟨LConst.ctorsIn_mono h d hc.1, LConst.ctorsInEntries_mono h es hc.2⟩
  | .sequenceConst _ ⟨es⟩, hc => by
    simp only [LConst.ctorsIn] at hc ⊢
    exact LConst.ctorsInElems_mono h es hc
  | .dataConst n as s ⟨es⟩, hc => by
    simp only [LConst.ctorsIn, Bool.and_eq_true] at hc ⊢
    exact ⟨h n as s hc.1, LConst.ctorsInElems_mono h es hc.2⟩
/-- The keys and values of map entries `ctorsIn` in `F` are `ctorsIn` in a factory `G` that has
    every constructor of `F`. -/
private theorem LConst.ctorsInEntries_mono {F G : Factory T}
    (h : ∀ n as s, F.isGroundConstr n as s = true → G.isGroundConstr n as s = true) :
    ∀ es : List (LConst × LConst), LConst.ctorsInEntries F es = true →
      LConst.ctorsInEntries G es = true
  | [], _ => rfl
  | (a, b) :: rest, hc => by
    simp only [LConst.ctorsInEntries, Bool.and_eq_true] at hc ⊢
    exact ⟨⟨LConst.ctorsIn_mono h a hc.1.1, LConst.ctorsIn_mono h b hc.1.2⟩,
      LConst.ctorsInEntries_mono h rest hc.2⟩
/-- The elements of a list `ctorsIn` in `F` are `ctorsIn` in a factory `G` that has every
    constructor of `F`. -/
private theorem LConst.ctorsInElems_mono {F G : Factory T}
    (h : ∀ n as s, F.isGroundConstr n as s = true → G.isGroundConstr n as s = true) :
    ∀ es : List LConst, LConst.ctorsInElems F es = true → LConst.ctorsInElems G es = true
  | [], _ => rfl
  | a :: rest, hc => by
    simp only [LConst.ctorsInElems, Bool.and_eq_true] at hc ⊢
    exact ⟨LConst.ctorsIn_mono h a hc.1, LConst.ctorsInElems_mono h rest hc.2⟩
end

/-- An expression `ctorsIn` in `F` is `ctorsIn` in a factory `G` that has every constructor of
    `F` at its ground signatures. -/
theorem LExpr.ctorsIn_mono {F G : Factory T}
    (h : ∀ n as s, F.isGroundConstr n as s = true → G.isGroundConstr n as s = true)
    {e : LExpr T.mono L} (he : e.CtorsIn F) : e.CtorsIn G :=
  fun c hc => LConst.ctorsIn_mono h c (he c hc)

/-- Two factories whose functions agree, name by name, on being a constructor, on their inputs
    and on their output have the same constructors at every ground signature. -/
theorem FactoryG.isGroundConstr_congr {F G : Factory T}
    (h : ∀ n : String, (F[n]?).map (fun f : LFunc T => (f.isConstr, f.output, f.inputs.values)) =
      (G[n]?).map (fun f : LFunc T => (f.isConstr, f.output, f.inputs.values))) :
    ∀ n as s, F.isGroundConstr n as s = G.isGroundConstr n as s := by
  intro n as s
  have hn := h n
  simp only [FactoryG.isGroundConstr]
  cases hF : F[n]? <;> cases hG : G[n]? <;> simp_all

/-- A factory holding every function of `F` under its name has every constructor of `F` at its
    ground signatures. -/
theorem FactoryG.isGroundConstr_mono {F G : Factory T}
    (h : ∀ (n : String) (f : LFunc T), F[n]? = some f → G[n]? = some f) :
    ∀ n as s, F.isGroundConstr n as s = true → G.isGroundConstr n as s = true := by
  intro n as s hc
  simp only [FactoryG.isGroundConstr] at hc ⊢
  cases hF : F[n]? with
  | none => rw [hF] at hc; cases hc
  | some f => rw [hF] at hc; rw [h n f hF]; exact hc

/-- A ground constructor of `F` (`FactoryG.isGroundConstr`) is a constructor function of `F` under
    its name whose signature, with every type variable read as `s.paramSort`, is that signature. -/
theorem FactoryG.exists_of_isGroundConstr {F : Factory T} {n : String} {as : List LSort}
    {s : LSort} (h : F.isGroundConstr n as s = true) :
    ∃ f, F[n]? = some f ∧ f.isConstr = true ∧ f.output.sortAt s.paramSort = s ∧
      f.inputs.values.map (·.sortAt s.paramSort) = as := by
  unfold FactoryG.isGroundConstr at h
  cases hF : F[n]? with
  | none => rw [hF] at h; cases h
  | some f =>
    rw [hF] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨f, rfl, h.1.1, h.1.2, h.2⟩

mutual
/-- Every operator of a datatype value (`LConst.dataOps`) in a constant `ctorsIn` in `F` names a
    ground constructor of `F`. -/
theorem LConst.isGroundConstr_of_mem_dataOps {F : Factory T} :
    ∀ c : LConst, c.ctorsIn F = true → ∀ o ∈ c.dataOps, ∃ as s, F.isGroundConstr o.1 as s = true
  | .intConst _, _, _, ho | .strConst _ _, _, _, ho | .rationalConst _, _, _, ho
  | .bitvecConst _ _, _, _, ho | .boolConst _, _, _, ho => by simp [LConst.dataOps] at ho
  | .mapConst _ _ d ⟨es⟩, hc, o, ho => by
    simp only [LConst.ctorsIn, Bool.and_eq_true] at hc
    simp only [LConst.dataOps, List.mem_append] at ho
    rcases ho with ho | ho
    · exact LConst.isGroundConstr_of_mem_dataOps d hc.1 o ho
    · exact LConst.isGroundConstr_of_mem_dataOpsEntries es hc.2 o ho
  | .sequenceConst _ ⟨es⟩, hc, o, ho => by
    simp only [LConst.ctorsIn] at hc
    simp only [LConst.dataOps] at ho
    exact LConst.isGroundConstr_of_mem_dataOpsElems es hc o ho
  | .dataConst n as s ⟨es⟩, hc, o, ho => by
    simp only [LConst.ctorsIn, Bool.and_eq_true] at hc
    simp only [LConst.dataOps, List.mem_cons] at ho
    rcases ho with rfl | ho
    · exact ⟨as, s, hc.1⟩
    · exact LConst.isGroundConstr_of_mem_dataOpsElems es hc.2 o ho
/-- `LConst.isGroundConstr_of_mem_dataOps` for the keys and values of map entries. -/
private theorem LConst.isGroundConstr_of_mem_dataOpsEntries {F : Factory T} :
    ∀ es : List (LConst × LConst), LConst.ctorsInEntries F es = true →
      ∀ o ∈ LConst.dataOpsEntries es, ∃ as s, F.isGroundConstr o.1 as s = true
  | [], _, _, ho => by simp [LConst.dataOpsEntries] at ho
  | (a, b) :: rest, hc, o, ho => by
    simp only [LConst.ctorsInEntries, Bool.and_eq_true] at hc
    simp only [LConst.dataOpsEntries, List.mem_append] at ho
    rcases ho with (ho | ho) | ho
    · exact LConst.isGroundConstr_of_mem_dataOps a hc.1.1 o ho
    · exact LConst.isGroundConstr_of_mem_dataOps b hc.1.2 o ho
    · exact LConst.isGroundConstr_of_mem_dataOpsEntries rest hc.2 o ho
/-- `LConst.isGroundConstr_of_mem_dataOps` for the elements of a list. -/
private theorem LConst.isGroundConstr_of_mem_dataOpsElems {F : Factory T} :
    ∀ es : List LConst, LConst.ctorsInElems F es = true →
      ∀ o ∈ LConst.dataOpsElems es, ∃ as s, F.isGroundConstr o.1 as s = true
  | [], _, _, ho => by simp [LConst.dataOpsElems] at ho
  | a :: rest, hc, o, ho => by
    simp only [LConst.ctorsInElems, Bool.and_eq_true] at hc
    simp only [LConst.dataOpsElems, List.mem_append] at ho
    rcases ho with ho | ho
    · exact LConst.isGroundConstr_of_mem_dataOps a hc.1 o ho
    · exact LConst.isGroundConstr_of_mem_dataOpsElems rest hc.2 o ho
end

/-- A primitive constant (`LConst.isPrimitive`) is `ctorsIn` in every factory: it holds no
    datatype value. -/
theorem LConst.ctorsIn_of_isPrimitive (F : Factory T) {c : LConst} (h : c.isPrimitive = true) :
    c.ctorsIn F = true := by
  cases c <;> first | rfl | cases h

/-- An expression whose constants hold no datatype value is `ctorsIn` in every factory. -/
theorem LExpr.ctorsIn_of_hasData_false (F : Factory T) {e : LExpr T.mono L}
    (h : ∀ c ∈ e.getConsts, c.hasData = false) : e.CtorsIn F :=
  fun c hc => LConst.ctorsIn_of_hasData_false F (h c hc)

/-! ### Constants an expression stands for -/

/-- A list of constants is `ctorsIn` elementwise (`LConst.ctorsInElems`) exactly when each of its
    elements is `ctorsIn` (`LConst.ctorsIn`). -/
private theorem LConst.ctorsInElems_iff {F : Factory T} :
    ∀ {cs : List LConst}, LConst.ctorsInElems F cs = true ↔ ∀ c ∈ cs, c.ctorsIn F = true
  | [] => by simp [LConst.ctorsInElems]
  | c :: cs => by
    simp only [LConst.ctorsInElems, Bool.and_eq_true, LConst.ctorsInElems_iff (cs := cs),
      List.mem_cons, forall_eq_or_imp]

/-- The entries of a map literal are `ctorsIn` (`LConst.ctorsInEntries`) exactly when each key and
    each value is `ctorsIn` (`LConst.ctorsIn`). -/
private theorem LConst.ctorsInEntries_iff {F : Factory T} :
    ∀ {es : List (LConst × LConst)}, LConst.ctorsInEntries F es = true ↔
      ∀ p ∈ es, p.1.ctorsIn F = true ∧ p.2.ctorsIn F = true
  | [] => by simp [LConst.ctorsInEntries]
  | (a, b) :: es => by
    simp only [LConst.ctorsInEntries, Bool.and_eq_true, LConst.ctorsInEntries_iff (es := es),
      List.mem_cons, forall_eq_or_imp, and_assoc]

/-- A sequence literal is `ctorsIn` (`LConst.ctorsIn`) exactly when each of its elements is. -/
theorem LConst.ctorsIn_sequenceConst {F : Factory T} {a : LSort} {xs : Array LConst} :
    (LConst.sequenceConst a xs).ctorsIn F = true ↔ ∀ c ∈ xs, c.ctorsIn F = true := by
  rcases xs with ⟨xs⟩
  simp only [LConst.ctorsIn, LConst.ctorsInElems_iff, Array.mem_def]

/-- A map literal is `ctorsIn` (`LConst.ctorsIn`) exactly when its default and each key and value
    of its entries are. -/
theorem LConst.ctorsIn_mapConst {F : Factory T} {k v : LSort} {d : LConst}
    {es : Array (LConst × LConst)} :
    (LConst.mapConst k v d es).ctorsIn F = true ↔
      d.ctorsIn F = true ∧ ∀ p ∈ es, p.1.ctorsIn F = true ∧ p.2.ctorsIn F = true := by
  rcases es with ⟨es⟩
  simp only [LConst.ctorsIn, Bool.and_eq_true, LConst.ctorsInEntries_iff, Array.mem_def]

/-- The datatype value `LConst.dataOf?` builds from `ctorsIn` constants is `ctorsIn`: it checks that
    its operator is a constructor at the value's ground signature. -/
private theorem LConst.dataOf?_ctorsIn {F : Factory T} {n : String} {ty : LMonoTy} {cs : List LConst}
    {c : LConst} (h : LConst.dataOf? F n ty cs = some c) (hcs : ∀ c' ∈ cs, c'.ctorsIn F = true) :
    c.ctorsIn F = true := by
  simp only [LConst.dataOf?] at h
  split at h
  · split at h
    · next hc =>
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      simp only [LConst.ctorsIn, hc.1.1.2, LConst.ctorsInElems_iff.2 hcs, Bool.and_self]
    · cases h
  · cases h

/-- The constant a `ctorsIn` expression stands for (`LExpr.toConstAux`, first component) is
    `ctorsIn`, and so are the constants of the operator application it records (second
    component). -/
private theorem LExpr.toConstAux_ctorsIn {F : Factory T} :
    ∀ {e : LExpr T.mono L}, e.CtorsIn F →
      (∀ c, (LExpr.toConstAux F e).1 = some c → c.ctorsIn F = true) ∧
      (∀ p, (LExpr.toConstAux F e).2 = some p → ∀ c ∈ p.2.2, c.ctorsIn F = true)
  | .const m c, he => ⟨fun c' h => by
      simp only [LExpr.toConstAux, Option.some.injEq] at h
      exact h ▸ LExpr.ctorsIn_const.1 he, fun p h => by simp [LExpr.toConstAux] at h⟩
  | .op m o (some ty), _ => ⟨fun c h => LConst.dataOf?_ctorsIn h (by simp),
      fun p h => by simp only [LExpr.toConstAux, Option.some.injEq] at h; subst h; simp⟩
  | .op _ _ none, _ => ⟨fun c h => by simp [LExpr.toConstAux] at h,
      fun p h => by simp [LExpr.toConstAux] at h⟩
  | .app m f a, he => by
    obtain ⟨hf, ha⟩ := LExpr.ctorsIn_app.1 he
    obtain ⟨-, ihf⟩ := LExpr.toConstAux_ctorsIn hf
    obtain ⟨iha, -⟩ := LExpr.toConstAux_ctorsIn ha
    have hsp : ∀ p, ((LExpr.toConstAux F f).2.bind fun p =>
        (LExpr.toConstAux F a).1.map fun c => (p.1, p.2.1, p.2.2 ++ [c])) = some p →
        ∀ c ∈ p.2.2, c.ctorsIn F = true := by
      intro p hp c hc
      obtain ⟨q, hq, hp⟩ := Option.bind_eq_some_iff.1 hp
      obtain ⟨c', hc', rfl⟩ := Option.map_eq_some_iff.1 hp
      rcases List.mem_append.1 hc with hc | hc
      · exact ihf q hq c hc
      · exact (List.mem_singleton.1 hc) ▸ iha c' hc'
    refine ⟨fun c h => ?_, hsp⟩
    obtain ⟨p, hp, hc⟩ := Option.bind_eq_some_iff.1 h
    exact LConst.dataOf?_ctorsIn hc (hsp p hp)
  | .bvar .., _ | .read .., _ | .abs .., _ | .quant .., _ | .ite .., _ | .eq .., _ =>
    ⟨fun c h => by simp [LExpr.toConstAux] at h, fun p h => by simp [LExpr.toConstAux] at h⟩

/-- The constant a `ctorsIn` expression stands for (`LExpr.toConst?`) is `ctorsIn`. -/
theorem LExpr.toConst?_ctorsIn {F : Factory T} {e : LExpr T.mono L} {c : LConst}
    (h : e.toConst? F = some c) (he : e.CtorsIn F) : c.ctorsIn F = true :=
  (LExpr.toConstAux_ctorsIn he).1 c h

end -- public section

end Lambda
