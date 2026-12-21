/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.ModelSearch.SeqRecordRewrite
public import Strata.Languages.Core.ModelSearch.SeqRecordRewriteModel
import all Strata.Languages.Core.ModelSearch.SeqRecordRewrite
import all Strata.Languages.Core.ModelSearch.ModelSearchEncoding
import all Strata.Languages.Core.ModelSearch.SeqRecordNames
import all Strata.DL.Lambda.TypeFactory
import all Strata.Languages.Core.NameMangling
import all Strata.DL.Lambda.Denote.LExprDenote
import all Strata.DL.Lambda.Denote.LExprDenoteCompute
import all Strata.DL.Lambda.Denote.LExprDenoteSubst
import all Strata.DL.Lambda.LExpr

/-! # The record rules denote the model's operations

The model search's encoding (`Core.SeqRecordRewrite`) replaces each sequence operation by a term
over records (`opTerm`, `seqLiteral`). `Core.SeqRecordRewriteModel` models those terms in Lean,
on `SeqRec`. This file ties the two: in Lambda's denotational semantics (`Denotes`), each term
`opTerm` builds denotes the model's operation applied to what its arguments denote.

The statements hold under any interpretation where
- the integer, Boolean and map operators the terms use have their usual meaning (`Builtins`);
- a record value stands for the `SeqRec` of its selectors' values (`recRead`), the record's
  constructor builds the record of its fields, and the helpers (`junk`, `oob`, `append`,
  `take!`, `drop!`) are the model's functions (`RecModel`).

The facts the encoding adds also denote `true` under such an interpretation: the facts of
`append`, `take!` and `drop!` at their arguments (`useFacts`) and quantified over records
(`opAxioms`) state the facts `append_axioms`, `take_axioms` and `drop_axioms` prove of the
model's functions; the fact `wf` gives a sequence or a map holds when the facts of its elements
or values do. For a datatype, `wf` joins the facts of its fields; this file does not cover that
case.

The arguments are arbitrary terms: a hypothesis says what each denotes (Lambda's `Den`), or which
`SeqRec` the record it denotes reads as (`RecDen`). An existential over the typing proof is no
weaker than a universal one, since typing proofs are all equal (`Den.denote_eq`).

## Key results

- `length_rule`, `empty_rule`, `build_rule`, `select_rule`, `update_rule`, `contains_rule`,
  `append_rule`, `take_rule`, `drop_rule`: the term `opTerm` builds for each `SeqOpKind`
  denotes the matching operation of `SeqRecordRewriteModel` (`length`, `empty`, `build`,
  `select`, `update`, `contains`, `append`, `take`, `drop`).
- `extEq_rule`: the equality in range `SeqRecordRewrite.extEq` builds denotes the model's
  `extEq`.
- `literal_rule`, `seqLiteral_sequenceConst`: the term `seqLiteral` builds for a sequence
  literal (`litRec`) whose elements denote `vs` denotes a record read as `canon J vs`.
- `append_facts`, `take_facts`, `drop_facts`, `opAxioms_hold`: the facts `useFacts` and
  `opAxioms` build denote `true`.
- `wf_seq_holds`, `wf_map_holds`: the fact `wf` gives a sequence or a map denotes `true` when
  the facts of its elements do; for a sequence, on records that meet `WfSeq`, which canonical
  records do (`canon_wfSeq`).
- `recModel_int`, `builtins_int`: one interpretation meets `RecModel` and `Builtins` at element
  type `int`, so the rule theorems' assumptions can be met.
- `builtins_factoryInterp`: Core's own interpretation (`FactoryInterpModel.opInterp`) meets
  `Builtins` at every element type.
-/

namespace Core.SeqRecordRewriteProps

open Lambda Core.SeqRecordRewrite Core.SeqRecordRewrite.Build Core.SeqRecordRewriteModel
  Core.ModelSearchEncoding Core.ModelSearchEncoding.Build

variable {tc : TyConstrInterp} {I : OpInterp tc} {fv : FreeVarVal CoreLParams tc}
  {vt : TyVarVal} {a : LMonoTy}

/-- The built-in operators the rewrite's terms use have their meaning, at element type `a`. -/
structure Builtins (tc : TyConstrInterp) (I : OpInterp tc) (vt : TyVarVal) (a : LMonoTy) :
    Prop where
  add : I "Int.Add" ((arr [.int, .int] .int).substTyVars vt) = fun (x y : Int) => x + y
  le : I "Int.Le" ((arr [.int, .int] .bool).substTyVars vt) = fun (x y : Int) => decide (x ≤ y)
  lt : I "Int.Lt" ((arr [.int, .int] .bool).substTyVars vt) = fun (x y : Int) => decide (x < y)
  sub : I "Int.Sub" ((arr [.int, .int] .int).substTyVars vt) = fun (x y : Int) => x - y
  and : I "Bool.And" ((arr [.bool, .bool] .bool).substTyVars vt) = fun (x y : Bool) => x && y
  implies : I "Bool.Implies" ((arr [.bool, .bool] .bool).substTyVars vt) =
    fun (x y : Bool) => !x || y
  select : I "select" ((arr [mapTy .int a, .int] a).substTyVars vt) =
    fun (m : Int → TyDenote tc vt a) (i : Int) => m i
  update : I "update" ((arr [mapTy .int a, .int, a] (mapTy .int a)).substTyVars vt) =
    fun (m : Int → TyDenote tc vt a) (i : Int) (v : TyDenote tc vt a) => store m i v

noncomputable section

/-- The `SeqRec` a record value stands for: the values of the selectors `len` and `elems` at
    it. -/
def recRead (tc : TyConstrInterp) (I : OpInterp tc) (vt : TyVarVal) (a : LMonoTy)
    (r : TyDenote tc vt (recTy a)) : SeqRec (TyDenote tc vt a) :=
  ⟨I (destructorFuncName recDatatype ⟨"len", ()⟩) ((arr [recTy a] .int).substTyVars vt) r,
    I (destructorFuncName recDatatype ⟨"elems", ()⟩)
      ((arr [recTy a] (mapTy .int a)).substTyVars vt) r⟩

/-- The operators of the record datatype and the helpers, at element type `a`, read as the model
    of `SeqRecordRewriteModel`, with record values read by their selectors (`recRead`): a
    selector of a constructed record gives back the field (`mk_read`); the junk map is `J`,
    `select!` out of range is `ob`, and `append`, `take!` and `drop!` are the model's functions
    (`drop` with default `d`). -/
structure RecModel (tc : TyConstrInterp) (I : OpInterp tc) (vt : TyVarVal) (a : LMonoTy)
    (J : Int → TyDenote tc vt a) (ob : SeqRec (TyDenote tc vt a) → Int → TyDenote tc vt a)
    (d : TyDenote tc vt a) : Prop where
  mk_read : ∀ (n : Int) (m : Int → TyDenote tc vt a),
    recRead tc I vt a (I ctorName ((arr [.int, mapTy .int a] (recTy a)).substTyVars vt) n m) =
      ⟨n, m⟩
  junk : I (helperName "Junk" a) ((mapTy .int a).substTyVars vt) = J
  oob_eq : ∀ r i, I (helperName "Oob" a) ((arr [recTy a, .int] a).substTyVars vt) r i =
    ob (recRead tc I vt a r) i
  append : ∀ r t, recRead tc I vt a (I (helperName "Append" a)
    ((arr [recTy a, recTy a] (recTy a)).substTyVars vt) r t) =
      append J (recRead tc I vt a r) (recRead tc I vt a t)
  take : ∀ r n, recRead tc I vt a (I (helperName "Take" a)
    ((arr [recTy a, .int] (recTy a)).substTyVars vt) r n) = take J (recRead tc I vt a r) n
  drop : ∀ r n, recRead tc I vt a (I (helperName "Drop" a)
    ((arr [recTy a, .int] (recTy a)).substTyVars vt) r n) = drop J d (recRead tc I vt a r) n

/-- `e` has the record type and denotes a record that stands for `r` (`recRead`). -/
def RecDen (tc : TyConstrInterp) (I : OpInterp tc) (fv : FreeVarVal CoreLParams tc)
    (vt : TyVarVal) (a : LMonoTy)
    {Δ : List LMonoTy} (bv : BVarVal tc vt Δ) (e : Expression.Expr)
    (r : SeqRec (TyDenote tc vt a)) : Prop :=
  ∃ w, Den tc I fv vt bv e (recTy a) w ∧ recRead tc I vt a w = r

section Blocks

variable {Δ : List LMonoTy} {bv : BVarVal tc vt Δ}

variable (B : Builtins tc I vt a)
include B

/-- `a + b` denotes the sum. -/
private theorem den_add {x y : Expression.Expr} {k l : Int} (dx : Den tc I fv vt bv x .int k)
    (dy : Den tc I fv vt bv y .int l) : Den tc I fv vt bv (iAdd x y) .int (k + l) :=
  (Den.op_app2 dx dy).of_eq (congrFun (congrFun B.add _) _)

/-- `a <= b` denotes the comparison. -/
private theorem den_le {x y : Expression.Expr} {k l : Int} (dx : Den tc I fv vt bv x .int k)
    (dy : Den tc I fv vt bv y .int l) : Den tc I fv vt bv (iLe x y) .bool (decide (k ≤ l)) :=
  (Den.op_app2 dx dy).of_eq (congrFun (congrFun B.le _) _)

/-- `a < b` denotes the comparison. -/
private theorem den_lt {x y : Expression.Expr} {k l : Int} (dx : Den tc I fv vt bv x .int k)
    (dy : Den tc I fv vt bv y .int l) : Den tc I fv vt bv (iLt x y) .bool (decide (k < l)) :=
  (Den.op_app2 dx dy).of_eq (congrFun (congrFun B.lt _) _)

/-- `0 <= i < n` denotes whether `i` is in range. -/
private theorem den_inRange {n i : Expression.Expr} {k l : Int} (dn : Den tc I fv vt bv n .int k)
    (di : Den tc I fv vt bv i .int l) :
    Den tc I fv vt bv (inRange n i) .bool (decide (0 ≤ l ∧ l < k)) :=
  (Den.op_app2 (den_le B (Den.intConst 0) di) (den_lt B di dn)).of_eq
    ((congrFun (congrFun B.and _) _).trans (by
      by_cases h1 : 0 ≤ l <;> by_cases h2 : l < k <;> simp [h1, h2] <;> rfl))

/-- `m[i]` denotes the map's value at the index. -/
private theorem den_sel {m i : Expression.Expr} {f : Int → TyDenote tc vt a} {k : Int}
    (dm : Den tc I fv vt bv m (mapTy .int a) f) (di : Den tc I fv vt bv i .int k) :
    Den tc I fv vt bv (sel a m i) a (f k) :=
  (Den.op_app2 dm di).of_eq (congrFun (congrFun B.select _) _)

/-- `m[i := v]` denotes the map with the index set to the value. -/
private theorem den_upd {m i v : Expression.Expr} {f : Int → TyDenote tc vt a} {k : Int}
    {x : TyDenote tc vt a}
    (dm : Den tc I fv vt bv m (mapTy .int a) f) (di : Den tc I fv vt bv i .int k)
    (dv : Den tc I fv vt bv v a x) :
    Den tc I fv vt bv (upd a m i v) (mapTy .int a) (store f k x) :=
  (Den.op_app3 dm di dv).of_eq (congrFun (congrFun (congrFun B.update _) _) _)

/-- `a - b` denotes the difference. -/
private theorem den_sub {x y : Expression.Expr} {k l : Int} (dx : Den tc I fv vt bv x .int k)
    (dy : Den tc I fv vt bv y .int l) : Den tc I fv vt bv (iSub x y) .int (k - l) :=
  (Den.op_app2 dx dy).of_eq (congrFun (congrFun B.sub _) _)

/-- `a && b` denotes the conjunction. -/
private theorem den_and {x y : Expression.Expr} {b c : Bool} (dx : Den tc I fv vt bv x .bool b)
    (dy : Den tc I fv vt bv y .bool c) : Den tc I fv vt bv (bAnd x y) .bool (b && c) :=
  (Den.op_app2 dx dy).of_eq (congrFun (congrFun B.and _) _)

/-- `a ==> b` denotes the implication. -/
private theorem den_implies {x y : Expression.Expr} {b c : Bool}
    (dx : Den tc I fv vt bv x .bool b) (dy : Den tc I fv vt bv y .bool c) :
    Den tc I fv vt bv (bImplies x y) .bool (!b || c) :=
  (Den.op_app2 dx dy).of_eq (congrFun (congrFun B.implies _) _)

omit B

variable {J : Int → TyDenote tc vt a} {ob : SeqRec (TyDenote tc vt a) → Int → TyDenote tc vt a}
  {d : TyDenote tc vt a} (M : RecModel tc I vt a J ob d)
include M

omit M in
/-- `len(s)` denotes the length of the record `s` reads as. -/
private theorem den_len {s : Expression.Expr} {r : SeqRec (TyDenote tc vt a)}
    (ds : RecDen tc I fv vt a bv s r) :
    Den tc I fv vt bv (len a s) .int r.len := by
  obtain ⟨w, dw, rfl⟩ := ds
  exact Den.op_app1 dw

omit M in
/-- `elems(s)` denotes the elements of the record `s` reads as. -/
private theorem den_elems {s : Expression.Expr} {r : SeqRec (TyDenote tc vt a)}
    (ds : RecDen tc I fv vt a bv s r) :
    Den tc I fv vt bv (elems a s) (mapTy .int a) r.elems := by
  obtain ⟨w, dw, rfl⟩ := ds
  exact Den.op_app1 dw

/-- `mk(n, m)` denotes a record read as the length and elements `n` and `m` denote. -/
private theorem den_mk {n m : Expression.Expr} {k : Int} {f : Int → TyDenote tc vt a}
    (dn : Den tc I fv vt bv n .int k) (dm : Den tc I fv vt bv m (mapTy .int a) f) :
    RecDen tc I fv vt a bv (mk a n m) ⟨k, f⟩ :=
  ⟨_, Den.op_app2 dn dm, M.mk_read k f⟩

/-- The junk map denotes `J`. -/
private theorem den_junk : Den tc I fv vt bv (junk a) (mapTy .int a) J :=
  Den.op_ann.of_eq M.junk

/-- `oob(s, i)` denotes `ob` at the record `s` reads as and the index. -/
private theorem den_oob {s i : Expression.Expr} {r : SeqRec (TyDenote tc vt a)} {k : Int}
    (ds : RecDen tc I fv vt a bv s r) (di : Den tc I fv vt bv i .int k) :
    Den tc I fv vt bv (oob a s i) a (ob r k) := by
  obtain ⟨w, dw, rfl⟩ := ds
  exact (Den.op_app2 dw di).of_eq (M.oob_eq w k)

omit M

end Blocks

/-! ## Each rule denotes the model's operation -/

section Rules

variable {Δ : List LMonoTy} {bv : BVarVal tc vt Δ}
  {J : Int → TyDenote tc vt a} {ob : SeqRec (TyDenote tc vt a) → Int → TyDenote tc vt a}
  {d : TyDenote tc vt a}
  (B : Builtins tc I vt a) (M : RecModel tc I vt a J ob d)

/-- A conditional between two records denotes a record read as the one its condition
    selects. -/
private theorem recDen_ite {c t f : Expression.Expr} {b : Bool} {r q : SeqRec (TyDenote tc vt a)}
    (dc : Den tc I fv vt bv c .bool b) (dt : RecDen tc I fv vt a bv t r)
    (df : RecDen tc I fv vt a bv f q) :
    RecDen tc I fv vt a bv (.ite loc c t f) (bif b then r else q) := by
  obtain ⟨w1, d1, rfl⟩ := dt
  obtain ⟨w2, d2, rfl⟩ := df
  exact ⟨_, Den.ite_cond dc d1 d2, by cases b <;> rfl⟩

/-- The rule for `Sequence.length` denotes `length` of the record its argument reads as. -/
theorem length_rule {s : Expression.Expr} {r : SeqRec (TyDenote tc vt a)}
    (ds : RecDen tc I fv vt a bv s r) :
    ∃ e, opTerm .Length a [s] = some e ∧ Den tc I fv vt bv e .int (length r) :=
  ⟨_, rfl, den_len ds⟩

include M in
/-- The rule for `Sequence.empty` denotes a record read as `empty J`. -/
theorem empty_rule : ∃ e, opTerm .Empty a [] = some e ∧
    RecDen tc I fv vt a bv e (empty J) :=
  ⟨_, rfl, den_mk M (Den.intConst 0) (den_junk M)⟩

include B M in
/-- The rule for `Sequence.build` denotes a record read as `build` of the record its sequence
    argument reads as and the element's value. -/
theorem build_rule {s v : Expression.Expr} {r : SeqRec (TyDenote tc vt a)} {x : TyDenote tc vt a}
    (ds : RecDen tc I fv vt a bv s r) (dv : Den tc I fv vt bv v a x) :
    ∃ e, opTerm .Build a [s, v] = some e ∧ RecDen tc I fv vt a bv e (build r x) :=
  ⟨_, rfl, den_mk M (den_add B (den_len ds) (Den.intConst 1))
    (den_upd B (den_elems ds) (den_len ds) dv)⟩

include B M in
/-- The rule for `select` and `select!` at the record `r` and the index `k` denotes the
    element `select ob r k`. -/
theorem select_rule {k0 : SeqOpKind} (hk : k0 = .Select ∨ k0 = .SelectUnsafe)
    {s i : Expression.Expr}
    {r : SeqRec (TyDenote tc vt a)} {k : Int}
    (ds : RecDen tc I fv vt a bv s r) (di : Den tc I fv vt bv i .int k) :
    ∃ e, opTerm k0 a [s, i] = some e ∧ Den tc I fv vt bv e a (select ob r k) := by
  have h := (Den.ite_cond (m := loc) (den_inRange B (den_len ds) di) (den_sel B (den_elems ds) di)
    (den_oob M ds di)).of_eq (y := select ob r k) (by
      unfold select; by_cases hr : 0 ≤ k ∧ k < r.len <;> simp [hr])
  rcases hk with rfl | rfl <;> exact ⟨_, rfl, h⟩

include B M in
/-- The rule for `update` and `update!` denotes a record read as `update` of the record its
    sequence argument reads as, the index and the element. -/
theorem update_rule {k0 : SeqOpKind} (hk : k0 = .Update ∨ k0 = .UpdateUnsafe)
    {s i v : Expression.Expr}
    {r : SeqRec (TyDenote tc vt a)} {k : Int} {x : TyDenote tc vt a}
    (ds : RecDen tc I fv vt a bv s r) (di : Den tc I fv vt bv i .int k)
    (dv : Den tc I fv vt bv v a x) :
    ∃ e, opTerm k0 a [s, i, v] = some e ∧ RecDen tc I fv vt a bv e (update r k x) := by
  have h := recDen_ite (den_inRange B (den_len ds) di)
    (den_mk M (den_len ds) (den_upd B (den_elems ds) di dv)) ds
  have hv : (bif decide (0 ≤ k ∧ k < r.len) then (⟨r.len, store r.elems k x⟩ : SeqRec _) else r)
      = update r k x := by
    unfold update; by_cases hr : 0 ≤ k ∧ k < r.len <;> simp [hr]
  rw [hv] at h
  rcases hk with rfl | rfl <;> exact ⟨_, rfl, h⟩

include B in
/-- The rule for `Sequence.contains` denotes `true` exactly when `contains` holds of the record
    its sequence argument reads as and the element's value. -/
theorem contains_rule {s v : Expression.Expr} {r : SeqRec (TyDenote tc vt a)} {x : TyDenote tc vt a}
    (ds : RecDen tc I fv vt a bv s r) (dv : Den tc I fv vt bv v a x) :
    ∃ e, opTerm .Contains a [s, v] = some e ∧
      ∃ b, Den tc I fv vt bv e .bool b ∧ (b = true ↔ contains r x) := by
  obtain ⟨w, dw, hw⟩ := ds
  have body : ∀ j : Int, Den tc I fv vt (.cons (show TyDenote tc vt .int from j) bv)
      (bAnd (inRange (len a (LExpr.liftBVars 1 s)) (.bvar loc 0))
        (.eq loc (sel a (elems a (LExpr.liftBVars 1 s)) (.bvar loc 0)) (LExpr.liftBVars 1 v)))
      .bool (decide (0 ≤ j ∧ j < r.len) &&
        @decide (r.elems j = x) (Classical.propDecidable _)) := by
    intro j
    have dsj : RecDen tc I fv vt a (.cons (show TyDenote tc vt .int from j) bv)
        (LExpr.liftBVars 1 s) r := ⟨w, dw.liftBVars_one _, hw⟩
    exact (Den.op_app2 (den_inRange B (den_len dsj) (Den.bvar_zero _))
      (Den.eq_decide (den_sel B (den_elems dsj) (Den.bvar_zero _)) (dv.liftBVars_one _))).of_eq
      (congrFun (congrFun B.and _) _)
  obtain ⟨hb, _⟩ := body 0
  let f : Int → Bool := fun j =>
    decide (0 ≤ j ∧ j < r.len) &&
      @decide (r.elems j = x) (Classical.propDecidable _)
  have hq := Denotes.exist_decide (tcInterp := tc) (opInterp := I) (fvarVal := fv) (vt := vt)
    (bvarVal := bv) (m := loc) (name := "j") (qty := .int) (tr := LExpr.noTrigger loc)
    (h := .quant (.bvar rfl) hb) (h_body := hb) (f := f) fun j => by
      obtain ⟨_, dj⟩ := body j
      exact dj
  refine ⟨_, rfl, _, ⟨_, hq⟩, ?_⟩
  show (@decide (∃ j : Int, f j = true) (Classical.propDecidable _) = true) ↔ _
  rw [classical_decide_eq_true]
  simp only [f, contains, Bool.and_eq_true, decide_eq_true_eq]

include B in
/-- The equality in range of two records (`SeqRecordRewrite.extEq`) denotes `true` exactly when
    `extEq` holds of the records they read as. -/
theorem extEq_rule {s t : Expression.Expr} {r q : SeqRec (TyDenote tc vt a)}
    (ds : RecDen tc I fv vt a bv s r) (dt : RecDen tc I fv vt a bv t q) :
    ∃ b, Den tc I fv vt bv (SeqRecordRewrite.extEq a s t) .bool b ∧
      (b = true ↔ SeqRecordRewriteModel.extEq r q) := by
  have lift (j : Int) {u : Expression.Expr} {p : SeqRec (TyDenote tc vt a)}
      (du : RecDen tc I fv vt a bv u p) :
      RecDen tc I fv vt a (.cons (show TyDenote tc vt .int from j) bv) (LExpr.liftBVars 1 u) p := by
    obtain ⟨w, dw, hw⟩ := du
    exact ⟨w, dw.liftBVars_one _, hw⟩
  let f : Int → Bool := fun j =>
    !decide (0 ≤ j ∧ j < r.len) || @decide (r.elems j = q.elems j) (Classical.propDecidable _)
  have body : ∀ j : Int, Den tc I fv vt (.cons (show TyDenote tc vt .int from j) bv)
      (bImplies (inRange (len a (LExpr.liftBVars 1 s)) (.bvar loc 0))
        (.eq loc (sel a (elems a (LExpr.liftBVars 1 s)) (.bvar loc 0))
          (sel a (elems a (LExpr.liftBVars 1 t)) (.bvar loc 0)))) .bool (f j) := fun j =>
    den_implies B (den_inRange B (den_len (lift j ds)) (Den.bvar_zero _))
      (Den.eq_decide (den_sel B (den_elems (lift j ds)) (Den.bvar_zero _))
        (den_sel B (den_elems (lift j dt)) (Den.bvar_zero _)))
  obtain ⟨hb, _⟩ := body 0
  have hq := Denotes.all_decide (tcInterp := tc) (opInterp := I) (fvarVal := fv) (vt := vt)
    (bvarVal := bv) (m := loc) (name := "i") (qty := .int) (tr := LExpr.noTrigger loc)
    (h := .quant (.bvar rfl) hb) (h_body := hb) (f := f) fun j => by
      obtain ⟨_, dj⟩ := body j
      exact dj
  refine ⟨_, den_and B (Den.eq_decide (den_len ds) (den_len dt)) ⟨_, hq⟩, ?_⟩
  show ((@decide (r.len = q.len) (Classical.propDecidable _)) &&
    (@decide (∀ x, f x = true) (Classical.propDecidable _))) = true ↔ _
  rw [Bool.and_eq_true, classical_decide_eq_true, classical_decide_eq_true]
  unfold SeqRecordRewriteModel.extEq
  refine and_congr_right fun _ => forall_congr' fun i => ?_
  by_cases hi : 0 ≤ i ∧ i < r.len
  · simp [f, hi]
  · simp only [f, hi]
    simp

include M in
/-- The rule for `Sequence.append` denotes a record read as `append J` of the records its
    arguments read as. -/
theorem append_rule {s t : Expression.Expr} {r q : SeqRec (TyDenote tc vt a)}
    (ds : RecDen tc I fv vt a bv s r) (dt : RecDen tc I fv vt a bv t q) :
    ∃ e, opTerm .Append a [s, t] = some e ∧ RecDen tc I fv vt a bv e (append J r q) := by
  obtain ⟨w1, d1, rfl⟩ := ds
  obtain ⟨w2, d2, rfl⟩ := dt
  exact ⟨_, rfl, _, Den.op_app2 d1 d2, M.append w1 w2⟩

include M in
/-- The rule for `take` and `take!` denotes a record read as `take J` of the record its
    sequence argument reads as and the count. -/
theorem take_rule {k0 : SeqOpKind} (hk : k0 = .Take ∨ k0 = .TakeUnsafe) {s n : Expression.Expr}
    {r : SeqRec (TyDenote tc vt a)} {k : Int}
    (ds : RecDen tc I fv vt a bv s r) (dn : Den tc I fv vt bv n .int k) :
    ∃ e, opTerm k0 a [s, n] = some e ∧ RecDen tc I fv vt a bv e (take J r k) := by
  obtain ⟨w, dw, rfl⟩ := ds
  rcases hk with rfl | rfl <;> exact ⟨_, rfl, _, Den.op_app2 dw dn, M.take w k⟩

include M in
/-- The rule for `drop` and `drop!` denotes a record read as `drop J d` of the record its
    sequence argument reads as and the count. -/
theorem drop_rule {k0 : SeqOpKind} (hk : k0 = .Drop ∨ k0 = .DropUnsafe) {s n : Expression.Expr}
    {r : SeqRec (TyDenote tc vt a)} {k : Int}
    (ds : RecDen tc I fv vt a bv s r) (dn : Den tc I fv vt bv n .int k) :
    ∃ e, opTerm k0 a [s, n] = some e ∧ RecDen tc I fv vt a bv e (drop J d r k) := by
  obtain ⟨w, dw, rfl⟩ := ds
  rcases hk with rfl | rfl <;> exact ⟨_, rfl, _, Den.op_app2 dw dn, M.drop w k⟩

/-- Each term of `xs` denotes the value of `vs` at its position. -/
inductive DenList (tc : TyConstrInterp) (I : OpInterp tc) (fv : FreeVarVal CoreLParams tc)
    (vt : TyVarVal) (a : LMonoTy) {Δ : List LMonoTy} (bv : BVarVal tc vt Δ) :
    List Expression.Expr → List (TyDenote tc vt a) → Prop where
  | nil : DenList tc I fv vt a bv [] []
  | cons {e : Expression.Expr} {v : TyDenote tc vt a} {es : List Expression.Expr}
    {vs : List (TyDenote tc vt a)} :
    Den tc I fv vt bv e a v → DenList tc I fv vt a bv es vs →
    DenList tc I fv vt a bv (e :: es) (v :: vs)

include B in
/-- Putting element terms that denote `vs` in turn into a map that, with the count `n`, makes the
    canonical record of `l` (`litStep`) gives a map that, with the final count, makes the
    canonical record of `l ++ vs`. -/
private theorem foldl_litStep {xs : List Expression.Expr} {vs : List (TyDenote tc vt a)}
    (h : DenList tc I fv vt a bv xs vs) {n : Nat} {m : Expression.Expr}
    {f : Int → TyDenote tc vt a} {l : List (TyDenote tc vt a)}
    (dm : Den tc I fv vt bv m (mapTy .int a) f) (hl : (⟨n, f⟩ : SeqRec _) = canon J l) :
    ∃ g, Den tc I fv vt bv (xs.foldl (litStep a) (n, m)).2 (mapTy .int a) g ∧
      (⟨(xs.foldl (litStep a) (n, m)).1, g⟩ : SeqRec _) = canon J (l ++ vs) := by
  induction h generalizing n m f l with
  | nil => exact ⟨f, dm, by simpa using hl⟩
  | @cons x v _ _ hx _ ih =>
    have hstep : (⟨((n + 1 : Nat) : Int), store f n v⟩ : SeqRec _) = canon J (l ++ [v]) := by
      rw [← build_canon, ← hl]
      simp [build]
    have dk : Den tc I fv vt bv (int (n : Int)) .int (n : Int) := Den.intConst _
    have := ih (den_upd B dm dk hx) hstep
    simp only [List.append_assoc, List.singleton_append] at this
    exact this

include B M in
/-- The rule for a sequence literal, whose elements are terms denoting `vs` (`litRec`), denotes
    a record read as the canonical record of `vs`. -/
theorem literal_rule {xs : List Expression.Expr} {vs : List (TyDenote tc vt a)}
    (h : DenList tc I fv vt a bv xs vs) :
    RecDen tc I fv vt a bv (litRec a xs) (canon J vs) := by
  obtain ⟨g, dg, hg⟩ := foldl_litStep B h (n := 0) (den_junk M)
    (by rw [← empty_canon]; rfl)
  rw [List.nil_append] at hg
  rw [← hg]
  have dk : Den tc I fv vt bv (int ((xs.foldl (litStep a) (0, junk a)).1 : Int)) .int
      ((xs.foldl (litStep a) (0, junk a)).1 : Int) := Den.intConst _
  exact den_mk M dk dg

/-- `seqLiteral` of a sequence literal is `litRec` of the rewrites of its elements. -/
theorem seqLiteral_sequenceConst (m : ExprSourceLoc) (sort : LSort) (cs : Array LConst) :
    seqLiteral m (.sequenceConst sort cs) =
      litRec (rewriteTy sort.toMonoTy) (cs.attach.toList.map fun ⟨c, _⟩ => seqLiteral m c) := by
  rw [seqLiteral]

end Rules

/-! ## The facts the encoding adds hold -/

section Facts

variable {Δ : List LMonoTy} {bv : BVarVal tc vt Δ}
  {J : Int → TyDenote tc vt a} {ob : SeqRec (TyDenote tc vt a) → Int → TyDenote tc vt a}
  {d : TyDenote tc vt a}
  (B : Builtins tc I vt a) (M : RecModel tc I vt a J ob d)

/-- A term that denotes a record standing for `r` still does after one more binder
    (`liftBVars 1`). -/
private theorem RecDen.lift1 {s : Expression.Expr} {r : SeqRec (TyDenote tc vt a)} {σ : LMonoTy}
    (ds : RecDen tc I fv vt a bv s r) (y : TyDenote tc vt σ) :
    RecDen tc I fv vt a (.cons y bv) (LExpr.liftBVars 1 s) r := by
  obtain ⟨w, dw, hw⟩ := ds
  exact ⟨w, dw.liftBVars_one y, hw⟩

include M in
/-- `append(s, t)` denotes a record standing for `append J` of the records `s` and `t` stand
    for. -/
private theorem recDen_append {s t : Expression.Expr} {r q : SeqRec (TyDenote tc vt a)}
    (ds : RecDen tc I fv vt a bv s r) (dt : RecDen tc I fv vt a bv t q) :
    RecDen tc I fv vt a bv (opFn .append a s t) (append J r q) := by
  obtain ⟨w1, d1, rfl⟩ := ds
  obtain ⟨w2, d2, rfl⟩ := dt
  exact ⟨_, Den.op_app2 d1 d2, M.append w1 w2⟩

include M in
/-- `take!(s, n)` denotes a record standing for `take J` of the record `s` stands for and the
    count. -/
private theorem recDen_take {s n : Expression.Expr} {r : SeqRec (TyDenote tc vt a)} {k : Int}
    (ds : RecDen tc I fv vt a bv s r) (dn : Den tc I fv vt bv n .int k) :
    RecDen tc I fv vt a bv (opFn .take a s n) (take J r k) := by
  obtain ⟨w, dw, rfl⟩ := ds
  exact ⟨_, Den.op_app2 dw dn, M.take w k⟩

include M in
/-- `drop!(s, n)` denotes a record standing for `drop J d` of the record `s` stands for and the
    count. -/
private theorem recDen_drop {s n : Expression.Expr} {r : SeqRec (TyDenote tc vt a)} {k : Int}
    (ds : RecDen tc I fv vt a bv s r) (dn : Den tc I fv vt bv n .int k) :
    RecDen tc I fv vt a bv (opFn .drop a s n) (drop J d r k) := by
  obtain ⟨w, dw, rfl⟩ := ds
  exact ⟨_, Den.op_app2 dw dn, M.drop w k⟩

include B M in
/-- The facts of `append` at `s` and `t` (`useFacts`) denote `true` when `s` and `t` denote
    records: they state `AppendLen` and `AppendElems`, which `append J` meets
    (`append_axioms`). -/
theorem append_facts {s t : Expression.Expr} {r q : SeqRec (TyDenote tc vt a)}
    (ds : RecDen tc I fv vt a bv s r) (dt : RecDen tc I fv vt a bv t q) :
    ∀ e ∈ SeqRecordRewrite.useFacts .append a s t, Den tc I fv vt bv e .bool true := by
  have hax := append_axioms J
  intro e he
  simp only [SeqRecordRewrite.useFacts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact (Den.eq_decide (den_len (recDen_append M ds dt))
      (den_add B (den_len ds) (den_len dt))).of_eq (Eq.mpr classical_decide_eq_true (hax.1 r q))
  · refine Den.all_true (show TyDenote tc vt .int from (0 : Int)) fun (i : Int) => ?_
    have ds1 := ds.lift1 (show TyDenote tc vt .int from i)
    have dt1 := dt.lift1 (show TyDenote tc vt .int from i)
    have di := Den.bvar_zero (opInterp := I) (fvarVal := fv) (bvarVal := bv) (m := loc)
      (show TyDenote tc vt .int from i)
    refine (Den.eq_decide (den_sel B (den_elems (recDen_append M ds1 dt1)) di)
      (Den.ite_cond (den_inRange B (den_len ds1) di) (den_sel B (den_elems ds1) di)
        (Den.ite_cond (den_and B (den_le B (den_len ds1) di)
            (den_lt B di (den_add B (den_len ds1) (den_len dt1))))
          (den_sel B (den_elems dt1) (den_sub B di (den_len ds1)))
          (den_sel B (den_junk M) di)))).of_eq (Eq.mpr classical_decide_eq_true ?_)
    rw [hax.2 r q i]
    by_cases h1 : 0 ≤ (i : Int) ∧ (i : Int) < r.len
    · simp [h1]
    · by_cases h2 : r.len ≤ (i : Int) ∧ (i : Int) < r.len + q.len
      · simp [h1, h2]
      · simp [h1, h2]

include B M in
/-- The facts of `take!` at `s` and the count `n` (`useFacts`) denote `true` when `s` denotes a
    record and `n` an integer: they state `TakeLen` and `TakeElems`, which `take J` meets
    (`take_axioms`). -/
theorem take_facts {s n : Expression.Expr} {r : SeqRec (TyDenote tc vt a)} {k : Int}
    (ds : RecDen tc I fv vt a bv s r) (dn : Den tc I fv vt bv n .int k) :
    ∀ e ∈ SeqRecordRewrite.useFacts .take a s n, Den tc I fv vt bv e .bool true := by
  have hax := take_axioms J
  intro e he
  simp only [SeqRecordRewrite.useFacts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · refine (den_and B (den_le B (Den.intConst 0) (den_len (recDen_take M ds dn)))
      (den_implies B (den_and B (den_le B (Den.intConst 0) dn) (den_le B dn (den_len ds)))
        (Den.eq_decide (den_len (recDen_take M ds dn)) dn))).of_true ?_
    have hl := hax.1 r k
    by_cases hb : 0 ≤ k ∧ k ≤ r.len
    · simp only [hl.1, decide_true, hb, Bool.and_self, Bool.not_true, Bool.false_or,
        Bool.true_and, decide_eq_true_eq]
      exact hl.2 hb
    · have hf : (decide (0 ≤ k) && decide (k ≤ r.len)) = false := by
        rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
        omega
      simp [hl.1, hf]
  · refine Den.all_true (show TyDenote tc vt .int from (0 : Int)) fun (i : Int) => ?_
    have ds1 := ds.lift1 (show TyDenote tc vt .int from i)
    have dn1 := dn.liftBVars_one (show TyDenote tc vt .int from i)
    have di := Den.bvar_zero (opInterp := I) (fvarVal := fv) (bvarVal := bv) (m := loc)
      (show TyDenote tc vt .int from i)
    refine (den_implies B (den_and B (den_le B (Den.intConst 0) dn1) (den_le B dn1 (den_len ds1)))
      (Den.eq_decide (den_sel B (den_elems (recDen_take M ds1 dn1)) di)
        (Den.ite_cond (den_inRange B dn1 di) (den_sel B (den_elems ds1) di)
          (den_sel B (den_junk M) di)))).of_true ?_
    by_cases hb : 0 ≤ k ∧ k ≤ r.len
    · have he := hax.2 r k i hb
      simp only [hb, decide_true, Bool.and_self, Bool.not_true, Bool.decide_and, cond_eq_ite,
        Bool.and_eq_true, decide_eq_true_eq, Bool.false_or]
      rw [he]
    · have hf : (decide (0 ≤ k) && decide (k ≤ r.len)) = false := by
        rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
        omega
      simp [hf]

include B M in
/-- The facts of `drop!` at `s` and the count `n` (`useFacts`) denote `true` when `s` denotes a
    record and `n` an integer: they state `DropLen` and `DropElems`, which `drop J d` meets
    (`drop_axioms`). -/
theorem drop_facts {s n : Expression.Expr} {r : SeqRec (TyDenote tc vt a)} {k : Int}
    (ds : RecDen tc I fv vt a bv s r) (dn : Den tc I fv vt bv n .int k) :
    ∀ e ∈ SeqRecordRewrite.useFacts .drop a s n, Den tc I fv vt bv e .bool true := by
  have hax := drop_axioms J d
  intro e he
  simp only [SeqRecordRewrite.useFacts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · refine (den_and B (den_le B (Den.intConst 0) (den_len (recDen_drop M ds dn)))
      (den_implies B (den_and B (den_le B (Den.intConst 0) dn) (den_le B dn (den_len ds)))
        (Den.eq_decide (den_len (recDen_drop M ds dn)) (den_sub B (den_len ds) dn)))).of_true ?_
    have hl := hax.1 r k
    by_cases hb : 0 ≤ k ∧ k ≤ r.len
    · simp only [hl.1, decide_true, hb, Bool.and_self, Bool.not_true, Bool.false_or,
        Bool.true_and, decide_eq_true_eq]
      exact hl.2 hb
    · have hf : (decide (0 ≤ k) && decide (k ≤ r.len)) = false := by
        rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
        omega
      simp [hl.1, hf]
  · refine Den.all_true (show TyDenote tc vt .int from (0 : Int)) fun (i : Int) => ?_
    have ds1 := ds.lift1 (show TyDenote tc vt .int from i)
    have dn1 := dn.liftBVars_one (show TyDenote tc vt .int from i)
    have di := Den.bvar_zero (opInterp := I) (fvarVal := fv) (bvarVal := bv) (m := loc)
      (show TyDenote tc vt .int from i)
    refine (den_implies B (den_and B (den_le B (Den.intConst 0) dn1) (den_le B dn1 (den_len ds1)))
      (Den.eq_decide (den_sel B (den_elems (recDen_drop M ds1 dn1)) di)
        (Den.ite_cond (den_inRange B (den_sub B (den_len ds1) dn1) di)
          (den_sel B (den_elems ds1) (den_add B di dn1))
          (den_sel B (den_junk M) di)))).of_true ?_
    by_cases hb : 0 ≤ k ∧ k ≤ r.len
    · have he := hax.2 r k i hb
      simp only [hb, decide_true, Bool.and_self, Bool.not_true, Bool.decide_and, cond_eq_ite,
        Bool.and_eq_true, decide_eq_true_eq, Bool.false_or]
      rw [he]
    · have hf : (decide (0 ≤ k) && decide (k ≤ r.len)) = false := by
        rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
        omega
      simp [hf]

include B M in
/-- Every fact of `opAxioms` denotes `true`: each is a fact of `useFacts` quantified over the
    helper's arguments. -/
theorem opAxioms_hold : ∀ p ∈ opAxioms a, Den tc I fv vt bv p.2 .bool true := by
  have y0 : TyDenote tc vt (recTy a) :=
    I ctorName ((arr [.int, mapTy .int a] (recTy a)).substTyVars vt) (0 : Int) J
  have bv1 : ∀ {σ : LMonoTy} (w1 : TyDenote tc vt (recTy a)) (w0 : TyDenote tc vt σ),
      RecDen tc I fv vt a (.cons w0 (.cons w1 bv)) (.bvar loc 1) (recRead tc I vt a w1) :=
    fun w1 w0 => ⟨w1, by simpa [LExpr.liftBVars] using (Den.bvar_zero (opInterp := I)
      (fvarVal := fv) (bvarVal := bv) (m := loc) w1).liftBVars_one w0, rfl⟩
  intro p hp
  simp only [opAxioms, Helper.all, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_append, List.mem_map] at hp
  rcases hp with ⟨⟨f, k⟩, hf, rfl⟩ | ⟨⟨f, k⟩, hf, rfl⟩ | ⟨⟨f, k⟩, hf, rfl⟩
  · have hf := List.mem_iff_getElem?.mpr ⟨k, List.mk_mem_zipIdx_iff_getElem?.mp hf⟩
    exact Den.all_true y0 fun w1 => Den.all_true y0 fun w0 =>
      append_facts B M (bv1 w1 w0) ⟨w0, Den.bvar_zero w0, rfl⟩ f hf
  · have hf := List.mem_iff_getElem?.mpr ⟨k, List.mk_mem_zipIdx_iff_getElem?.mp hf⟩
    exact Den.all_true y0 fun w1 => Den.all_true (show TyDenote tc vt .int from (0 : Int)) fun w0 =>
      take_facts B M (bv1 w1 w0) (Den.bvar_zero w0) f hf
  · have hf := List.mem_iff_getElem?.mpr ⟨k, List.mk_mem_zipIdx_iff_getElem?.mp hf⟩
    exact Den.all_true y0 fun w1 => Den.all_true (show TyDenote tc vt .int from (0 : Int)) fun w0 =>
      drop_facts B M (bv1 w1 w0) (Den.bvar_zero w0) f hf

end Facts

/-! ## The well-formedness facts of `wf` hold -/

section Wf

variable {Δ : List LMonoTy} {bv : BVarVal tc vt Δ} (B : Builtins tc I vt a)

include B in
/-- The fact `wf` gives for a sequence `x` of elements `a0` denotes `true` when `x` denotes a
    record that meets `WfSeq P` and the fact of each element in range denotes `true` for an
    element that meets `P`. -/
theorem wf_seq_holds {dts : List (LDatatype Unit)} {q : Bool} {n : Nat} {a0 : LMonoTy}
    {x e : Expression.Expr} {r : SeqRec (TyDenote tc vt a)} {P : TyDenote tc vt a → Prop}
    (ha : rewriteTy a0 = a) (dx : RecDen tc I fv vt a bv x r) (hw : WfSeq P r)
    (hel : ∀ w, SeqRecordRewrite.wf dts q n a0
        (sel a (elems a (LExpr.liftBVars 1 x)) (.bvar loc 0)) = some w →
      q = true → ∀ j : Int, ∃ b : Bool,
        Den tc I fv vt (.cons (show TyDenote tc vt .int from j) bv) w .bool b ∧
        (0 ≤ j ∧ j < r.len → P (r.elems j) → b = true))
    (he : SeqRecordRewrite.wf dts q (n + 1) (.tcons "Sequence" [a0]) x = some e) :
    Den tc I fv vt bv e .bool true := by
  subst ha
  have dlen : Den tc I fv vt bv (iLe (int 0) (len (rewriteTy a0) x)) .bool true :=
    (den_le B (Den.intConst 0) (den_len dx)).of_eq (decide_eq_true hw.1)
  simp only [SeqRecordRewrite.wf] at he
  split at he
  · cases he
    exact dlen
  · rename_i w hsome
    cases he
    have hq : q = true := by cases q <;> simp_all
    subst hq
    refine (den_and B dlen
      (Den.all_true (show TyDenote tc vt .int from (0 : Int)) fun (j : Int) => ?_)).of_eq rfl
    obtain ⟨b, db, hb⟩ := hel w hsome rfl j
    refine (den_implies B (den_inRange B (den_len (dx.lift1 _)) (Den.bvar_zero _)) db).of_true ?_
    by_cases hj : 0 ≤ (j : Int) ∧ (j : Int) < r.len
    · simp [hj, hb hj (hw.2 j hj)]
    · simp [hj]

/-- The fact `wf` gives for a map `x` denotes `true` when the fact of its value at every key
    denotes `true`. -/
theorem wf_map_holds {dts : List (LDatatype Unit)} {q : Bool} {n : Nat} {k v : LMonoTy}
    {x e : Expression.Expr} (y0 : TyDenote tc vt (rewriteTy k))
    (hel : ∀ w, SeqRecordRewrite.wf dts q n v
        (mapSel (rewriteTy k) (rewriteTy v) (LExpr.liftBVars 1 x) (.bvar loc 0)) = some w →
      ∀ y : TyDenote tc vt (rewriteTy k), Den tc I fv vt (.cons y bv) w .bool true)
    (he : SeqRecordRewrite.wf dts q (n + 1) (.tcons "Map" [k, v]) x = some e) :
    Den tc I fv vt bv e .bool true := by
  simp only [SeqRecordRewrite.wf] at he
  split at he
  · cases he
  · obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp he
    exact Den.all_true y0 (hel w hw)

end Wf

/-! ## The assumptions can be met -/

section Witness

/-- The carriers of the witness interpretation: each type constructor `SortDenote` does not
    interpret denotes records of integers. -/
private def wTc : TyConstrInterp := fun _ _ => SeqRec Int

/-- The witness's type variables all denote integers. -/
private def wVt : TyVarVal := fun _ => .tcons "int" []

/-- Every sort denotes an inhabited type under `wTc`. -/
private instance wInhabited (s : LSort) : Inhabited (SortDenote wTc s) :=
  SortDenote.inhabited wTc (fun _ _ => ⟨⟨0, fun _ => 0⟩⟩) s

/-- `v` at the operator `n₀` and the sort `s₀`, and `rest` at every other operator and sort. -/
private def pick (n : String) (s : LSort) (n₀ : String) (s₀ : LSort) (v : SortDenote wTc s₀)
    (rest : SortDenote wTc s) : SortDenote wTc s :=
  if h : n = n₀ ∧ s = s₀ then h.2 ▸ v else rest

/-- The sort of an operator of the record encoding at element type `int`. -/
private abbrev wS (ty : LMonoTy) : LSort := ty.substTyVars wVt

/-- The junk map of the witness. -/
private def wJ : Int → Int := fun _ => 0

/-- The witness interpretation: the record operators and helpers at element type `int` as the
    functions of `SeqRecordRewriteModel`, with junk `wJ`, `select!` out of range `0` and the
    default of `drop` `0`, and the built-in operators of `Builtins` with their meaning. -/
private def wI : OpInterp wTc := fun n s =>
  pick n s ctorName (wS (arr [.int, mapTy .int .int] (recTy .int)))
    (fun (k : Int) (m : Int → Int) => (⟨k, m⟩ : SeqRec Int)) <|
  pick n s (destructorFuncName recDatatype ⟨"len", ()⟩) (wS (arr [recTy .int] .int))
    (fun (r : SeqRec Int) => r.len) <|
  pick n s (destructorFuncName recDatatype ⟨"elems", ()⟩) (wS (arr [recTy .int] (mapTy .int .int)))
    (fun (r : SeqRec Int) => r.elems) <|
  pick n s (helperName "Junk" .int) (wS (mapTy .int .int)) wJ <|
  pick n s (helperName "Oob" .int) (wS (arr [recTy .int, .int] .int))
    (fun (_ : SeqRec Int) (_ : Int) => (0 : Int)) <|
  pick n s (helperName "Append" .int) (wS (arr [recTy .int, recTy .int] (recTy .int)))
    (fun (r t : SeqRec Int) => append wJ r t) <|
  pick n s (helperName "Take" .int) (wS (arr [recTy .int, .int] (recTy .int)))
    (fun (r : SeqRec Int) (k : Int) => take wJ r k) <|
  pick n s (helperName "Drop" .int) (wS (arr [recTy .int, .int] (recTy .int)))
    (fun (r : SeqRec Int) (k : Int) => drop wJ 0 r k) <|
  pick n s "Int.Add" (wS (arr [.int, .int] .int)) (fun (x y : Int) => x + y) <|
  pick n s "Int.Le" (wS (arr [.int, .int] .bool)) (fun (x y : Int) => decide (x ≤ y)) <|
  pick n s "Int.Lt" (wS (arr [.int, .int] .bool)) (fun (x y : Int) => decide (x < y)) <|
  pick n s "Int.Sub" (wS (arr [.int, .int] .int)) (fun (x y : Int) => x - y) <|
  pick n s "Bool.And" (wS (arr [.bool, .bool] .bool)) (fun (x y : Bool) => x && y) <|
  pick n s "Bool.Implies" (wS (arr [.bool, .bool] .bool)) (fun (x y : Bool) => !x || y) <|
  pick n s "select" (wS (arr [mapTy .int .int, .int] .int))
    (fun (m : Int → Int) (i : Int) => m i) <|
  pick n s "update" (wS (arr [mapTy .int .int, .int, .int] (mapTy .int .int)))
    (fun (m : Int → Int) (i v : Int) => store m i v) <|
  default

/-- `RecModel` can be met: at element type `int`, the witness interpretation `wI` reads records
    as themselves. -/
theorem recModel_int :
    RecModel wTc wI wVt .int wJ (fun _ _ => (0 : Int)) (0 : Int) where
  mk_read n m := by
    simp (config := { decide := true }) [recRead, wI, pick, wS, arr, recTy, mapTy, recName] <;> rfl
  junk := by
    simp (config := { decide := true }) [wI, pick, wS, mapTy] <;> rfl
  oob_eq r i := by
    simp (config := { decide := true }) [wI, pick, wS, arr, recTy, recName] <;> rfl
  append r t := by
    simp (config := { decide := true }) [recRead, wI, pick, wS, arr, recTy, mapTy, recName] <;> rfl
  take r n := by
    simp (config := { decide := true }) [recRead, wI, pick, wS, arr, recTy, mapTy, recName] <;> rfl
  drop r n := by
    simp (config := { decide := true }) [recRead, wI, pick, wS, arr, recTy, mapTy, recName] <;> rfl

/-- `Builtins` can be met by the same interpretation, so the assumptions of every rule theorem
    can be met together. -/
theorem builtins_int : Builtins wTc wI wVt .int where
  add := by
    simp (config := { decide := true }) [wI, pick, wS, arr] <;> rfl
  le := by
    simp (config := { decide := true }) [wI, pick, wS, arr] <;> rfl
  lt := by
    simp (config := { decide := true }) [wI, pick, wS, arr] <;> rfl
  sub := by
    simp (config := { decide := true }) [wI, pick, wS, arr] <;> rfl
  and := by
    simp (config := { decide := true }) [wI, pick, wS, arr] <;> rfl
  implies := by
    simp (config := { decide := true }) [wI, pick, wS, arr] <;> rfl
  select := by
    simp (config := { decide := true }) [wI, pick, wS, arr, mapTy] <;> rfl
  update := by
    simp (config := { decide := true }) [wI, pick, wS, arr, mapTy] <;> rfl

end Witness

/-! ## Core's interpretation meets `Builtins` -/

section FactoryInterp

open FactoryInterpModel

/-- Core's interpretation of its factory (`FactoryInterpModel.opInterp`) meets `Builtins` at
    every element type and valuation of the type variables. -/
theorem builtins_factoryInterp [Extension] [ExtensionOp] (vt : TyVarVal) (a : LMonoTy) :
    Builtins FactoryInterpModel.tcInterp FactoryInterpModel.opInterp vt a where
  add := opInterp_intAdd
  le := opInterp_intLe
  lt := opInterp_intLt
  sub := opInterp_intSub
  and := opInterp_boolAnd
  implies := opInterp_boolImplies
  select := by
    refine funext fun (m : MapC .int (a.substTyVars vt)) =>
      funext fun (i : SortDenote tcInterp .int) => ?_
    refine (opInterp_select .int (a.substTyVars vt) .int (a.substTyVars vt) m i).trans ?_
    simp only [coeS_self]
  update := by
    refine funext fun (m : MapC .int (a.substTyVars vt)) =>
      funext fun (i : SortDenote tcInterp .int) =>
      funext fun (x : SortDenote tcInterp (a.substTyVars vt)) =>
      funext fun (j : SortDenote tcInterp .int) => ?_
    refine (opInterp_update .int (a.substTyVars vt) .int (a.substTyVars vt) .int
      (a.substTyVars vt) m i x j).trans ?_
    simp only [coeS_self, store]
    rw [coeS_self]
    split <;> split <;> first | rfl | contradiction

end FactoryInterp

end

end Core.SeqRecordRewriteProps
