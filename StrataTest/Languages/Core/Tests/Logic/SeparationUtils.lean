/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataTest.Languages.Core.Tests.Logic.HoareUtils
public import Strata.Languages.Core.Logic.Separation
public import Strata.Languages.Core.Logic.SeparationUsingMapHeapProps
public import Strata.Languages.Core.Logic.SeparationUsingMapHeapPreludeProps
public import Strata.Languages.Core.Logic.ContractToSeparationTriple
public import Strata.Languages.Core.ProgramProps
public import Strata.DL.Lambda.Denote.LExprDenoteCompute
public import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalProps
import all Strata.DL.Lambda.Denote.LExprDenoteProps
import Strata.DL.Lambda.Denote.LExprDenoteSubst
import all Strata.DL.Lambda.Denote.LExprDenote
import all Strata.DL.Lambda.Denote.LExprDenoteCompute
import all Strata.DL.Lambda.DenoteEval.LExprDenoteEval
import all Strata.DL.Lambda.FactoryProps

set_option allowUnsafeReducibility true

attribute [local semireducible] Lambda.LExpr.typeCheck

/-! # Shared formulas of the separation-logic tests

The formulas of the contracts of the `Separation*.lean` tests, as Core expressions, with the
lemmas reading them through their denotation: `Swap`'s and `Sort`'s (`SeparationTotalUsingHoare`,
`SeparationTotal`, `SeparationBubbleSort`), and the list reversal's (`SeparationListReverse`).

## The formulas of `Swap`'s contracts in `SeparationTotalUsingHoare.lean` and
`SeparationTotal.lean`

`Swap`'s contract states separating conjunctions with `Map.sepConj`, whose predicates are
`fun` terms over maps.
This module spells out its preconditions and postconditions as Core expressions,
and reads them through their denotation, which the Hoare logic's evaluation of a condition
reduces to (`eval_tt_iff`). About the whole heap (`SeparationTotalUsingHoare.lean`), with
the precondition `owns` and the postcondition `swapped`:

- `owns_of_eval`: where `owns` evaluates to `true`, the two addresses differ, and Lean maps `hab`
  and `hr` split the heap, `hab` allocating exactly the two addresses: `owns` nests
  `Map.sepConj`, read through `mapSepConj_iff_split`, and the inner split is read cell by cell
  (`mapSplit_iff_cells`);
- `eval_swapped`: given such witnesses for the final heap and the entry heap `old h`, `swapped`
  evaluates to `true`.
- `eval_owns`: where the heap allocates two distinct addresses, `owns` evaluates to `true`; the
  two cells are written over the constant map `mapConst(None())` (`Core.select_mapConst`);
- `swapped_of_eval`: where `swapped` evaluates to `true`, the final heap holds at each address
  the cell of the entry heap at the other, and the entry heap's cells elsewhere. The two last
  are what a caller of `Swap` needs (`SeparationBubbleSort.lean`).

About the fragment the procedure owns (`SeparationTotal.lean`), with the precondition
`ownsFragE` and the postcondition `swappedFragE`:

- `ownsFrag_of_eval`: where `ownsFragE`, or `ownsAtE x` of another heap `x`, evaluates to
  `true`, the two addresses differ and the heap allocates exactly them;
- `eval_swappedFrag`: where the heap allocates exactly the two addresses, holding at each the
  cell of the entry heap `old h` at the other, `swappedFragE` evaluates to `true`.

A caller of `Swap`'s separation specification (`SeparationBubbleSort.lean`) reads its fragment
clauses at the fragments it splits off the whole heap:

- `split_owned` splits off the two cells, and `eval_ownsAt` establishes `owns` of them;
- `swappedFrag_of_eval` reads `swapped` back, and `ownsFrag_of_eval` the `owns` that the
  whole-heap postcondition restates of the entry fragment;
- `swap_cells_of_splits` joins the swapped fragment with the rest of the heap;
- `eval_and` and `and_of_eval` establish and read conjunctions.

The denotation is built one node at a time with `Lambda.Denotes`, with rules for Core's
`Bool.And`, `Bool.Implies` and `Bool.Not` (`denotes_and`, `denotes_imp`, `denotes_not`) and for
`fun` terms (`Lambda.Denotes.abs_denote`).

## Helpers shared by the tests

The last section holds helpers several tests share that do not depend on their programs: the
heaps `strHeap` and `nodeHeap`, cells and maps of `strHeap`
(`cellVal`, `heapVal`, `two`, `heapOf_two`, `AllocVal`, …), `withHeapMaps_other`, the readings
`of_eval_tt`, `of_eval_ff` and `intIn`, and the facts `foldl_addToRuntimeFactory_procs`,
`boolOps_before` and `heapFactory_before` about the table a procedure sees.
-/

public section

namespace Strata.SeparationUtils

open Imperative Strata.HoareUtils Core.Logic Core.Logic.Separation
open Core.Logic.SeparationUsingMapHeapPrelude (aId hId hOldId tvK tvT cellTyAt heapTyAt noneEAt
  mvAt)

/-- The sort of an integer address under the runtime factory `f`. -/
abbrev intS (f : Core.Expression.Factory) : Lambda.LSort := AddrKind.int.keySort f

/-- **Reading a map with integer keys after a write** (`Core.select_update` at the key sort
    `int`, with the keys read as integers). -/
theorem sel_update_int {f : Core.Expression.Factory}
    (hupd : f.factory["update"]? = some Core.mapUpdateFunc.func) {S : Lambda.LSort}
    (m : Int → Lambda.SortDenote f.model.tcInterp S) (k : Int) (v : Lambda.SortDenote
      f.model.tcInterp S)
    (k' : Int) :
    Core.selectInterp f.model (intS f) S (Core.updateInterp f.model (intS f) S m k v) k' =
      if k' = k then v else Core.selectInterp f.model (intS f) S m k' :=
  Core.select_update (K := intS f) f.model hupd m k v k' (hdec := Int.decEq _ _)

/-- Integer addresses compare as integers. -/
instance (f : Core.Expression.Factory) :
    DecidableEq (Lambda.SortDenote f.model.tcInterp (intS f)) :=
  inferInstanceAs (DecidableEq Int)

/-- The variable `b`. -/
@[expose] def bId : Core.Expression.Ident := ⟨"b", ()⟩
/-- The type of a cell's data at `Swap`, `string`. -/
abbrev dataTy : Lambda.LMonoTy := .tcons "string" []
/-- The type of a cell's value at `Swap`, `Option (Cell int string)`. -/
abbrev cellTy : Lambda.LMonoTy := cellTyAt .int dataTy
/-- The heap's type at `Swap`, `Map int (Option (Cell int string))`. -/
abbrev heapTy : Lambda.LMonoTy := heapTyAt .int dataTy
/-- `None()`, with the metadata the translation leaves. -/
abbrev noneE : Core.Expression.Expr := noneEAt .int dataTy
/-- A heap-annotated variable. -/
abbrev mv (x : Core.Expression.Ident) : Core.Expression.Expr := mvAt .int dataTy x
/-- A bound variable. -/
abbrev bv (i : Nat) : Core.Expression.Expr := .bvar Core.valueLoc i
/-- `x && y`. -/
abbrev andE (x y : Core.Expression.Expr) : Core.Expression.Expr :=
  .app Core.valueLoc (.app Core.valueLoc
    (.op Core.valueLoc ⟨"Bool.And", ()⟩ (some (.arrow .bool (.arrow .bool .bool)))) x) y
/-- `x ==> y`. -/
abbrev impE (x y : Core.Expression.Expr) : Core.Expression.Expr :=
  .app Core.valueLoc (.app Core.valueLoc
    (.op Core.valueLoc ⟨"Bool.Implies", ()⟩ (some (.arrow .bool (.arrow .bool .bool)))) x) y
/-- `!x`. -/
abbrev notE (x : Core.Expression.Expr) : Core.Expression.Expr :=
  .app Core.valueLoc (.op Core.valueLoc ⟨"Bool.Not", ()⟩ (some (.arrow .bool .bool))) x
/-- `m[k]`, of a heap `m` with addresses of type `K` and data of type `D`. -/
abbrev selEAt (K D : Lambda.LMonoTy) (m k : Core.Expression.Expr) : Core.Expression.Expr :=
  .app Core.valueLoc (.app Core.valueLoc
    (.op Core.valueLoc ⟨"select", ()⟩ (some (.arrow (heapTyAt K D) (.arrow K (cellTyAt K D)))))
      m) k
/-- `m[k]`, of a heap `m`. -/
abbrev selE (m k : Core.Expression.Expr) : Core.Expression.Expr := selEAt .int dataTy m k
/-- `Map.sepConj(h, P1, P2, None())`. -/
abbrev sepConjE (h P1 P2 : Core.Expression.Expr) : Core.Expression.Expr :=
  .app Core.valueLoc (.app Core.valueLoc (.app Core.valueLoc (.app Core.valueLoc
    (.op Core.valueLoc ⟨"Map.sepConj", ()⟩ (some (Core.mapSepConjTy .int cellTy))) h) P1) P2) noneE
/-- `fun n : Map int (Option (Cell int string)) => body`. -/
abbrev lamE (n : String) (body : Core.Expression.Expr) : Core.Expression.Expr :=
  .abs Core.valueLoc n (some heapTy) body
/-- `true`. -/
abbrev trueE : Core.Expression.Expr := .boolConst Core.valueLoc true
/-- `exists n : Map int (Option (Cell int string)) :: body`. -/
abbrev exMap (n : String) (body : Core.Expression.Expr) : Core.Expression.Expr :=
  .quant Core.valueLoc .exist n (some heapTy) (bv 0) body
/-- `m[k] != None()`, of a heap `m` with addresses of type `K` and data of type `D`. -/
abbrev allocEAt (K D : Lambda.LMonoTy) (m k : Core.Expression.Expr) : Core.Expression.Expr :=
  notE (.eq Core.valueLoc (selEAt K D m k) (noneEAt K D))
/-- The first formal of `singleton`, the heap. -/
@[expose] def smId : Core.Expression.Ident := ⟨"m", ()⟩
/-- The second formal of `singleton`, the address. -/
@[expose] def sxId : Core.Expression.Ident := ⟨"x", ()⟩
/-- The address formal `x` of `singleton` and `pointsTo`, of type `K`. -/
abbrev sxE : Core.Expression.Expr := .read Core.valueLoc sxId (some tvK)
/-- The body of `singleton<K, T>(m, x)`, `m[x] != None() && (forall k : K :: k != x ==>
    m[k] == None())`, every metadata replaced by `valueLoc`: `m` allocates exactly `x`. -/
abbrev singletonBodyE : Core.Expression.Expr :=
  andE (allocEAt tvK tvT (mvAt tvK tvT smId) sxE)
    (.quant Core.valueLoc .all "k" (some tvK) (bv 0)
      (impE (notE (.eq Core.valueLoc (bv 0) sxE))
        (.eq Core.valueLoc (selEAt tvK tvT (mvAt tvK tvT smId) (bv 0)) (noneEAt tvK tvT))))
/-- The third formal of `pointsTo`, the value. -/
@[expose] def svId : Core.Expression.Ident := ⟨"v", ()⟩
/-- The body of `pointsTo<K, T>(m, x, v)`, `v != None() && m[x] == v && (forall k : K ::
    k != x ==> m[k] == None())`, every metadata replaced by `valueLoc`. -/
abbrev pointsToBodyE : Core.Expression.Expr :=
  andE (andE (notE (.eq Core.valueLoc (.read Core.valueLoc svId (some (cellTyAt tvK tvT)))
        (noneEAt tvK tvT)))
      (.eq Core.valueLoc (selEAt tvK tvT (mvAt tvK tvT smId) sxE)
        (.read Core.valueLoc svId (some (cellTyAt tvK tvT)))))
    (.quant Core.valueLoc .all "k" (some tvK) (bv 0)
      (impE (notE (.eq Core.valueLoc (bv 0) sxE))
        (.eq Core.valueLoc (selEAt tvK tvT (mvAt tvK tvT smId) (bv 0)) (noneEAt tvK tvT))))
/-- `pointsTo(m, x, w)`. -/
abbrev pointsToE (m x w : Core.Expression.Expr) : Core.Expression.Expr :=
  .app Core.valueLoc (.app Core.valueLoc (.app Core.valueLoc (.op Core.valueLoc ⟨"pointsTo", ()⟩
    (some (.arrow heapTy (.arrow .int (.arrow cellTy .bool))))) m) x) w
/-- `singleton(m, x)`. -/
abbrev singletonE (m x : Core.Expression.Expr) : Core.Expression.Expr :=
  .app Core.valueLoc (.app Core.valueLoc (.op Core.valueLoc ⟨"singleton", ()⟩
    (some (.arrow heapTy (.arrow .int .bool)))) m) x
/-- `fun r : Map int (Option (Cell int string)) => r == hr`, of the rest `hr` bound just outside. -/
abbrev restE : Core.Expression.Expr := lamE "r" (.eq Core.valueLoc (bv 0) (bv 1))
/-- `Map.sepConj(hab, P1, P2, None())` of the heap `hab` bound just outside, with `P1` and `P2`
    predicates of the heap bound just inside them. -/
abbrev twoE (P1 P2 : Core.Expression.Expr) : Core.Expression.Expr :=
  sepConjE (bv 0) (lamE "ha" P1) (lamE "hb" P2)
/-- `Swap`'s postcondition `swapped`. -/
abbrev swappedE : Core.Expression.Expr :=
  exMap "hr" (andE
    (sepConjE (mv hOldId) (lamE "hab" (twoE (singletonE (bv 0) (v aId))
      (singletonE (bv 0) (v bId)))) restE)
    (sepConjE (mv hId) (lamE "hab" (twoE (pointsToE (bv 0) (v aId) (selE (mv hOldId) (v bId)))
      (pointsToE (bv 0) (v bId) (selE (mv hOldId) (v aId))))) restE))

/-- `Swap`'s precondition `owns`. -/
abbrev ownsE : Core.Expression.Expr :=
  sepConjE (mv hId) (lamE "hab" (twoE (singletonE (bv 0) (v aId)) (singletonE (bv 0) (v bId))))
    (lamE "hr" trueE)

/-- `Map.sepConj(x, fun ha => singleton(ha, a), fun hb => singleton(hb, b), None())`: the heap
    `x` is a cell at `a` and one at `b`. -/
abbrev ownsAtE (x : Core.Expression.Ident) : Core.Expression.Expr :=
  sepConjE (mv x) (lamE "ha" (singletonE (bv 0) (v aId))) (lamE "hb" (singletonE (bv 0) (v bId)))

/-- The fragment reading of `Swap`'s precondition (`Separation.Procedure.contractPreAt`),
    `Map.sepConj(h, fun ha => singleton(ha, a), fun hb => singleton(hb, b), None())`: the
    fragment is a cell at `a` and one at `b`. -/
abbrev ownsFragE : Core.Expression.Expr := ownsAtE hId

/-- The fragment reading of `Swap`'s postcondition (`Separation.Procedure.contractPostAt`),
    `Map.sepConj(h, fun ha => pointsTo(ha, a, old(h)[b]), fun hb => pointsTo(hb, b, old(h)[a]),
    None())`: the fragment holds at `a` the entry cell at `b`, and at `b` the one at `a`. -/
abbrev swappedFragE : Core.Expression.Expr :=
  sepConjE (mv hId) (lamE "ha" (pointsToE (bv 0) (v aId) (selE (mv hOldId) (v bId))))
    (lamE "hb" (pointsToE (bv 0) (v bId) (selE (mv hOldId) (v aId))))

section Formulas
variable {tc : Lambda.TyConstrInterp} {op : Lambda.OpInterp tc}
  {fv : Lambda.FreeVarVal Core.CoreLParams tc} {vt : Lambda.TyVarVal} {Δ : List Lambda.LMonoTy}
  {bvv : Lambda.BVarVal tc vt Δ}

/-- `x && y` denotes the conjunction of what `x` and `y` denote, where `Bool.And` is
    conjunction. -/
private theorem denotes_and
    (hAnd : ∀ a b : Bool, (op "Bool.And" (Lambda.LSort.mkArrow .bool [.bool, .bool]) a b : Bool) =
      (a && b))
    {e₁ e₂ : Core.Expression.Expr} {h₁ : Lambda.LExpr.HasTypeA Δ e₁ .bool}
    {h₂ : Lambda.LExpr.HasTypeA Δ e₂ .bool} {h : Lambda.LExpr.HasTypeA Δ (andE e₁ e₂) .bool}
    {x y : Bool} (hd₁ : Lambda.Denotes tc op fv vt bvv e₁ .bool h₁ x)
    (hd₂ : Lambda.Denotes tc op fv vt bvv e₂ .bool h₂ y) :
    Lambda.Denotes tc op fv vt bvv (andE e₁ e₂) .bool h (x && y) := by
  rw [← hAnd]
  exact Lambda.Denotes.app (h_fn := .app .op h₁) (h_arg := h₂) bvv
    (Lambda.Denotes.app (h_fn := .op) (h_arg := h₁) bvv Lambda.Denotes.op_ann hd₁) hd₂

/-- `x ==> y` denotes the implication of what `x` and `y` denote, where `Bool.Implies` is
    implication. -/
private theorem denotes_imp
    (hImp : ∀ a b : Bool,
      (op "Bool.Implies" (Lambda.LSort.mkArrow .bool [.bool, .bool]) a b : Bool) = (!a || b))
    {e₁ e₂ : Core.Expression.Expr} {h₁ : Lambda.LExpr.HasTypeA Δ e₁ .bool}
    {h₂ : Lambda.LExpr.HasTypeA Δ e₂ .bool} {h : Lambda.LExpr.HasTypeA Δ (impE e₁ e₂) .bool}
    {x y : Bool} (hd₁ : Lambda.Denotes tc op fv vt bvv e₁ .bool h₁ x)
    (hd₂ : Lambda.Denotes tc op fv vt bvv e₂ .bool h₂ y) :
    Lambda.Denotes tc op fv vt bvv (impE e₁ e₂) .bool h (!x || y) := by
  rw [← hImp]
  exact Lambda.Denotes.app (h_fn := .app .op h₁) (h_arg := h₂) bvv
    (Lambda.Denotes.app (h_fn := .op) (h_arg := h₁) bvv Lambda.Denotes.op_ann hd₁) hd₂

/-- `!x` denotes the negation of what `x` denotes, where `Bool.Not` is negation. -/
private theorem denotes_not
    (hNot : ∀ a : Bool, (op "Bool.Not" (Lambda.LSort.mkArrow .bool [.bool]) a : Bool) = !a)
    {e : Core.Expression.Expr} {h₁ : Lambda.LExpr.HasTypeA Δ e .bool}
    {h : Lambda.LExpr.HasTypeA Δ (notE e) .bool} {x : Bool}
    (hd : Lambda.Denotes tc op fv vt bvv e .bool h₁ x) :
    Lambda.Denotes tc op fv vt bvv (notE e) .bool h (!x) := by
  rw [← hNot]
  exact Lambda.Denotes.app (h_fn := .op) (h_arg := h₁) bvv Lambda.Denotes.op_ann hd
end Formulas

/-- The model of `f` interprets Core's Boolean connectives `Bool.And`, `Bool.Implies` and
    `Bool.Not` as conjunction, implication and negation. -/
structure BoolOps (f : Core.Expression.Factory) : Prop where
  /-- `Bool.And` is conjunction. -/
  and : ∀ a b : Bool,
    (f.model.opInterp "Bool.And" (Lambda.LSort.mkArrow .bool [.bool, .bool]) a b : Bool) = (a && b)
  /-- `Bool.Implies` is implication. -/
  imp : ∀ a b : Bool,
    (f.model.opInterp "Bool.Implies" (Lambda.LSort.mkArrow .bool [.bool, .bool]) a b : Bool) =
      (!a || b)
  /-- `Bool.Not` is negation. -/
  not : ∀ a : Bool, (f.model.opInterp "Bool.Not" (Lambda.LSort.mkArrow .bool [.bool]) a : Bool) = !a

/-- What a formula denotes in the store `σ`. -/
noncomputable def dval (f : Core.Expression.Factory) (σ : Core.CoreStore)
    (e : Core.Expression.Expr) (h : e.HasTypeA [] .bool) : Bool :=
  letI := f.model.allInhabited
  Lambda.LExpr.denote f.model.tcInterp f.model.opInterp
    (Lambda.ValStore.fvarVal (T := Core.CoreLParams) f.model.tcInterp σ) f.tyVarVal .nil e .bool h

/-- A formula whose free variables carry the annotations of the store's values, and which the
    store binds, evaluates to `true` exactly when it denotes `true`. -/
theorem eval_tt_iff {f : Core.Expression.Factory} {σ : Core.CoreStore}
    {e : Core.Expression.Expr}
    (hann : e.annotateFvars (Lambda.ValStore.ann (T := Core.CoreLParams) σ) = e)
    (hdef : Lambda.ValStore.Defines (T := Core.CoreLParams) σ f.model.tcInterp e)
    (ht : e.HasTypeA [] .bool) :
    Core.Expression.eval f σ e = some (HasBool.ttVal f) ↔ dval f σ e ht = true := by
  show Lambda.LExpr.denoteEval f σ e = some (Lambda.SemValue.ofBool _ true) ↔ _
  rw [Lambda.LExpr.denoteEval_eq_ofBool_iff (T := Core.CoreLParams)]
  unfold dval
  constructor
  · rintro ⟨-, h, hv⟩
    revert h
    rw [hann]
    exact fun _ hv => hv
  · intro hv
    refine ⟨hdef, ?_⟩
    rw [hann]
    exact ⟨ht, hv⟩

/-- A store binding `x` to `w` gives `x` its value at `w`'s sort. -/
theorem fvarVal_eq {tc : Lambda.TyConstrInterp} [Lambda.TyConstrInterp.AllInhabited tc]
    {σ : Core.CoreStore} {x : Core.Expression.Ident} {s : Lambda.LSort}
    {w : Lambda.SortDenote tc s} (hx : σ x = some ⟨tc, s, w⟩) :
    Lambda.ValStore.fvarVal (T := Core.CoreLParams) tc σ x s = w := by
  unfold Lambda.ValStore.fvarVal
  rw [hx]
  show ((Lambda.SemValue.read ⟨tc, s, w⟩ tc s)).getD default = w
  rw [Lambda.SemValue.read_self]
  rfl

/-- The model's `select` on heaps. -/
noncomputable abbrev selI (f : Core.Expression.Factory) :
    Lambda.TyDenote f.model.tcInterp f.tyVarVal heapTy → Int →
      Lambda.TyDenote f.model.tcInterp f.tyVarVal cellTy :=
  f.model.opInterp "select"
    ((Lambda.LMonoTy.arrow heapTy (.arrow .int cellTy)).substTyVars f.tyVarVal)

/-- The model's `None()`. -/
noncomputable abbrev noneI (f : Core.Expression.Factory) :
    Lambda.TyDenote f.model.tcInterp f.tyVarVal cellTy :=
  f.model.opInterp "None" (cellTy.substTyVars f.tyVarVal)

/-- The model's `Map.split` on heaps. -/
noncomputable abbrev splitI (f : Core.Expression.Factory) :
    Lambda.TyDenote f.model.tcInterp f.tyVarVal heapTy →
      Lambda.TyDenote f.model.tcInterp f.tyVarVal heapTy →
      Lambda.TyDenote f.model.tcInterp f.tyVarVal heapTy →
      Lambda.TyDenote f.model.tcInterp f.tyVarVal cellTy → Bool :=
  f.model.opInterp "Map.split" ((Core.mapSplitTy .int cellTy).substTyVars f.tyVarVal)

/-- **Two disjoint cells.**  A map split cell by cell into a map allocating exactly `ia` and one
    allocating exactly `ib` allocates exactly `ia` and `ib`, which differ. -/
private theorem two_of_split {α : Type} {d : α} {mab ma mb : Int → α} {ia ib : Int}
    (hc : ∀ k, Core.mapSplitCell (mab k) (ma k) (mb k) d = true)
    (hna : ma ia ≠ d) (hoa : ∀ k, k ≠ ia → ma k = d)
    (hnb : mb ib ≠ d) (hob : ∀ k, k ≠ ib → mb k = d) :
    ia ≠ ib ∧ mab ia ≠ d ∧ mab ib ≠ d ∧ ∀ k, k ≠ ia → k ≠ ib → mab k = d := by
  have hne : ia ≠ ib := fun heq => by
    subst heq
    rcases Core.mapSplitCell_eq_true.mp (hc ia) with h | h
    · exact hna h.1
    · exact hnb h.2.1
  refine ⟨hne, ?_, ?_, fun k hka hkb => ?_⟩
  · rcases Core.mapSplitCell_eq_true.mp (hc ia) with h | h
    · exact absurd h.1 hna
    · rw [h.2.2]; exact hna
  · rcases Core.mapSplitCell_eq_true.mp (hc ib) with h | h
    · rw [h.2]; exact hnb
    · exact absurd (hoa ib (Ne.symm hne)) h.1
  · rcases Core.mapSplitCell_eq_true.mp (hc k) with h | h
    · rw [h.2]; exact hob k hkb
    · exact absurd (hoa k hka) h.1

/-- The model's `singleton`. -/
noncomputable abbrev singletonI (f : Core.Expression.Factory) :
    Lambda.TyDenote f.model.tcInterp f.tyVarVal heapTy → Int → Bool :=
  f.model.opInterp "singleton"
    ((Lambda.LMonoTy.arrow heapTy (.arrow .int .bool)).substTyVars f.tyVarVal)

/-- The model's `pointsTo`. -/
noncomputable abbrev pointsToI (f : Core.Expression.Factory) :
    Lambda.TyDenote f.model.tcInterp f.tyVarVal heapTy → Int →
      Lambda.TyDenote f.model.tcInterp f.tyVarVal cellTy → Bool :=
  f.model.opInterp "pointsTo"
    ((Lambda.LMonoTy.arrow heapTy (.arrow .int (.arrow cellTy .bool))).substTyVars f.tyVarVal)

/-- A free-variable valuation; the bodies of `singleton` and `pointsTo` read only their
    formals. -/
private noncomputable def someFv (f : Core.Expression.Factory) :
    Lambda.FreeVarVal Core.CoreLParams f.model.tcInterp :=
  fun _ s => @default _ (@Lambda.SortDenote.instInhabited f.model.tcInterp f.model.allInhabited s)

/-- Replacing metadata keeps a denotation, read off the expression with the new metadata. -/
private theorem denote_eq_of_replaceMetadata {tc : Lambda.TyConstrInterp}
    {op : Lambda.OpInterp tc} {fv : Lambda.FreeVarVal Core.CoreLParams tc} {vt : Lambda.TyVarVal}
    {b e : Core.Expression.Expr} {τ : Lambda.LMonoTy}
    (hbe : b.replaceMetadata (fun _ => Core.valueLoc) = e)
    (hb : Lambda.LExpr.HasTypeA [] b τ) (he : Lambda.LExpr.HasTypeA [] e τ) :
    Lambda.LExpr.denote tc op fv vt .nil b τ hb = Lambda.LExpr.denote tc op fv vt .nil e τ he := by
  rw [Lambda.denote_replaceMetadata tc op fv vt .nil (fun _ => Core.valueLoc) hb]
  subst hbe
  rfl

/-- The type-variable valuation at which `Swap` uses the polymorphic `singleton` and `pointsTo`:
    `K` is `int`, and every other type variable, `T` among them, is `string`. -/
abbrev vtD (f : Core.Expression.Factory) : Lambda.TyVarVal :=
  fun x => if x = "K" then intS f else dataTy.substTyVars f.tyVarVal

/-- A user function the factory of `f` resolves `name` to, with the given formals and output
    type, whose body is `B` up to metadata. -/
structure UserFn (f : Core.Expression.Factory) (name : String)
    (inputs : List (Core.Expression.Ident × Lambda.LMonoTy)) (B : Core.Expression.Expr) : Prop where
  /-- The function the factory resolves the name to. -/
  fn_eq : ∃ fn : Lambda.LFunc Core.CoreLParams, f.factory[name]? = some fn ∧
    fn.name.name = name ∧ fn.inputs = inputs ∧ fn.output = .bool ∧
    ∃ b, fn.body = some b ∧ b.replaceMetadata (fun _ => Core.valueLoc) = B

/-- **A user function is its body.**  In every model of a factory resolving `name` to a function
    with a body, the function applied to arguments is the body's denotation at them. -/
private theorem userFn_interp {f : Core.Expression.Factory} (vt : Lambda.TyVarVal) {name : String}
    {inputs : List (Core.Expression.Ident × Lambda.LMonoTy)} {B : Core.Expression.Expr}
    (hu : UserFn f name inputs B) (hB : Lambda.LExpr.HasTypeA [] B .bool)
    (args : HList (Lambda.SortDenote f.model.tcInterp)
      ((inputs.map fun (x : Core.Expression.Ident × Lambda.LMonoTy) =>
        (x.fst, Lambda.LMonoTy.substTyVars vt x.snd)).map Prod.snd)) :
    (letI := f.model.allInhabited
     Lambda.SortDenote.applyArgs f.model.tcInterp (f.model.opInterp name
      (Lambda.LSort.mkArrow (Lambda.LMonoTy.substTyVars vt .bool)
        ((inputs.map fun (x : Core.Expression.Ident × Lambda.LMonoTy) =>
          (x.fst, Lambda.LMonoTy.substTyVars vt x.snd)).map Prod.snd))) args =
      Lambda.LExpr.denote f.model.tcInterp f.model.opInterp
        (Lambda.IdentInterp.withArgs (someFv f) (inputs.map
          fun (x : Core.Expression.Ident × Lambda.LMonoTy) =>
            (x.fst, Lambda.LMonoTy.substTyVars vt x.snd)) args)
        vt .nil B .bool hB) := by
  letI := f.model.allInhabited
  obtain ⟨fn, hfn, hname, hin, hout, b, hb, hbe⟩ := hu.fn_eq
  have hmem := Lambda.FactoryG.getElem?_some_implies_mem hfn
  have hget : f.factory[name]'hmem = fn := Lambda.FactoryG.getElem?_some_getElem hfn
  have hc := f.model.interpConsistent.1 name hmem b (by rw [hget]; exact hb)
  rw [hget] at hc
  obtain ⟨⟨nm, targs, ins, out, body, attr, cev, axs, pres, meas, hdl⟩, wf⟩ := fn
  simp only at hname hin hout hb hc
  subst hin hout
  have hbTy : Lambda.LExpr.HasTypeA [] b .bool := by
    rw [Lambda.LExpr.HasTypeA_iff_typeCheck, Lambda.replaceMetadata_typeCheck
      (fun _ => Core.valueLoc), hbe, ← Lambda.LExpr.HasTypeA_iff_typeCheck]
    exact hB
  have heq := hc vt (someFv f) hbTy args
  rw [hname] at heq
  exact heq.trans (denote_eq_of_replaceMetadata hbe hbTy hB)

/-- Whether the factory `F` resolves `name` to a function named `name` with the formals
    `inputs`, output `bool` and, up to metadata, the body `B`, checked by evaluation. -/
@[expose] def userFnShape (F : Lambda.Factory Core.CoreLParams) (name : String)
    (inputs : List (Core.Expression.Ident × Lambda.LMonoTy)) (B : Core.Expression.Expr) : Bool :=
  match F[name]? with
  | some fn => decide (fn.name.name = name) && decide (fn.inputs.toList = inputs) &&
      decide (fn.output = .bool) &&
      decide ((fn.body.map (·.replaceMetadata (fun _ => Core.valueLoc))) = some B)
  | none => false

/-- A runtime factory over a factory with the user function `userFnShape` checks has it. -/
theorem UserFn.of_shape {f : Core.Expression.Factory} {F : Lambda.Factory Core.CoreLParams}
    (hF : f.factory = F) {name : String} {inputs : List (Core.Expression.Ident × Lambda.LMonoTy)}
    {B : Core.Expression.Expr} (h : userFnShape F name inputs B = true) :
    UserFn f name inputs B := by
  unfold userFnShape at h
  rw [← hF] at h
  split at h
  · next fn hfn =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hname, hin⟩, hout⟩, hbody⟩ := h
    obtain ⟨b, hb, hbe⟩ := Option.map_eq_some_iff.mp hbody
    exact ⟨⟨fn, hfn, hname, hin, hout, b, hb, hbe⟩⟩
  · cases h

/-- `withArgs` at the first of the formals `[(x₀, τ₀), …]` reads the first argument. -/
private theorem withArgs_fst {f : Core.Expression.Factory} {vt : Lambda.TyVarVal}
    {x₀ : Core.Expression.Ident}
    {τ₀ : Lambda.LMonoTy} {rest : List (Core.Expression.Ident × Lambda.LMonoTy)}
    {v₀ : Lambda.SortDenote f.model.tcInterp (τ₀.substTyVars vt)}
    {vs : HList (Lambda.SortDenote f.model.tcInterp)
      ((rest.map fun (x : Core.Expression.Ident × Lambda.LMonoTy) =>
        (x.fst, Lambda.LMonoTy.substTyVars vt x.snd)).map Prod.snd)} :
    Lambda.IdentInterp.withArgs (someFv f) (((x₀, τ₀) :: rest).map
      fun (x : Core.Expression.Ident × Lambda.LMonoTy) =>
        (x.fst, Lambda.LMonoTy.substTyVars vt x.snd)) (.cons v₀ vs) x₀
      (τ₀.substTyVars vt) = v₀ :=
  Lambda.IdentInterp.withArgs_cons_self (T := Core.CoreLParams) _ _ _ _ _ _

/-- `withArgs` at a later formal reads the remaining arguments. -/
private theorem withArgs_rest {f : Core.Expression.Factory} {vt : Lambda.TyVarVal}
    {x₀ y : Core.Expression.Ident}
    {τ₀ : Lambda.LMonoTy} {s : Lambda.LSort} {rest : List (Core.Expression.Ident × Lambda.LMonoTy)}
    {v₀ : Lambda.SortDenote f.model.tcInterp (τ₀.substTyVars vt)}
    {vs : HList (Lambda.SortDenote f.model.tcInterp)
      ((rest.map fun (x : Core.Expression.Ident × Lambda.LMonoTy) =>
        (x.fst, Lambda.LMonoTy.substTyVars vt x.snd)).map Prod.snd)} (hne : y ≠ x₀) :
    Lambda.IdentInterp.withArgs (someFv f) (((x₀, τ₀) :: rest).map
      fun (x : Core.Expression.Ident × Lambda.LMonoTy) =>
        (x.fst, Lambda.LMonoTy.substTyVars vt x.snd)) (.cons v₀ vs) y s =
      Lambda.IdentInterp.withArgs (someFv f) (rest.map
        fun (x : Core.Expression.Ident × Lambda.LMonoTy) =>
          (x.fst, Lambda.LMonoTy.substTyVars vt x.snd)) vs y s :=
  Lambda.IdentInterp.withArgs_cons_of_ne (T := Core.CoreLParams) _ _ _ _ _ hne

/-- The formulas `(k != x) ==> m[k] == None()` at every `k` say that `m` allocates no cell
    other than `ix`. -/
private theorem onlyAt_iff {f : Core.Expression.Factory} {ix : Int}
    {m : Lambda.TyDenote f.model.tcInterp f.tyVarVal heapTy} :
    (∀ k : Int, (!(!@decide (k = ix) (Classical.propDecidable _)) ||
      @decide (selI f m k = noneI f) (Classical.propDecidable _)) = true) ↔
      ∀ k, k ≠ ix → selI f m k = noneI f := by
  refine forall_congr' fun k => ?_
  by_cases hk : k = ix
  · rw [@decide_eq_true _ (Classical.propDecidable _) hk]
    simp [hk]
  · rw [@decide_eq_false _ (Classical.propDecidable _) hk]
    simp only [Bool.not_false, Bool.not_true, Bool.false_or, ne_eq, hk, not_false_eq_true,
      forall_const]
    exact ⟨@of_decide_eq_true _ (Classical.propDecidable _),
      @decide_eq_true _ (Classical.propDecidable _)⟩

/-- **Reading `singleton`.**  In every model of a factory resolving `singleton` to the function
    `singleton<K, T>` with the formals `m : Map K (Option (Cell K T))` and `x : K` and, up to
    metadata, the body `singletonBodyE`, `singleton(m, ix)` at `T = string` holds exactly when
    `m` allocates exactly `ix`. -/
theorem singleton_iff {f : Core.Expression.Factory} (hops : BoolOps f)
    (hu : UserFn f "singleton" [(smId, heapTyAt tvK tvT), (sxId, tvK)] singletonBodyE)
    (m : Lambda.TyDenote f.model.tcInterp f.tyVarVal heapTy) (ix : Int) :
    singletonI f m ix = true ↔ selI f m ix ≠ noneI f ∧ ∀ k, k ≠ ix → selI f m k = noneI f := by
  letI := f.model.allInhabited
  have heq := userFn_interp (vtD f) hu (Lambda.LExpr.typeCheck_to_HasTypeA rfl)
    (.cons m (.cons ix .nil))
  change singletonI f m ix = _ at heq
  have hfm := withArgs_fst (f := f) (vt := vtD f) (x₀ := smId) (τ₀ := heapTyAt tvK tvT)
    (rest := [(sxId, tvK)]) (v₀ := m) (vs := .cons ix .nil)
  have hfx : Lambda.IdentInterp.withArgs (someFv f)
      ([(smId, heapTyAt tvK tvT), (sxId, tvK)].map
      fun (x : Core.Expression.Ident × Lambda.LMonoTy) =>
        (x.fst, Lambda.LMonoTy.substTyVars (vtD f) x.snd)) (.cons m (.cons ix .nil)) sxId
      (tvK.substTyVars (vtD f)) = ix :=
    (withArgs_rest (by simp [sxId, smId])).trans withArgs_fst
  rw [heq]
  constructor
  · intro hsg
    have h := Eq.mp (Lambda.denote_true_iff_of_Denotes (by
      repeat (any_goals (first
        | exact Lambda.LExpr.typeCheck_to_HasTypeA rfl
        | apply denotes_and hops.and
        | apply denotes_not hops.not
        | denotes_step)))) hsg
    simp only [Bool.and_eq_true, Bool.not_eq_true', Lambda.classical_decide_eq_true] at h
    obtain ⟨hn, hall⟩ := h
    refine ⟨?_, onlyAt_iff.mp fun k => ?_⟩
    · have hn' := @of_decide_eq_false _ (Classical.propDecidable _) hn
      rw [hfm, hfx] at hn'; exact hn'
    · have h' := Eq.mp (Lambda.denote_true_iff_of_Denotes (by
        repeat (any_goals (first
          | exact Lambda.LExpr.typeCheck_to_HasTypeA rfl
          | apply denotes_imp hops.imp
          | apply denotes_not hops.not
          | denotes_step)))) (hall k)
      rw [hfm, hfx] at h'
      exact h'
  · rintro ⟨hn, hall⟩
    refine Eq.mpr (Lambda.denote_true_iff_of_Denotes (by
      repeat (any_goals (first
        | exact Lambda.LExpr.typeCheck_to_HasTypeA rfl
        | apply denotes_and hops.and
        | apply denotes_not hops.not
        | denotes_step)))) ?_
    refine Eq.mpr (Bool.and_eq_true _ _) ⟨?_, ?_⟩
    · rw [hfm, hfx]
      exact (Bool.not_eq_true' _).mpr (@decide_eq_false _ (Classical.propDecidable _) hn)
    · refine @decide_eq_true _ (Classical.propDecidable _) fun k => ?_
      refine Eq.mpr (Lambda.denote_true_iff_of_Denotes (by
        repeat (any_goals (first
          | exact Lambda.LExpr.typeCheck_to_HasTypeA rfl
          | apply denotes_imp hops.imp
          | apply denotes_not hops.not
          | denotes_step)))) ?_
      rw [hfm, hfx]
      exact onlyAt_iff.mpr hall k

/-- The type-variable valuation at which a program uses the polymorphic `singleton` and
    `pointsTo` at the cell data type `D`: every type variable, `T` among them, is `D`. -/
abbrev vtAt (f : Core.Expression.Factory) (D : Lambda.LMonoTy) : Lambda.TyVarVal :=
  fun x => if x = "K" then intS f else D.substTyVars f.tyVarVal

/-- The formulas `(k != x) ==> m[k] == None()` at every `k` say that `m`, a heap with cell
    data of type `D`, allocates no cell other than `ix`. -/
private theorem onlyAt_iff_at {f : Core.Expression.Factory} {D : Lambda.LMonoTy} {ix : Int}
    {m : Int → Lambda.SortDenote f.model.tcInterp ((cellTyAt .int D).substTyVars f.tyVarVal)} :
    (∀ k : Int, (!(!@decide (k = ix) (Classical.propDecidable _)) ||
      @decide (Core.selectInterp f.model (intS f) _ m k =
        f.model.opInterp "None" ((cellTyAt .int D).substTyVars f.tyVarVal))
        (Classical.propDecidable _)) = true) ↔
      ∀ k, k ≠ ix → Core.selectInterp f.model (intS f) _ m k =
        f.model.opInterp "None" ((cellTyAt .int D).substTyVars f.tyVarVal) := by
  refine forall_congr' fun k => ?_
  by_cases hk : k = ix
  · rw [@decide_eq_true _ (Classical.propDecidable _) hk]
    simp [hk]
  · rw [@decide_eq_false _ (Classical.propDecidable _) hk]
    simp only [Bool.not_false, Bool.not_true, Bool.false_or, ne_eq, hk, not_false_eq_true,
      forall_const]
    exact ⟨@of_decide_eq_true _ (Classical.propDecidable _),
      @decide_eq_true _ (Classical.propDecidable _)⟩

/-- **Reading `pointsTo` at the cell data type `D`.**  In every model of a factory resolving
    `pointsTo` to the function `pointsTo<K, T>` with the formals `m : Map K (Option (Cell K T))`,
    `x : K` and `v : Option (Cell K T)` and, up to metadata, the body `pointsToBodyE`,
    `pointsTo(m, ix, w)` at `T = D` holds exactly when `w` is allocated and `m` allocates
    exactly `ix`, holding `w` there. -/
theorem pointsTo_iff_at {f : Core.Expression.Factory} (D : Lambda.LMonoTy) (hops : BoolOps f)
    (hu : UserFn f "pointsTo" [(smId, heapTyAt tvK tvT), (sxId, tvK), (svId, cellTyAt tvK tvT)]
      pointsToBodyE)
    (m : Int → Lambda.SortDenote f.model.tcInterp ((cellTyAt .int D).substTyVars f.tyVarVal))
    (ix : Int) (w : Lambda.SortDenote f.model.tcInterp ((cellTyAt .int D).substTyVars f.tyVarVal)) :
    (f.model.opInterp "pointsTo" ((Lambda.LMonoTy.arrow (heapTyAt .int D)
      (.arrow .int (.arrow (cellTyAt .int D) .bool))).substTyVars f.tyVarVal) m ix w : Bool) =
        true ↔
      w ≠ f.model.opInterp "None" ((cellTyAt .int D).substTyVars f.tyVarVal) ∧
      Core.selectInterp f.model (intS f) _ m ix = w ∧
        ∀ k, k ≠ ix → Core.selectInterp f.model (intS f) _ m k =
          f.model.opInterp "None" ((cellTyAt .int D).substTyVars f.tyVarVal) := by
  letI := f.model.allInhabited
  have heq := userFn_interp (vtAt f D) hu (Lambda.LExpr.typeCheck_to_HasTypeA rfl)
    (.cons m (.cons ix (.cons w .nil)))
  change (f.model.opInterp "pointsTo" ((Lambda.LMonoTy.arrow (heapTyAt .int D)
    (.arrow .int (.arrow (cellTyAt .int D) .bool))).substTyVars f.tyVarVal) m ix w : Bool) =
      _ at heq
  have hfm := withArgs_fst (f := f) (vt := vtAt f D) (x₀ := smId) (τ₀ := heapTyAt tvK tvT)
    (rest := [(sxId, tvK), (svId, cellTyAt tvK tvT)]) (v₀ := m) (vs := .cons ix (.cons w .nil))
  have hfx : Lambda.IdentInterp.withArgs (someFv f)
      ([(smId, heapTyAt tvK tvT), (sxId, tvK), (svId, cellTyAt tvK tvT)].map
      fun (x : Core.Expression.Ident × Lambda.LMonoTy) =>
        (x.fst, Lambda.LMonoTy.substTyVars (vtAt f D) x.snd))
      (.cons m (.cons ix (.cons w .nil))) sxId (tvK.substTyVars (vtAt f D)) = ix :=
    (withArgs_rest (by simp [sxId, smId])).trans withArgs_fst
  have hfv : Lambda.IdentInterp.withArgs (someFv f)
      ([(smId, heapTyAt tvK tvT), (sxId, tvK), (svId, cellTyAt tvK tvT)].map
      fun (x : Core.Expression.Ident × Lambda.LMonoTy) =>
        (x.fst, Lambda.LMonoTy.substTyVars (vtAt f D) x.snd))
      (.cons m (.cons ix (.cons w .nil))) svId ((cellTyAt tvK tvT).substTyVars (vtAt f D)) = w :=
    (withArgs_rest (by simp [svId, smId])).trans ((withArgs_rest (by simp [svId, sxId])).trans
      withArgs_fst)
  rw [heq]
  constructor
  · intro hpt
    have h := Eq.mp (Lambda.denote_true_iff_of_Denotes (by
      repeat (any_goals (first
        | exact Lambda.LExpr.typeCheck_to_HasTypeA rfl
        | apply denotes_and hops.and
        | apply denotes_not hops.not
        | denotes_step)))) hpt
    simp only [Bool.and_eq_true, Bool.not_eq_true', Lambda.classical_decide_eq_true] at h
    obtain ⟨⟨hn, hsel⟩, hall⟩ := h
    refine ⟨?_, ?_, onlyAt_iff_at.mp fun k => ?_⟩
    · have hn' := @of_decide_eq_false _ (Classical.propDecidable _) hn
      rw [hfv] at hn'; exact hn'
    · rw [hfm, hfx, hfv] at hsel; exact hsel
    · have h' := Eq.mp (Lambda.denote_true_iff_of_Denotes (by
        repeat (any_goals (first
          | exact Lambda.LExpr.typeCheck_to_HasTypeA rfl
          | apply denotes_imp hops.imp
          | apply denotes_not hops.not
          | denotes_step)))) (hall k)
      rw [hfm, hfx] at h'
      exact h'
  · rintro ⟨hn, hsel, hall⟩
    refine Eq.mpr (Lambda.denote_true_iff_of_Denotes (by
      repeat (any_goals (first
        | exact Lambda.LExpr.typeCheck_to_HasTypeA rfl
        | apply denotes_and hops.and
        | apply denotes_not hops.not
        | denotes_step)))) ?_
    refine Eq.mpr (Bool.and_eq_true _ _) ⟨Eq.mpr (Bool.and_eq_true _ _) ⟨?_, ?_⟩, ?_⟩
    · rw [hfv]
      exact (Bool.not_eq_true' _).mpr (@decide_eq_false _ (Classical.propDecidable _) hn)
    · rw [hfm, hfx, hfv]
      exact @decide_eq_true _ (Classical.propDecidable _) hsel
    · refine @decide_eq_true _ (Classical.propDecidable _) fun k => ?_
      refine Eq.mpr (Lambda.denote_true_iff_of_Denotes (by
        repeat (any_goals (first
          | exact Lambda.LExpr.typeCheck_to_HasTypeA rfl
          | apply denotes_imp hops.imp
          | apply denotes_not hops.not
          | denotes_step)))) ?_
      rw [hfm, hfx]
      exact onlyAt_iff_at.mpr hall k

/-- **Reading `pointsTo`.**  `pointsTo_iff_at` at `T = string`: `pointsTo(m, ix, w)` holds
    exactly when `w` is allocated and `m` allocates exactly `ix`, holding `w` there. -/
theorem pointsTo_iff {f : Core.Expression.Factory} (hops : BoolOps f)
    (hu : UserFn f "pointsTo" [(smId, heapTyAt tvK tvT), (sxId, tvK), (svId, cellTyAt tvK tvT)]
      pointsToBodyE)
    (m : Lambda.TyDenote f.model.tcInterp f.tyVarVal heapTy) (ix : Int)
    (w : Lambda.TyDenote f.model.tcInterp f.tyVarVal cellTy) :
    pointsToI f m ix w = true ↔
      w ≠ noneI f ∧ selI f m ix = w ∧ ∀ k, k ≠ ix → selI f m k = noneI f :=
  pointsTo_iff_at dataTy hops hu m ix w

/-- **Reading `owns`.**  Where `owns` denotes `true` at a store holding the heap `m` and the
    addresses `ia` and `ib`, the addresses differ, and some `hab` and `hr` split `m`, `hab`
    allocating exactly `ia` and `ib`. -/
private theorem owns_of_denote {f : Core.Expression.Factory} {σ : Core.CoreStore}
    (hops : BoolOps f) (hsep : f.factory["Map.sepConj"]? = some Core.mapSepConjFunc.func)
    (hsplit : f.factory["Map.split"]? = some Core.mapSplitFunc.func)
    (hsg : UserFn f "singleton" [(smId, heapTyAt tvK tvT), (sxId, tvK)] singletonBodyE)
    {m : Lambda.TyDenote f.model.tcInterp f.tyVarVal heapTy} {ia ib : Int}
    (hh : σ hId = some ⟨f.model.tcInterp, heapTy.substTyVars f.tyVarVal, m⟩)
    (ha : σ aId = some (Lambda.SemValue.ofInt f.model.tcInterp ia))
    (hb : σ bId = some (Lambda.SemValue.ofInt f.model.tcInterp ib))
    (hev : dval f σ ownsE (Lambda.LExpr.typeCheck_to_HasTypeA rfl) = true) :
    ia ≠ ib ∧ ∃ hab hr, splitI f m hab hr (noneI f) = true ∧ selI f hab ia ≠ noneI f ∧
      selI f hab ib ≠ noneI f ∧ ∀ k, k ≠ ia → k ≠ ib → selI f hab k = noneI f := by
  letI := f.model.allInhabited
  unfold dval at *
  have hfh := fvarVal_eq hh
  have hfa : Lambda.ValStore.fvarVal (T := Core.CoreLParams) f.model.tcInterp σ aId
      (intMono.substTyVars f.tyVarVal) = ia := fvarVal_eq ha
  have hfb : Lambda.ValStore.fvarVal (T := Core.CoreLParams) f.model.tcInterp σ bId
      (intMono.substTyVars f.tyVarVal) = ib := fvarVal_eq hb
  -- `owns` is `Map.sepConj` of the heap, the predicate `(a ↦ _ ∗ b ↦ _)` and `true`.
  have h1 := Eq.mp (Lambda.denote_true_iff_of_Denotes (by
    repeat (any_goals (first
      | exact Lambda.LExpr.typeCheck_to_HasTypeA rfl
      | apply Lambda.Denotes.abs_denote
      | denotes_step)))) hev
  obtain ⟨hab, hr, hs, h2, -⟩ := (Core.mapSepConj_iff_split f.model hsep hops.and
    (intS f) (cellTy.substTyVars f.tyVarVal) _ _ _ _).mp h1
  -- `hab` is `Map.sepConj` of the predicates `a ↦ _` and `b ↦ _`.
  have h3 := Eq.mp (Lambda.denote_true_iff_of_Denotes (by
    repeat (any_goals (first
      | exact Lambda.LExpr.typeCheck_to_HasTypeA rfl
      | apply Lambda.Denotes.abs_denote
      | denotes_step)))) h2
  obtain ⟨ma, mb, hs₂, h4, h5⟩ := (Core.mapSepConj_iff_split f.model hsep hops.and
    (intS f) (cellTy.substTyVars f.tyVarVal) _ _ _ _).mp h3
  -- Each is `singleton` of its address.
  have h6 := Eq.mp (Lambda.denote_true_iff_of_Denotes (by denotes)) h4
  have h7 := Eq.mp (Lambda.denote_true_iff_of_Denotes (by denotes)) h5
  rw [hfa] at h6
  rw [hfb] at h7
  obtain ⟨hna, hoa⟩ := (singleton_iff hops hsg ma ia).mp h6
  obtain ⟨hnb, hob⟩ := (singleton_iff hops hsg mb ib).mp h7
  have hc := (Core.mapSplit_iff_cells f.model hsplit _ _ _ _ _ _).mp hs₂
  obtain ⟨hne, hxa, hxb, hown⟩ := two_of_split (mab := selI f hab) (ma := selI f ma)
    (mb := selI f mb) hc hna hoa hnb hob
  refine ⟨hne, hab, hr, ?_, hxa, hxb, hown⟩
  change splitI f _ hab hr (noneI f) = true at hs
  rwa [hfh] at hs

/-- **Splitting off one of two cells.**  A map allocating exactly `ia` and `ib`, which differ,
    splits into a map allocating exactly `ia`, holding there what it holds, and one allocating
    exactly `ib`: each is the map with the other cell written unallocated. -/
private theorem split_two {f : Core.Expression.Factory}
    (hupd : f.factory["update"]? = some Core.mapUpdateFunc.func)
    (hsplit : f.factory["Map.split"]? = some Core.mapSplitFunc.func)
    {hab : Lambda.TyDenote f.model.tcInterp f.tyVarVal heapTy} {ia ib : Int} (hne : ia ≠ ib)
    (hown : ∀ k, k ≠ ia → k ≠ ib → selI f hab k = noneI f) :
    ∃ ma mb, splitI f hab ma mb (noneI f) = true ∧
      selI f ma ia = selI f hab ia ∧ (∀ k, k ≠ ia → selI f ma k = noneI f) ∧
      selI f mb ib = selI f hab ib ∧ (∀ k, k ≠ ib → selI f mb k = noneI f) := by
  have hsel : ∀ (m : Lambda.TyDenote f.model.tcInterp f.tyVarVal heapTy) (j k : Int),
      selI f (Core.updateInterp f.model (intS f) (cellTy.substTyVars f.tyVarVal) m j (noneI f)) k =
        if k = j then noneI f else selI f m k :=
    fun m j k => sel_update_int hupd m j (noneI f) k
  refine ⟨Core.updateInterp f.model (intS f) _ hab ib (noneI f),
    Core.updateInterp f.model (intS f) _ hab ia (noneI f),
    (Core.mapSplit_iff_cells f.model hsplit _ _ _ _ _ _).mpr fun (k : Int) => ?_, ?_, fun k
      hk => ?_, ?_,
    fun k hk => ?_⟩
  · change Core.mapSplitCell (selI f hab k) (selI f (Core.updateInterp f.model (intS f) _ hab ib _)
    k)
      (selI f (Core.updateInterp f.model (intS f) _ hab ia _) k) (noneI f) = true
    rw [hsel, hsel]
    rw [Core.mapSplitCell_eq_true]
    by_cases hka : k = ia
    · subst hka
      by_cases hn : selI f hab k = noneI f
      · exact .inl ⟨by simp [hne, hn], by simp [hn]⟩
      · exact .inr ⟨by simp [hne, hn], by simp, by simp [hne]⟩
    · by_cases hkb : k = ib
      · subst hkb; exact .inl ⟨by simp, by simp [hka]⟩
      · exact .inl ⟨by simp [hkb, hown k hka hkb], by simp [hka]⟩
  · rw [hsel]; simp [hne]
  · rw [hsel]
    by_cases hkb : k = ib
    · simp [hkb]
    · simp only [hkb, ↓reduceIte]; exact hown k hk hkb
  · rw [hsel]; simp [Ne.symm hne]
  · rw [hsel]
    by_cases hka : k = ia
    · simp [hka]
    · simp only [hka, ↓reduceIte]; exact hown k hka hk

/-- **Establishing `swapped`.**  The postcondition denotes `true` given the entry heap's split
    into `hab` and `hr`, the final heap's split into `hab2` and the same `hr`, `hab` allocating
    exactly `ia` and `ib`, and `hab2` allocating exactly the same addresses, holding there the
    entry heap's cells at the other address. -/
private theorem swapped_of {f : Core.Expression.Factory} {σ : Core.CoreStore}
    (hops : BoolOps f) (hsep : f.factory["Map.sepConj"]? = some Core.mapSepConjFunc.func)
    (hsplit : f.factory["Map.split"]? = some Core.mapSplitFunc.func)
    (hupd : f.factory["update"]? = some Core.mapUpdateFunc.func)
    (hsg : UserFn f "singleton" [(smId, heapTyAt tvK tvT), (sxId, tvK)] singletonBodyE)
    (hpt : UserFn f "pointsTo" [(smId, heapTyAt tvK tvT), (sxId, tvK), (svId, cellTyAt tvK tvT)]
      pointsToBodyE)
    {m mo : Lambda.TyDenote f.model.tcInterp f.tyVarVal heapTy} {ia ib : Int}
    (hh : σ hId = some ⟨f.model.tcInterp, heapTy.substTyVars f.tyVarVal, m⟩)
    (ho : σ hOldId = some ⟨f.model.tcInterp, heapTy.substTyVars f.tyVarVal, mo⟩)
    (ha : σ aId = some (Lambda.SemValue.ofInt f.model.tcInterp ia))
    (hb : σ bId = some (Lambda.SemValue.ofInt f.model.tcInterp ib))
    (hab hab2 hr : Lambda.TyDenote f.model.tcInterp f.tyVarVal heapTy) (hne : ia ≠ ib)
    (hs₁ : splitI f mo hab hr (noneI f) = true) (hs₂ : splitI f m hab2 hr (noneI f) = true)
    (hna : selI f hab ia ≠ noneI f) (hnb : selI f hab ib ≠ noneI f)
    (hown : ∀ k, k ≠ ia → k ≠ ib → selI f hab k = noneI f)
    (hmoa : selI f mo ia ≠ noneI f) (hmob : selI f mo ib ≠ noneI f)
    (h2a : selI f hab2 ia = selI f mo ib) (h2b : selI f hab2 ib = selI f mo ia)
    (hown2 : ∀ k, k ≠ ia → k ≠ ib → selI f hab2 k = noneI f) :
    dval f σ swappedE (Lambda.LExpr.typeCheck_to_HasTypeA rfl) = true := by
  letI := f.model.allInhabited
  unfold dval at *
  have hfh := fvarVal_eq hh
  have hfo := fvarVal_eq ho
  have hfa : Lambda.ValStore.fvarVal (T := Core.CoreLParams) f.model.tcInterp σ aId
      (intMono.substTyVars f.tyVarVal) = ia := fvarVal_eq ha
  have hfb : Lambda.ValStore.fvarVal (T := Core.CoreLParams) f.model.tcInterp σ bId
      (intMono.substTyVars f.tyVarVal) = ib := fvarVal_eq hb
  obtain ⟨ma, mb, hsab, hma, hoa, hmb, hob⟩ := split_two hupd hsplit hne hown
  obtain ⟨ma2, mb2, hsab2, hma2, hoa2, hmb2, hob2⟩ := split_two hupd hsplit hne hown2
  refine Eq.mpr (Lambda.denote_true_iff_of_Denotes (by denotes)) ?_
  rw [Lambda.classical_decide_eq_true]
  -- The witness for the rest is `hr`; both sides are `Map.sepConj`.
  refine ⟨hr, Eq.mpr (Lambda.denote_true_iff_of_Denotes (by
    repeat (any_goals (first
      | exact Lambda.LExpr.typeCheck_to_HasTypeA rfl
      | apply denotes_and hops.and
      | apply Lambda.Denotes.abs_denote
      | denotes_step)))) ?_⟩
  refine Eq.mpr (Bool.and_eq_true _ _) ⟨?_, ?_⟩
  · refine (Core.mapSepConj_iff_split f.model hsep hops.and (intS f) (cellTy.substTyVars f.tyVarVal)
    _ _ _
      _).mpr ⟨hab, hr, by rw [hfo]; exact hs₁, ?_, ?_⟩
    · -- `hab` is `a ↦ _ ∗ b ↦ _`.
      refine Eq.mpr (Lambda.denote_true_iff_of_Denotes (by
        repeat (any_goals (first
          | exact Lambda.LExpr.typeCheck_to_HasTypeA rfl
          | apply Lambda.Denotes.abs_denote
          | denotes_step)))) ?_
      refine (Core.mapSepConj_iff_split f.model hsep hops.and (intS f) (cellTy.substTyVars
        f.tyVarVal) _ _ _
        _).mpr ⟨ma, mb, hsab, ?_, ?_⟩
      · refine Eq.mpr (Lambda.denote_true_iff_of_Denotes (by denotes)) ?_
        rw [hfa]
        exact (singleton_iff hops hsg ma ia).mpr ⟨hma ▸ hna, hoa⟩
      · refine Eq.mpr (Lambda.denote_true_iff_of_Denotes (by denotes)) ?_
        rw [hfb]
        exact (singleton_iff hops hsg mb ib).mpr ⟨hmb ▸ hnb, hob⟩
    · refine Eq.mpr (Lambda.denote_true_iff_of_Denotes (by denotes)) ?_
      exact @decide_eq_true _ (Classical.propDecidable _) rfl
  · refine (Core.mapSepConj_iff_split f.model hsep hops.and (intS f) (cellTy.substTyVars f.tyVarVal)
    _ _ _
      _).mpr ⟨hab2, hr, by rw [hfh]; exact hs₂, ?_, ?_⟩
    · -- `hab2` is `a ↦ old(h)[b] ∗ b ↦ old(h)[a]`.
      refine Eq.mpr (Lambda.denote_true_iff_of_Denotes (by
        repeat (any_goals (first
          | exact Lambda.LExpr.typeCheck_to_HasTypeA rfl
          | apply Lambda.Denotes.abs_denote
          | denotes_step)))) ?_
      refine (Core.mapSepConj_iff_split f.model hsep hops.and (intS f) (cellTy.substTyVars
        f.tyVarVal) _ _ _
        _).mpr ⟨ma2, mb2, hsab2, ?_, ?_⟩
      · refine Eq.mpr (Lambda.denote_true_iff_of_Denotes (by denotes)) ?_
        rw [hfa, hfo, hfb]
        exact (pointsTo_iff hops hpt ma2 ia _).mpr ⟨hmob, hma2.trans h2a, hoa2⟩
      · refine Eq.mpr (Lambda.denote_true_iff_of_Denotes (by denotes)) ?_
        rw [hfb, hfo, hfa]
        exact (pointsTo_iff hops hpt mb2 ib _).mpr ⟨hmoa, hmb2.trans h2b, hob2⟩
    · refine Eq.mpr (Lambda.denote_true_iff_of_Denotes (by denotes)) ?_
      exact @decide_eq_true _ (Classical.propDecidable _) rfl

/-- A cell of `Map.split` where the first part is allocated: the whole holds the first part's
    value, and the second part is unallocated. -/
private theorem mapSplitCell_of_left {α : Type} {x x₁ x₂ d : α}
    (h : Core.mapSplitCell x x₁ x₂ d = true) (h₁ : x₁ ≠ d) : x = x₁ ∧ x₂ = d := by
  rcases Core.mapSplitCell_eq_true.mp h with h | h
  · exact absurd h.1 h₁
  · exact ⟨h.2.2, h.2.1⟩

/-- A cell of `Map.split` where the first part is unallocated: the whole holds the second
    part's value. -/
private theorem mapSplitCell_of_left_unalloc {α : Type} {x x₁ x₂ d : α}
    (h : Core.mapSplitCell x x₁ x₂ d = true) (h₁ : x₁ = d) : x = x₂ := by
  rcases Core.mapSplitCell_eq_true.mp h with h | h
  · exact h.2
  · exact absurd h₁ h.1

/-- The map holding `m`'s cells at `ia` and `ib` and nothing else: the constant unallocated
    map with the two cells written. -/
private noncomputable abbrev twoOf (f : Core.Expression.Factory)
    (m : Lambda.TyDenote f.model.tcInterp f.tyVarVal heapTy) (ia ib : Int) :
    Lambda.TyDenote f.model.tcInterp f.tyVarVal heapTy :=
  Core.updateInterp f.model (intS f) (cellTy.substTyVars f.tyVarVal)
    (Core.updateInterp f.model (intS f) (cellTy.substTyVars f.tyVarVal)
      (Core.mapConstInterp f.model (intS f) (cellTy.substTyVars f.tyVarVal) (noneI f)) ia (selI f m
        ia))
    ib (selI f m ib)

/-- **Establishing `owns`.**  It denotes `true` at a store holding the heap `m` and the
    addresses `ia` and `ib`, which differ and which `m` allocates. -/
private theorem owns_of {f : Core.Expression.Factory} {σ : Core.CoreStore}
    (hops : BoolOps f) (hsep : f.factory["Map.sepConj"]? = some Core.mapSepConjFunc.func)
    (hsplit : f.factory["Map.split"]? = some Core.mapSplitFunc.func)
    (hupd : f.factory["update"]? = some Core.mapUpdateFunc.func)
    (hconst : f.factory["mapConst"]? = some Core.mapConstFunc.func)
    (hsg : UserFn f "singleton" [(smId, heapTyAt tvK tvT), (sxId, tvK)] singletonBodyE)
    {m : Lambda.TyDenote f.model.tcInterp f.tyVarVal heapTy} {ia ib : Int}
    (hh : σ hId = some ⟨f.model.tcInterp, heapTy.substTyVars f.tyVarVal, m⟩)
    (ha : σ aId = some (Lambda.SemValue.ofInt f.model.tcInterp ia))
    (hb : σ bId = some (Lambda.SemValue.ofInt f.model.tcInterp ib)) (hne : ia ≠ ib)
    (hna : selI f m ia ≠ noneI f) (hnb : selI f m ib ≠ noneI f) :
    dval f σ ownsE (Lambda.LExpr.typeCheck_to_HasTypeA rfl) = true := by
  letI := f.model.allInhabited
  unfold dval at *
  have hfh := fvarVal_eq hh
  have hfa : Lambda.ValStore.fvarVal (T := Core.CoreLParams) f.model.tcInterp σ aId
      (intMono.substTyVars f.tyVarVal) = ia := fvarVal_eq ha
  have hfb : Lambda.ValStore.fvarVal (T := Core.CoreLParams) f.model.tcInterp σ bId
      (intMono.substTyVars f.tyVarVal) = ib := fvarVal_eq hb
  -- The two cells, and the rest.
  let S := cellTy.substTyVars f.tyVarVal
  let hab := twoOf f m ia ib
  let m' : Int → Lambda.SortDenote f.model.tcInterp S := m
  let hr := Core.updateInterp f.model (intS f) S (Core.updateInterp f.model (intS f) S m' ia (noneI
    f)) ib (noneI f)
  have htwo : ∀ k, selI f hab k =
      if k = ib then selI f m ib else if k = ia then selI f m ia else noneI f := fun k => by
    show Core.selectInterp f.model (intS f) S (Core.updateInterp f.model (intS f) S
      (Core.updateInterp f.model (intS f) S (Core.mapConstInterp f.model (intS f) S (noneI f)) ia
        (selI f m ia))
      ib (selI f m ib)) k = _
    erw [sel_update_int hupd, sel_update_int hupd, Core.select_mapConst _ hconst]
  have hhr : ∀ k, selI f hr k =
      if k = ib then noneI f else if k = ia then noneI f else selI f m k := fun k => by
    show Core.selectInterp f.model (intS f) S (Core.updateInterp f.model (intS f) S
      (Core.updateInterp f.model (intS f) S m' ia (noneI f)) ib (noneI f)) k = _
    erw [sel_update_int hupd, sel_update_int hupd]
    rfl
  have habia : selI f hab ia = selI f m ia := by rw [htwo]; simp [hne]
  have habib : selI f hab ib = selI f m ib := by rw [htwo]; simp
  have habk : ∀ k, k ≠ ia → k ≠ ib → selI f hab k = noneI f := fun k hka hkb => by
    rw [htwo]; simp [hka, hkb]
  have hsplitm : splitI f m hab hr (noneI f) = true := by
    refine (Core.mapSplit_iff_cells f.model hsplit _ _ _ _ _ _).mpr fun (k : Int) => ?_
    change Core.mapSplitCell (selI f m k) (selI f hab k) (selI f hr k) (noneI f) = true
    rw [Core.mapSplitCell_eq_true]
    by_cases hka : k = ia
    · subst hka; exact .inr ⟨habia ▸ hna, by rw [hhr]; simp [hne], habia.symm⟩
    · by_cases hkb : k = ib
      · subst hkb; exact .inr ⟨habib ▸ hnb, by rw [hhr]; simp, habib.symm⟩
      · exact .inl ⟨habk k hka hkb, by rw [hhr]; simp [hka, hkb]⟩
  obtain ⟨ma, mb, hsab, hma, hoa, hmb, hob⟩ := split_two hupd hsplit hne habk
  refine Eq.mpr (Lambda.denote_true_iff_of_Denotes (by
    repeat (any_goals (first
      | exact Lambda.LExpr.typeCheck_to_HasTypeA rfl
      | apply Lambda.Denotes.abs_denote
      | denotes_step)))) ?_
  refine (Core.mapSepConj_iff_split f.model hsep hops.and (intS f) (cellTy.substTyVars f.tyVarVal) _
    _ _
    _).mpr ⟨hab, hr, by rw [hfh]; exact hsplitm, ?_, ?_⟩
  · refine Eq.mpr (Lambda.denote_true_iff_of_Denotes (by
      repeat (any_goals (first
        | exact Lambda.LExpr.typeCheck_to_HasTypeA rfl
        | apply Lambda.Denotes.abs_denote
        | denotes_step)))) ?_
    refine (Core.mapSepConj_iff_split f.model hsep hops.and (intS f) (cellTy.substTyVars f.tyVarVal)
      _ _ _
      _).mpr ⟨ma, mb, hsab, ?_, ?_⟩
    · refine Eq.mpr (Lambda.denote_true_iff_of_Denotes (by denotes)) ?_
      rw [hfa]
      exact (singleton_iff hops hsg ma ia).mpr ⟨hma ▸ habia ▸ hna, hoa⟩
    · refine Eq.mpr (Lambda.denote_true_iff_of_Denotes (by denotes)) ?_
      rw [hfb]
      exact (singleton_iff hops hsg mb ib).mpr ⟨hmb ▸ habib ▸ hnb, hob⟩
  · exact Eq.mpr (Lambda.denote_true_iff_of_Denotes (by denotes)) rfl

/-- **Reading `swapped`.**  Where `swapped` denotes `true` at a store holding the heap `m`, at
    `old h` the heap `mo`, and the addresses `ia` and `ib`, `m` holds at `ia` and `ib` the
    cells `mo` holds at the other address, and `mo`'s cells elsewhere. -/
private theorem of_swapped {f : Core.Expression.Factory} {σ : Core.CoreStore}
    (hops : BoolOps f) (hsep : f.factory["Map.sepConj"]? = some Core.mapSepConjFunc.func)
    (hsplit : f.factory["Map.split"]? = some Core.mapSplitFunc.func)
    (hsg : UserFn f "singleton" [(smId, heapTyAt tvK tvT), (sxId, tvK)] singletonBodyE)
    (hpt : UserFn f "pointsTo" [(smId, heapTyAt tvK tvT), (sxId, tvK), (svId, cellTyAt tvK tvT)]
      pointsToBodyE)
    {m mo : Lambda.TyDenote f.model.tcInterp f.tyVarVal heapTy} {ia ib : Int}
    (hh : σ hId = some ⟨f.model.tcInterp, heapTy.substTyVars f.tyVarVal, m⟩)
    (ho : σ hOldId = some ⟨f.model.tcInterp, heapTy.substTyVars f.tyVarVal, mo⟩)
    (ha : σ aId = some (Lambda.SemValue.ofInt f.model.tcInterp ia))
    (hb : σ bId = some (Lambda.SemValue.ofInt f.model.tcInterp ib))
    (hev : dval f σ swappedE (Lambda.LExpr.typeCheck_to_HasTypeA rfl) = true) :
    selI f m ia = selI f mo ib ∧ selI f m ib = selI f mo ia ∧
      ∀ k, k ≠ ia → k ≠ ib → selI f m k = selI f mo k := by
  letI := f.model.allInhabited
  unfold dval at *
  have hfh := fvarVal_eq hh
  have hfo := fvarVal_eq ho
  have hfa : Lambda.ValStore.fvarVal (T := Core.CoreLParams) f.model.tcInterp σ aId
      (intMono.substTyVars f.tyVarVal) = ia := fvarVal_eq ha
  have hfb : Lambda.ValStore.fvarVal (T := Core.CoreLParams) f.model.tcInterp σ bId
      (intMono.substTyVars f.tyVarVal) = ib := fvarVal_eq hb
  have h1 := Eq.mp (Lambda.denote_true_iff_of_Denotes (by denotes)) hev
  rw [Lambda.classical_decide_eq_true] at h1
  obtain ⟨hr, h2⟩ := h1
  have h3 := Eq.mp (Lambda.denote_true_iff_of_Denotes (by
    repeat (any_goals (first
      | exact Lambda.LExpr.typeCheck_to_HasTypeA rfl
      | apply denotes_and hops.and
      | apply Lambda.Denotes.abs_denote
      | denotes_step)))) h2
  obtain ⟨hA, hB⟩ := (Bool.and_eq_true _ _).mp h3
  -- The entry heap: `hab` allocates exactly the two addresses, and the rest is `hr`.
  obtain ⟨hab, hr₁, hs₁, hP1, hP2⟩ := (Core.mapSepConj_iff_split f.model hsep hops.and
    (intS f) (cellTy.substTyVars f.tyVarVal) _ _ _ _).mp hA
  have hr₁eq := Eq.mp (Lambda.denote_true_iff_of_Denotes (by denotes)) hP2
  rw [Lambda.classical_decide_eq_true] at hr₁eq
  subst hr₁eq
  have h4 := Eq.mp (Lambda.denote_true_iff_of_Denotes (by
    repeat (any_goals (first
      | exact Lambda.LExpr.typeCheck_to_HasTypeA rfl
      | apply Lambda.Denotes.abs_denote
      | denotes_step)))) hP1
  obtain ⟨ma, mb, hsab, h5, h6⟩ := (Core.mapSepConj_iff_split f.model hsep hops.and
    (intS f) (cellTy.substTyVars f.tyVarVal) _ _ _ _).mp h4
  have h7 := Eq.mp (Lambda.denote_true_iff_of_Denotes (by denotes)) h5
  have h8 := Eq.mp (Lambda.denote_true_iff_of_Denotes (by denotes)) h6
  rw [hfa] at h7
  rw [hfb] at h8
  obtain ⟨hna, hoa⟩ := (singleton_iff hops hsg ma ia).mp h7
  obtain ⟨hnb, hob⟩ := (singleton_iff hops hsg mb ib).mp h8
  obtain ⟨-, -, -, hown⟩ := two_of_split (mab := selI f hab) (ma := selI f ma) (mb := selI f mb)
    ((Core.mapSplit_iff_cells f.model hsplit _ _ _ _ _ _).mp hsab) hna hoa hnb hob
  rw [hfo] at hs₁
  have hc₁ := (Core.mapSplit_iff_cells f.model hsplit _ _ _ _ _ _).mp hs₁
  -- The final heap: `hab2` holds the swapped cells, and the rest is `hr`.
  obtain ⟨hab2, hr₂, hs₂, hQ1, hQ2⟩ := (Core.mapSepConj_iff_split f.model hsep hops.and
    (intS f) (cellTy.substTyVars f.tyVarVal) _ _ _ _).mp hB
  have hr₂eq := Eq.mp (Lambda.denote_true_iff_of_Denotes (by denotes)) hQ2
  rw [Lambda.classical_decide_eq_true] at hr₂eq
  subst hr₂eq
  have g4 := Eq.mp (Lambda.denote_true_iff_of_Denotes (by
    repeat (any_goals (first
      | exact Lambda.LExpr.typeCheck_to_HasTypeA rfl
      | apply Lambda.Denotes.abs_denote
      | denotes_step)))) hQ1
  obtain ⟨ma2, mb2, hsab2, g5, g6⟩ := (Core.mapSepConj_iff_split f.model hsep hops.and
    (intS f) (cellTy.substTyVars f.tyVarVal) _ _ _ _).mp g4
  have g7 := Eq.mp (Lambda.denote_true_iff_of_Denotes (by denotes)) g5
  have g8 := Eq.mp (Lambda.denote_true_iff_of_Denotes (by denotes)) g6
  rw [hfa, hfo, hfb] at g7
  rw [hfb, hfo, hfa] at g8
  obtain ⟨hwa, hma2, hoa2⟩ := (pointsTo_iff hops hpt ma2 ia _).mp g7
  obtain ⟨hwb, hmb2, hob2⟩ := (pointsTo_iff hops hpt mb2 ib _).mp g8
  have hc2 := (Core.mapSplit_iff_cells f.model hsplit _ _ _ _ _ _).mp hsab2
  rw [hfh] at hs₂
  have hc₂ := (Core.mapSplit_iff_cells f.model hsplit _ _ _ _ _ _).mp hs₂
  have hne : ia ≠ ib := fun heq => by
    subst heq
    have := (mapSplitCell_of_left (hc2 ia) fun h => hwa (hma2.symm.trans h)).2
    exact hwb (hmb2.symm.trans this)
  -- `hab2` holds at `ia` and `ib` what `ma2` and `mb2` hold there, and nothing elsewhere.
  have h2a : selI f hab2 ia = selI f mo ib :=
    ((mapSplitCell_of_left (hc2 ia) fun h => hwa (hma2.symm.trans h)).1).trans hma2
  have h2b : selI f hab2 ib = selI f mo ia :=
    (mapSplitCell_of_left_unalloc (hc2 ib) (hoa2 ib (Ne.symm hne))).trans hmb2
  refine ⟨?_, ?_, fun k hka hkb => ?_⟩
  · exact ((mapSplitCell_of_left (hc₂ ia) fun h => hwa (h2a.symm.trans h)).1).trans h2a
  · exact ((mapSplitCell_of_left (hc₂ ib) fun h => hwb (h2b.symm.trans h)).1).trans h2b
  · have h2k : selI f hab2 k = noneI f :=
      (mapSplitCell_of_left_unalloc (hc2 k) (hoa2 k hka)).trans (hob2 k hkb)
    exact (mapSplitCell_of_left_unalloc (hc₂ k) h2k).trans
      (mapSplitCell_of_left_unalloc (hc₁ k) (hown k hka hkb)).symm

/-- **Reading `ownsAtE x`.**  Where it denotes `true` at a store holding the heap `m` at `x` and
    the addresses `ia` and `ib`, the addresses differ and `m` allocates exactly them. -/
private theorem ownsFrag_of_denote {f : Core.Expression.Factory} {σ : Core.CoreStore}
    (hops : BoolOps f) (hsep : f.factory["Map.sepConj"]? = some Core.mapSepConjFunc.func)
    (hsplit : f.factory["Map.split"]? = some Core.mapSplitFunc.func)
    (hsg : UserFn f "singleton" [(smId, heapTyAt tvK tvT), (sxId, tvK)] singletonBodyE)
    {x : Core.Expression.Ident} {m : Lambda.TyDenote f.model.tcInterp f.tyVarVal heapTy}
    {ia ib : Int} (hh : σ x = some ⟨f.model.tcInterp, heapTy.substTyVars f.tyVarVal, m⟩)
    (ha : σ aId = some (Lambda.SemValue.ofInt f.model.tcInterp ia))
    (hb : σ bId = some (Lambda.SemValue.ofInt f.model.tcInterp ib))
    (hev : dval f σ (ownsAtE x) (Lambda.LExpr.typeCheck_to_HasTypeA rfl) = true) :
    ia ≠ ib ∧ selI f m ia ≠ noneI f ∧ selI f m ib ≠ noneI f ∧
      ∀ k, k ≠ ia → k ≠ ib → selI f m k = noneI f := by
  letI := f.model.allInhabited
  unfold dval at *
  have hfh := fvarVal_eq hh
  have hfa : Lambda.ValStore.fvarVal (T := Core.CoreLParams) f.model.tcInterp σ aId
      (intMono.substTyVars f.tyVarVal) = ia := fvarVal_eq ha
  have hfb : Lambda.ValStore.fvarVal (T := Core.CoreLParams) f.model.tcInterp σ bId
      (intMono.substTyVars f.tyVarVal) = ib := fvarVal_eq hb
  have h3 := Eq.mp (Lambda.denote_true_iff_of_Denotes (by
    repeat (any_goals (first
      | exact Lambda.LExpr.typeCheck_to_HasTypeA rfl
      | apply Lambda.Denotes.abs_denote
      | denotes_step)))) hev
  obtain ⟨ma, mb, hs₂, h4, h5⟩ := (Core.mapSepConj_iff_split f.model hsep hops.and
    (intS f) (cellTy.substTyVars f.tyVarVal) _ _ _ _).mp h3
  have h6 := Eq.mp (Lambda.denote_true_iff_of_Denotes (by denotes)) h4
  have h7 := Eq.mp (Lambda.denote_true_iff_of_Denotes (by denotes)) h5
  rw [hfa] at h6
  rw [hfb] at h7
  obtain ⟨hna, hoa⟩ := (singleton_iff hops hsg ma ia).mp h6
  obtain ⟨hnb, hob⟩ := (singleton_iff hops hsg mb ib).mp h7
  rw [hfh] at hs₂
  have hc := (Core.mapSplit_iff_cells f.model hsplit _ _ _ _ _ _).mp hs₂
  exact two_of_split (mab := selI f m) (ma := selI f ma) (mb := selI f mb) hc hna hoa hnb hob

/-- **Establishing `swappedFragE`.**  It denotes `true` at a store holding the heap `m` and, at
    `old h`, the heap `mo`, where `mo` allocates the addresses `ia` and `ib`, which differ, and
    `m` allocates exactly them, holding at each the cell `mo` holds at the other. -/
private theorem swappedFrag_of {f : Core.Expression.Factory} {σ : Core.CoreStore}
    (hops : BoolOps f) (hsep : f.factory["Map.sepConj"]? = some Core.mapSepConjFunc.func)
    (hsplit : f.factory["Map.split"]? = some Core.mapSplitFunc.func)
    (hupd : f.factory["update"]? = some Core.mapUpdateFunc.func)
    (hpt : UserFn f "pointsTo" [(smId, heapTyAt tvK tvT), (sxId, tvK), (svId, cellTyAt tvK tvT)]
      pointsToBodyE)
    {m mo : Lambda.TyDenote f.model.tcInterp f.tyVarVal heapTy} {ia ib : Int}
    (hh : σ hId = some ⟨f.model.tcInterp, heapTy.substTyVars f.tyVarVal, m⟩)
    (ho : σ hOldId = some ⟨f.model.tcInterp, heapTy.substTyVars f.tyVarVal, mo⟩)
    (ha : σ aId = some (Lambda.SemValue.ofInt f.model.tcInterp ia))
    (hb : σ bId = some (Lambda.SemValue.ofInt f.model.tcInterp ib)) (hne : ia ≠ ib)
    (hmoa : selI f mo ia ≠ noneI f) (hmob : selI f mo ib ≠ noneI f)
    (h2a : selI f m ia = selI f mo ib) (h2b : selI f m ib = selI f mo ia)
    (hown2 : ∀ k, k ≠ ia → k ≠ ib → selI f m k = noneI f) :
    dval f σ swappedFragE (Lambda.LExpr.typeCheck_to_HasTypeA rfl) = true := by
  letI := f.model.allInhabited
  unfold dval at *
  have hfh := fvarVal_eq hh
  have hfo := fvarVal_eq ho
  have hfa : Lambda.ValStore.fvarVal (T := Core.CoreLParams) f.model.tcInterp σ aId
      (intMono.substTyVars f.tyVarVal) = ia := fvarVal_eq ha
  have hfb : Lambda.ValStore.fvarVal (T := Core.CoreLParams) f.model.tcInterp σ bId
      (intMono.substTyVars f.tyVarVal) = ib := fvarVal_eq hb
  obtain ⟨ma, mb, hsab, hma, hoa, hmb, hob⟩ := split_two hupd hsplit hne hown2
  refine Eq.mpr (Lambda.denote_true_iff_of_Denotes (by
    repeat (any_goals (first
      | exact Lambda.LExpr.typeCheck_to_HasTypeA rfl
      | apply Lambda.Denotes.abs_denote
      | denotes_step)))) ?_
  refine (Core.mapSepConj_iff_split f.model hsep hops.and (intS f) (cellTy.substTyVars f.tyVarVal) _
    _ _
    _).mpr ⟨ma, mb, by rw [hfh]; exact hsab, ?_, ?_⟩
  · refine Eq.mpr (Lambda.denote_true_iff_of_Denotes (by denotes)) ?_
    rw [hfa, hfo, hfb]
    exact (pointsTo_iff hops hpt ma ia _).mpr ⟨hmob, hma.trans h2a, hoa⟩
  · refine Eq.mpr (Lambda.denote_true_iff_of_Denotes (by denotes)) ?_
    rw [hfb, hfo, hfa]
    exact (pointsTo_iff hops hpt mb ib _).mpr ⟨hmoa, hmb.trans h2b, hob⟩

/-- A store binding `x` to a value of the sort a ground type `τ` denotes annotates `x` with `τ`. -/
theorem ann_eq {f : Core.Expression.Factory} {σ : Core.CoreStore} {x : Core.Expression.Ident}
    {τ : Lambda.LMonoTy} (hτ : τ.IsGround)
    {w : Lambda.SortDenote f.model.tcInterp (τ.substTyVars f.tyVarVal)}
    (hx : σ x = some ⟨f.model.tcInterp, τ.substTyVars f.tyVarVal, w⟩) :
    Lambda.ValStore.ann (T := Core.CoreLParams) σ x = some τ := by
  show (σ x).map (·.sort.toMonoTy) = some τ
  rw [hx]
  show some (τ.substTyVars f.tyVarVal).toMonoTy = some τ
  rw [hτ.substTyVars_eq f.tyVarVal Lambda.refTyVarVal, hτ]

unseal Lambda.LExpr.freeVars in
/-- **Reading `owns` off its evaluation**: `owns_of_denote` for a store holding the heap and the
    addresses. -/
theorem owns_of_eval {f : Core.Expression.Factory} {σ : Core.CoreStore}
    (hops : BoolOps f) (hsep : f.factory["Map.sepConj"]? = some Core.mapSepConjFunc.func)
    (hsplit : f.factory["Map.split"]? = some Core.mapSplitFunc.func)
    (hsg : UserFn f "singleton" [(smId, heapTyAt tvK tvT), (sxId, tvK)] singletonBodyE)
    {m : Lambda.TyDenote f.model.tcInterp f.tyVarVal heapTy} {ia ib : Int}
    (hh : σ hId = some ⟨f.model.tcInterp, heapTy.substTyVars f.tyVarVal, m⟩)
    (ha : σ aId = some (Lambda.SemValue.ofInt f.model.tcInterp ia))
    (hb : σ bId = some (Lambda.SemValue.ofInt f.model.tcInterp ib))
    (hev : Core.Expression.eval f σ ownsE = some (HasBool.ttVal f)) :
    ia ≠ ib ∧ ∃ hab hr, splitI f m hab hr (noneI f) = true ∧ selI f hab ia ≠ noneI f ∧
      selI f hab ib ≠ noneI f ∧ ∀ k, k ≠ ia → k ≠ ib → selI f hab k = noneI f := by
  have hah := ann_eq (τ := heapTy) rfl hh
  have haa := ann_eq (τ := intMono) rfl ha
  have hab' := ann_eq (τ := intMono) rfl hb
  refine owns_of_denote hops hsep hsplit hsg hh ha hb ((eval_tt_iff ?_ ?_ _).mp hev)
  · refine Lambda.LExpr.annotateFvars_eq_self _ fun x ty hx => ?_
    rw [show ownsE.freeVars = [(hId, some heapTy), (aId, some intMono), (bId, some intMono)]
      from rfl] at hx
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx
    rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, rfl, hah⟩
    · exact ⟨_, rfl, haa⟩
    · exact ⟨_, rfl, hab'⟩
  · intro x hx
    rw [show Lambda.LExpr.LExpr.getVars ownsE = [hId, aId, bId] from by simp [Lambda.LExpr.boolConst, dataTy, cellTy, heapTy, noneE, mv, bv, sepConjE, lamE, trueE, singletonE, twoE, ownsE]] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨_, hh, rfl⟩
    · exact ⟨_, ha, rfl⟩
    · exact ⟨_, hb, rfl⟩

unseal Lambda.LExpr.freeVars in
/-- **Establishing `swapped` by evaluation**: `swapped_of` for a store holding the final heap,
    the entry heap at `old h`, and the addresses. -/
theorem eval_swapped {f : Core.Expression.Factory} {σ : Core.CoreStore}
    (hops : BoolOps f) (hsep : f.factory["Map.sepConj"]? = some Core.mapSepConjFunc.func)
    (hsplit : f.factory["Map.split"]? = some Core.mapSplitFunc.func)
    (hupd : f.factory["update"]? = some Core.mapUpdateFunc.func)
    (hsg : UserFn f "singleton" [(smId, heapTyAt tvK tvT), (sxId, tvK)] singletonBodyE)
    (hpt : UserFn f "pointsTo" [(smId, heapTyAt tvK tvT), (sxId, tvK), (svId, cellTyAt tvK tvT)]
      pointsToBodyE)
    {m mo : Lambda.TyDenote f.model.tcInterp f.tyVarVal heapTy} {ia ib : Int}
    (hh : σ hId = some ⟨f.model.tcInterp, heapTy.substTyVars f.tyVarVal, m⟩)
    (ho : σ hOldId = some ⟨f.model.tcInterp, heapTy.substTyVars f.tyVarVal, mo⟩)
    (ha : σ aId = some (Lambda.SemValue.ofInt f.model.tcInterp ia))
    (hb : σ bId = some (Lambda.SemValue.ofInt f.model.tcInterp ib))
    (hab hab2 hr : Lambda.TyDenote f.model.tcInterp f.tyVarVal heapTy) (hne : ia ≠ ib)
    (hs₁ : splitI f mo hab hr (noneI f) = true) (hs₂ : splitI f m hab2 hr (noneI f) = true)
    (hna : selI f hab ia ≠ noneI f) (hnb : selI f hab ib ≠ noneI f)
    (hown : ∀ k, k ≠ ia → k ≠ ib → selI f hab k = noneI f)
    (hmoa : selI f mo ia ≠ noneI f) (hmob : selI f mo ib ≠ noneI f)
    (h2a : selI f hab2 ia = selI f mo ib) (h2b : selI f hab2 ib = selI f mo ia)
    (hown2 : ∀ k, k ≠ ia → k ≠ ib → selI f hab2 k = noneI f) :
    Core.Expression.eval f σ swappedE = some (HasBool.ttVal f) := by
  have hah := ann_eq (τ := heapTy) rfl hh
  have hao := ann_eq (τ := heapTy) rfl ho
  have haa := ann_eq (τ := intMono) rfl ha
  have hab' := ann_eq (τ := intMono) rfl hb
  refine (eval_tt_iff ?_ ?_ _).mpr (swapped_of hops hsep hsplit hupd hsg hpt hh ho ha
    hb hab hab2 hr hne hs₁ hs₂ hna hnb hown hmoa hmob h2a h2b hown2)
  · refine Lambda.LExpr.annotateFvars_eq_self _ fun x ty hx => ?_
    rw [show swappedE.freeVars = [(hOldId, some heapTy), (aId, some intMono), (bId, some intMono),
      (hId, some heapTy), (aId, some intMono), (hOldId, some heapTy), (bId, some intMono),
      (bId, some intMono), (hOldId, some heapTy), (aId, some intMono)] from rfl] at hx
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx
    rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      first | exact ⟨_, rfl, hah⟩ | exact ⟨_, rfl, hao⟩ | exact ⟨_, rfl, haa⟩ |
        exact ⟨_, rfl, hab'⟩
  · intro x hx
    rw [show Lambda.LExpr.LExpr.getVars swappedE = [hOldId, aId, bId, hId, aId, hOldId, bId, bId,
      hOldId, aId] from by simp [dataTy, cellTy, heapTy, noneE, mv, bv, andE, selEAt, selE, sepConjE, lamE, exMap, pointsToE, singletonE, restE, twoE, swappedE]] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact ⟨_, hh, rfl⟩ | exact ⟨_, ho, rfl⟩ | exact ⟨_, ha, rfl⟩ |
        exact ⟨_, hb, rfl⟩

unseal Lambda.LExpr.freeVars in
/-- **Establishing `owns` by evaluation**: `owns_of` for a store holding the heap and the
    addresses. -/
theorem eval_owns {f : Core.Expression.Factory} {σ : Core.CoreStore}
    (hops : BoolOps f) (hsep : f.factory["Map.sepConj"]? = some Core.mapSepConjFunc.func)
    (hsplit : f.factory["Map.split"]? = some Core.mapSplitFunc.func)
    (hupd : f.factory["update"]? = some Core.mapUpdateFunc.func)
    (hconst : f.factory["mapConst"]? = some Core.mapConstFunc.func)
    (hsg : UserFn f "singleton" [(smId, heapTyAt tvK tvT), (sxId, tvK)] singletonBodyE)
    {m : Lambda.TyDenote f.model.tcInterp f.tyVarVal heapTy} {ia ib : Int}
    (hh : σ hId = some ⟨f.model.tcInterp, heapTy.substTyVars f.tyVarVal, m⟩)
    (ha : σ aId = some (Lambda.SemValue.ofInt f.model.tcInterp ia))
    (hb : σ bId = some (Lambda.SemValue.ofInt f.model.tcInterp ib)) (hne : ia ≠ ib)
    (hna : selI f m ia ≠ noneI f) (hnb : selI f m ib ≠ noneI f) :
    Core.Expression.eval f σ ownsE = some (HasBool.ttVal f) := by
  have hah := ann_eq (τ := heapTy) rfl hh
  have haa := ann_eq (τ := intMono) rfl ha
  have hab' := ann_eq (τ := intMono) rfl hb
  refine (eval_tt_iff ?_ ?_ _).mpr (owns_of hops hsep hsplit hupd hconst hsg hh ha hb hne hna hnb)
  · refine Lambda.LExpr.annotateFvars_eq_self _ fun x ty hx => ?_
    rw [show ownsE.freeVars = [(hId, some heapTy), (aId, some intMono), (bId, some intMono)]
      from rfl] at hx
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx
    rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, rfl, hah⟩
    · exact ⟨_, rfl, haa⟩
    · exact ⟨_, rfl, hab'⟩
  · intro x hx
    rw [show Lambda.LExpr.LExpr.getVars ownsE = [hId, aId, bId] from by simp [Lambda.LExpr.boolConst, dataTy, cellTy, heapTy, noneE, mv, bv, sepConjE, lamE, trueE, singletonE, twoE, ownsE]] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨_, hh, rfl⟩
    · exact ⟨_, ha, rfl⟩
    · exact ⟨_, hb, rfl⟩

unseal Lambda.LExpr.freeVars in
/-- **Reading `swapped` off its evaluation**: `of_swapped` for a store holding the final heap,
    the entry heap at `old h`, and the addresses. -/
theorem swapped_of_eval {f : Core.Expression.Factory} {σ : Core.CoreStore}
    (hops : BoolOps f) (hsep : f.factory["Map.sepConj"]? = some Core.mapSepConjFunc.func)
    (hsplit : f.factory["Map.split"]? = some Core.mapSplitFunc.func)
    (hsg : UserFn f "singleton" [(smId, heapTyAt tvK tvT), (sxId, tvK)] singletonBodyE)
    (hpt : UserFn f "pointsTo" [(smId, heapTyAt tvK tvT), (sxId, tvK), (svId, cellTyAt tvK tvT)]
      pointsToBodyE)
    {m mo : Lambda.TyDenote f.model.tcInterp f.tyVarVal heapTy} {ia ib : Int}
    (hh : σ hId = some ⟨f.model.tcInterp, heapTy.substTyVars f.tyVarVal, m⟩)
    (ho : σ hOldId = some ⟨f.model.tcInterp, heapTy.substTyVars f.tyVarVal, mo⟩)
    (ha : σ aId = some (Lambda.SemValue.ofInt f.model.tcInterp ia))
    (hb : σ bId = some (Lambda.SemValue.ofInt f.model.tcInterp ib))
    (hev : Core.Expression.eval f σ swappedE = some (HasBool.ttVal f)) :
    selI f m ia = selI f mo ib ∧ selI f m ib = selI f mo ia ∧
      ∀ k, k ≠ ia → k ≠ ib → selI f m k = selI f mo k := by
  have hah := ann_eq (τ := heapTy) rfl hh
  have hao := ann_eq (τ := heapTy) rfl ho
  have haa := ann_eq (τ := intMono) rfl ha
  have hab' := ann_eq (τ := intMono) rfl hb
  refine of_swapped hops hsep hsplit hsg hpt hh ho ha hb ((eval_tt_iff ?_ ?_ _).mp hev)
  · refine Lambda.LExpr.annotateFvars_eq_self _ fun x ty hx => ?_
    rw [show swappedE.freeVars = [(hOldId, some heapTy), (aId, some intMono), (bId, some intMono),
      (hId, some heapTy), (aId, some intMono), (hOldId, some heapTy), (bId, some intMono),
      (bId, some intMono), (hOldId, some heapTy), (aId, some intMono)] from rfl] at hx
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx
    rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      first | exact ⟨_, rfl, hah⟩ | exact ⟨_, rfl, hao⟩ | exact ⟨_, rfl, haa⟩ |
        exact ⟨_, rfl, hab'⟩
  · intro x hx
    rw [show Lambda.LExpr.LExpr.getVars swappedE = [hOldId, aId, bId, hId, aId, hOldId, bId, bId,
      hOldId, aId] from by simp [dataTy, cellTy, heapTy, noneE, mv, bv, andE, selEAt, selE, sepConjE, lamE, exMap, pointsToE, singletonE, restE, twoE, swappedE]] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact ⟨_, hh, rfl⟩ | exact ⟨_, ho, rfl⟩ | exact ⟨_, ha, rfl⟩ |
        exact ⟨_, hb, rfl⟩

unseal Lambda.LExpr.freeVars in
/-- **Reading `ownsAtE x` off its evaluation**: `ownsFrag_of_denote` for a store holding the
    heap at `x` and the addresses. -/
theorem ownsFrag_of_eval {f : Core.Expression.Factory} {σ : Core.CoreStore}
    (hops : BoolOps f) (hsep : f.factory["Map.sepConj"]? = some Core.mapSepConjFunc.func)
    (hsplit : f.factory["Map.split"]? = some Core.mapSplitFunc.func)
    (hsg : UserFn f "singleton" [(smId, heapTyAt tvK tvT), (sxId, tvK)] singletonBodyE)
    {x : Core.Expression.Ident} {m : Lambda.TyDenote f.model.tcInterp f.tyVarVal heapTy}
    {ia ib : Int} (hh : σ x = some ⟨f.model.tcInterp, heapTy.substTyVars f.tyVarVal, m⟩)
    (ha : σ aId = some (Lambda.SemValue.ofInt f.model.tcInterp ia))
    (hb : σ bId = some (Lambda.SemValue.ofInt f.model.tcInterp ib))
    (hev : Core.Expression.eval f σ (ownsAtE x) = some (HasBool.ttVal f)) :
    ia ≠ ib ∧ selI f m ia ≠ noneI f ∧ selI f m ib ≠ noneI f ∧
      ∀ k, k ≠ ia → k ≠ ib → selI f m k = noneI f := by
  have hah := ann_eq (τ := heapTy) rfl hh
  have haa := ann_eq (τ := intMono) rfl ha
  have hab' := ann_eq (τ := intMono) rfl hb
  refine ownsFrag_of_denote hops hsep hsplit hsg hh ha hb ((eval_tt_iff ?_ ?_ _).mp hev)
  · refine Lambda.LExpr.annotateFvars_eq_self _ fun y ty hy => ?_
    rw [show (ownsAtE x).freeVars = [(x, some heapTy), (aId, some intMono), (bId, some intMono)]
      from rfl] at hy
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hy
    rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, rfl, hah⟩
    · exact ⟨_, rfl, haa⟩
    · exact ⟨_, rfl, hab'⟩
  · intro y hy
    rw [show Lambda.LExpr.LExpr.getVars (ownsAtE x) = [x, aId, bId] from by simp [dataTy, cellTy, heapTy, noneE, mv, bv, sepConjE, lamE, singletonE, ownsAtE]] at hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl
    · exact ⟨_, hh, rfl⟩
    · exact ⟨_, ha, rfl⟩
    · exact ⟨_, hb, rfl⟩

unseal Lambda.LExpr.freeVars in
/-- **Establishing `swappedFragE` by evaluation**: `swappedFrag_of` for a store holding the
    final heap, the entry heap at `old h`, and the addresses. -/
theorem eval_swappedFrag {f : Core.Expression.Factory} {σ : Core.CoreStore}
    (hops : BoolOps f) (hsep : f.factory["Map.sepConj"]? = some Core.mapSepConjFunc.func)
    (hsplit : f.factory["Map.split"]? = some Core.mapSplitFunc.func)
    (hupd : f.factory["update"]? = some Core.mapUpdateFunc.func)
    (hpt : UserFn f "pointsTo" [(smId, heapTyAt tvK tvT), (sxId, tvK), (svId, cellTyAt tvK tvT)]
      pointsToBodyE)
    {m mo : Lambda.TyDenote f.model.tcInterp f.tyVarVal heapTy} {ia ib : Int}
    (hh : σ hId = some ⟨f.model.tcInterp, heapTy.substTyVars f.tyVarVal, m⟩)
    (ho : σ hOldId = some ⟨f.model.tcInterp, heapTy.substTyVars f.tyVarVal, mo⟩)
    (ha : σ aId = some (Lambda.SemValue.ofInt f.model.tcInterp ia))
    (hb : σ bId = some (Lambda.SemValue.ofInt f.model.tcInterp ib)) (hne : ia ≠ ib)
    (hmoa : selI f mo ia ≠ noneI f) (hmob : selI f mo ib ≠ noneI f)
    (h2a : selI f m ia = selI f mo ib) (h2b : selI f m ib = selI f mo ia)
    (hown2 : ∀ k, k ≠ ia → k ≠ ib → selI f m k = noneI f) :
    Core.Expression.eval f σ swappedFragE = some (HasBool.ttVal f) := by
  have hah := ann_eq (τ := heapTy) rfl hh
  have hao := ann_eq (τ := heapTy) rfl ho
  have haa := ann_eq (τ := intMono) rfl ha
  have hab' := ann_eq (τ := intMono) rfl hb
  refine (eval_tt_iff ?_ ?_ _).mpr (swappedFrag_of hops hsep hsplit hupd hpt hh ho ha hb hne
    hmoa hmob h2a h2b hown2)
  · refine Lambda.LExpr.annotateFvars_eq_self _ fun x ty hx => ?_
    rw [show swappedFragE.freeVars = [(hId, some heapTy), (aId, some intMono),
      (hOldId, some heapTy), (bId, some intMono), (bId, some intMono), (hOldId, some heapTy),
      (aId, some intMono)] from rfl] at hx
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx
    rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ <;>
      first | exact ⟨_, rfl, hah⟩ | exact ⟨_, rfl, hao⟩ | exact ⟨_, rfl, haa⟩ |
        exact ⟨_, rfl, hab'⟩
  · intro x hx
    rw [show Lambda.LExpr.LExpr.getVars swappedFragE = [hId, aId, hOldId, bId, bId, hOldId, aId]
      from by simp [dataTy, cellTy, heapTy, noneE, mv, bv, selEAt, selE, sepConjE, lamE, pointsToE, swappedFragE]] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact ⟨_, hh, rfl⟩ | exact ⟨_, ho, rfl⟩ | exact ⟨_, ha, rfl⟩ |
        exact ⟨_, hb, rfl⟩

/-! ## A caller's reading of `Swap`'s separation specification (`SeparationBubbleSort.lean`) -/

/-- **Splitting off two cells.**  A map allocating `ia` and `ib`, which differ, splits into a map
    allocating exactly them, holding there what it holds, and a rest. -/
theorem split_owned {f : Core.Expression.Factory}
    (hsplit : f.factory["Map.split"]? = some Core.mapSplitFunc.func)
    (hupd : f.factory["update"]? = some Core.mapUpdateFunc.func)
    (hconst : f.factory["mapConst"]? = some Core.mapConstFunc.func)
    {m : Lambda.TyDenote f.model.tcInterp f.tyVarVal heapTy} {ia ib : Int} (hne : ia ≠ ib)
    (hna : selI f m ia ≠ noneI f) (hnb : selI f m ib ≠ noneI f) :
    ∃ hab hr, splitI f m hab hr (noneI f) = true ∧ selI f hab ia = selI f m ia ∧
      selI f hab ib = selI f m ib ∧ ∀ k, k ≠ ia → k ≠ ib → selI f hab k = noneI f := by
  let S := cellTy.substTyVars f.tyVarVal
  let hab := twoOf f m ia ib
  let m' : Int → Lambda.SortDenote f.model.tcInterp S := m
  let hr := Core.updateInterp f.model (intS f) S (Core.updateInterp f.model (intS f) S m' ia (noneI
    f)) ib (noneI f)
  have htwo : ∀ k, selI f hab k =
      if k = ib then selI f m ib else if k = ia then selI f m ia else noneI f := fun k => by
    show Core.selectInterp f.model (intS f) S (Core.updateInterp f.model (intS f) S
      (Core.updateInterp f.model (intS f) S (Core.mapConstInterp f.model (intS f) S (noneI f)) ia
        (selI f m ia))
      ib (selI f m ib)) k = _
    erw [sel_update_int hupd, sel_update_int hupd, Core.select_mapConst _ hconst]
  have hhr : ∀ k, selI f hr k =
      if k = ib then noneI f else if k = ia then noneI f else selI f m k := fun k => by
    show Core.selectInterp f.model (intS f) S (Core.updateInterp f.model (intS f) S
      (Core.updateInterp f.model (intS f) S m' ia (noneI f)) ib (noneI f)) k = _
    erw [sel_update_int hupd, sel_update_int hupd]
    rfl
  have habia : selI f hab ia = selI f m ia := by rw [htwo]; simp [hne]
  have habib : selI f hab ib = selI f m ib := by rw [htwo]; simp
  have habk : ∀ k, k ≠ ia → k ≠ ib → selI f hab k = noneI f := fun k hka hkb => by
    rw [htwo]; simp [hka, hkb]
  refine ⟨hab, hr, (Core.mapSplit_iff_cells f.model hsplit _ _ _ _ _ _).mpr fun (k : Int) => ?_,
    habia,
    habib, habk⟩
  change Core.mapSplitCell (selI f m k) (selI f hab k) (selI f hr k) (noneI f) = true
  rw [Core.mapSplitCell_eq_true]
  by_cases hka : k = ia
  · subst hka; exact .inr ⟨habia ▸ hna, by rw [hhr]; simp [hne], habia.symm⟩
  · by_cases hkb : k = ib
    · subst hkb; exact .inr ⟨habib ▸ hnb, by rw [hhr]; simp, habib.symm⟩
    · exact .inl ⟨habk k hka hkb, by rw [hhr]; simp [hka, hkb]⟩

unseal Lambda.LExpr.freeVars in
/-- **Establishing `ownsAtE x` by evaluation**: where the heap at `x` allocates exactly the
    addresses `ia` and `ib`, which differ, the heap is a cell at each. -/
theorem eval_ownsAt {f : Core.Expression.Factory} {σ : Core.CoreStore}
    (hops : BoolOps f) (hsep : f.factory["Map.sepConj"]? = some Core.mapSepConjFunc.func)
    (hsplit : f.factory["Map.split"]? = some Core.mapSplitFunc.func)
    (hupd : f.factory["update"]? = some Core.mapUpdateFunc.func)
    (hsg : UserFn f "singleton" [(smId, heapTyAt tvK tvT), (sxId, tvK)] singletonBodyE)
    {x : Core.Expression.Ident} {m : Lambda.TyDenote f.model.tcInterp f.tyVarVal heapTy}
    {ia ib : Int} (hh : σ x = some ⟨f.model.tcInterp, heapTy.substTyVars f.tyVarVal, m⟩)
    (ha : σ aId = some (Lambda.SemValue.ofInt f.model.tcInterp ia))
    (hb : σ bId = some (Lambda.SemValue.ofInt f.model.tcInterp ib)) (hne : ia ≠ ib)
    (hna : selI f m ia ≠ noneI f) (hnb : selI f m ib ≠ noneI f)
    (hown : ∀ k, k ≠ ia → k ≠ ib → selI f m k = noneI f) :
    Core.Expression.eval f σ (ownsAtE x) = some (HasBool.ttVal f) := by
  have hah := ann_eq (τ := heapTy) rfl hh
  have haa := ann_eq (τ := intMono) rfl ha
  have hab' := ann_eq (τ := intMono) rfl hb
  refine (eval_tt_iff ?_ ?_ (Lambda.LExpr.typeCheck_to_HasTypeA rfl)).mpr ?_
  · refine Lambda.LExpr.annotateFvars_eq_self _ fun y ty hy => ?_
    rw [show (ownsAtE x).freeVars = [(x, some heapTy), (aId, some intMono), (bId, some intMono)]
      from rfl] at hy
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hy
    rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, rfl, hah⟩
    · exact ⟨_, rfl, haa⟩
    · exact ⟨_, rfl, hab'⟩
  · intro y hy
    rw [show Lambda.LExpr.LExpr.getVars (ownsAtE x) = [x, aId, bId] from by simp [dataTy, cellTy, heapTy, noneE, mv, bv, sepConjE, lamE, singletonE, ownsAtE]] at hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl
    · exact ⟨_, hh, rfl⟩
    · exact ⟨_, ha, rfl⟩
    · exact ⟨_, hb, rfl⟩
  letI := f.model.allInhabited
  unfold dval
  have hfh := fvarVal_eq hh
  have hfa : Lambda.ValStore.fvarVal (T := Core.CoreLParams) f.model.tcInterp σ aId
      (intMono.substTyVars f.tyVarVal) = ia := fvarVal_eq ha
  have hfb : Lambda.ValStore.fvarVal (T := Core.CoreLParams) f.model.tcInterp σ bId
      (intMono.substTyVars f.tyVarVal) = ib := fvarVal_eq hb
  obtain ⟨ma, mb, hsab, hma, hoa, hmb, hob⟩ := split_two hupd hsplit hne hown
  refine Eq.mpr (Lambda.denote_true_iff_of_Denotes (by
    repeat (any_goals (first
      | exact Lambda.LExpr.typeCheck_to_HasTypeA rfl
      | apply Lambda.Denotes.abs_denote
      | denotes_step)))) ?_
  refine (Core.mapSepConj_iff_split f.model hsep hops.and (intS f) (cellTy.substTyVars f.tyVarVal) _
    _ _
    _).mpr ⟨ma, mb, by rw [hfh]; exact hsab, ?_, ?_⟩
  · refine Eq.mpr (Lambda.denote_true_iff_of_Denotes (by denotes)) ?_
    rw [hfa]
    exact (singleton_iff hops hsg ma ia).mpr ⟨hma ▸ hna, hoa⟩
  · refine Eq.mpr (Lambda.denote_true_iff_of_Denotes (by denotes)) ?_
    rw [hfb]
    exact (singleton_iff hops hsg mb ib).mpr ⟨hmb ▸ hnb, hob⟩

unseal Lambda.LExpr.freeVars in
/-- **Reading `swappedFragE`.**  Where it evaluates to `true` at a store holding the heap `m`,
    at `old h` the heap `mo`, and the addresses `ia` and `ib`, `m` allocates exactly the two
    addresses, holding at each the cell `mo` holds at the other. -/
theorem swappedFrag_of_eval {f : Core.Expression.Factory} {σ : Core.CoreStore}
    (hops : BoolOps f) (hsep : f.factory["Map.sepConj"]? = some Core.mapSepConjFunc.func)
    (hsplit : f.factory["Map.split"]? = some Core.mapSplitFunc.func)
    (hpt : UserFn f "pointsTo" [(smId, heapTyAt tvK tvT), (sxId, tvK), (svId, cellTyAt tvK tvT)]
      pointsToBodyE)
    {m mo : Lambda.TyDenote f.model.tcInterp f.tyVarVal heapTy} {ia ib : Int}
    (hh : σ hId = some ⟨f.model.tcInterp, heapTy.substTyVars f.tyVarVal, m⟩)
    (ho : σ hOldId = some ⟨f.model.tcInterp, heapTy.substTyVars f.tyVarVal, mo⟩)
    (ha : σ aId = some (Lambda.SemValue.ofInt f.model.tcInterp ia))
    (hb : σ bId = some (Lambda.SemValue.ofInt f.model.tcInterp ib))
    (hev : Core.Expression.eval f σ swappedFragE = some (HasBool.ttVal f)) :
    selI f m ia = selI f mo ib ∧ selI f m ib = selI f mo ia ∧
      ∀ k, k ≠ ia → k ≠ ib → selI f m k = noneI f := by
  have hah := ann_eq (τ := heapTy) rfl hh
  have hao := ann_eq (τ := heapTy) rfl ho
  have haa := ann_eq (τ := intMono) rfl ha
  have hab' := ann_eq (τ := intMono) rfl hb
  have hd := (eval_tt_iff ?_ ?_ (Lambda.LExpr.typeCheck_to_HasTypeA rfl)).mp hev
  · letI := f.model.allInhabited
    unfold dval at hd
    have hfh := fvarVal_eq hh
    have hfo := fvarVal_eq ho
    have hfa : Lambda.ValStore.fvarVal (T := Core.CoreLParams) f.model.tcInterp σ aId
        (intMono.substTyVars f.tyVarVal) = ia := fvarVal_eq ha
    have hfb : Lambda.ValStore.fvarVal (T := Core.CoreLParams) f.model.tcInterp σ bId
        (intMono.substTyVars f.tyVarVal) = ib := fvarVal_eq hb
    have h3 := Eq.mp (Lambda.denote_true_iff_of_Denotes (by
      repeat (any_goals (first
        | exact Lambda.LExpr.typeCheck_to_HasTypeA rfl
        | apply Lambda.Denotes.abs_denote
        | denotes_step)))) hd
    obtain ⟨ma, mb, hs₂, h4, h5⟩ := (Core.mapSepConj_iff_split f.model hsep hops.and
      (intS f) (cellTy.substTyVars f.tyVarVal) _ _ _ _).mp h3
    have h6 := Eq.mp (Lambda.denote_true_iff_of_Denotes (by denotes)) h4
    have h7 := Eq.mp (Lambda.denote_true_iff_of_Denotes (by denotes)) h5
    rw [hfa, hfo, hfb] at h6
    rw [hfb, hfo, hfa] at h7
    obtain ⟨hwa, hma, hoa⟩ := (pointsTo_iff hops hpt ma ia _).mp h6
    obtain ⟨hwb, hmb, hob⟩ := (pointsTo_iff hops hpt mb ib _).mp h7
    rw [hfh] at hs₂
    have hc : ∀ k, Core.mapSplitCell (selI f m k) (selI f ma k) (selI f mb k) (noneI f) = true :=
      (Core.mapSplit_iff_cells f.model hsplit _ _ _ _ _ _).mp hs₂
    obtain ⟨hne, -, -, hown⟩ := two_of_split (mab := selI f m) (ma := selI f ma)
      (mb := selI f mb) hc (hma ▸ hwa) hoa (hmb ▸ hwb) hob
    refine ⟨(mapSplitCell_of_left (hc ia) (hma ▸ hwa)).1.trans hma,
      (mapSplitCell_of_left_unalloc (hc ib) (hoa ib (Ne.symm hne))).trans hmb, hown⟩
  · refine Lambda.LExpr.annotateFvars_eq_self _ fun x ty hx => ?_
    rw [show swappedFragE.freeVars = [(hId, some heapTy), (aId, some intMono),
      (hOldId, some heapTy), (bId, some intMono), (bId, some intMono), (hOldId, some heapTy),
      (aId, some intMono)] from rfl] at hx
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx
    rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ <;>
      first | exact ⟨_, rfl, hah⟩ | exact ⟨_, rfl, hao⟩ | exact ⟨_, rfl, haa⟩ |
        exact ⟨_, rfl, hab'⟩
  · intro x hx
    rw [show Lambda.LExpr.LExpr.getVars swappedFragE = [hId, aId, hOldId, bId, bId, hOldId, aId]
      from by simp [dataTy, cellTy, heapTy, noneE, mv, bv, selEAt, selE, sepConjE, lamE, pointsToE, swappedFragE]] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact ⟨_, hh, rfl⟩ | exact ⟨_, ho, rfl⟩ | exact ⟨_, ha, rfl⟩ |
        exact ⟨_, hb, rfl⟩

/-- **Establishing a conjunction by evaluation**: `x && y` evaluates to `true` where both do. -/
theorem eval_and {f : Core.Expression.Factory} {σ : Core.CoreStore} (hops : BoolOps f)
    {e₁ e₂ : Core.Expression.Expr} (h₁ : Core.Expression.eval f σ e₁ = some (HasBool.ttVal f))
    (h₂ : Core.Expression.eval f σ e₂ = some (HasBool.ttVal f)) :
    Core.Expression.eval f σ (andE e₁ e₂) = some (HasBool.ttVal f) :=
  Core.eval_app2_op "Bool.And" (a := .bool) (b := .bool) (c := .bool) rfl rfl rfl h₁ h₂
    (hops.and true true)

/-- **Reading a conjunction off its evaluation**: where `x && y` evaluates to `true`, both do. -/
theorem and_of_eval {f : Core.Expression.Factory} {σ : Core.CoreStore} (hops : BoolOps f)
    {e₁ e₂ : Core.Expression.Expr}
    (h : Core.Expression.eval f σ (andE e₁ e₂) = some (HasBool.ttVal f)) :
    Core.Expression.eval f σ e₁ = some (HasBool.ttVal f) ∧
      Core.Expression.eval f σ e₂ = some (HasBool.ttVal f) := by
  letI := f.model.allInhabited
  obtain ⟨hD, hT, hden⟩ := (Lambda.LExpr.denoteEval_eq_ofBool_iff (T := Core.CoreLParams)).mp h
  have hE : (andE e₁ e₂).annotateFvars (Lambda.ValStore.ann (T := Core.CoreLParams) σ) =
      (.app Core.valueLoc (.app Core.valueLoc
      (.op Core.valueLoc ⟨"Bool.And", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
      (e₁.annotateFvars (Lambda.ValStore.ann (T := Core.CoreLParams) σ)))
      (e₂.annotateFvars (Lambda.ValStore.ann (T := Core.CoreLParams) σ)) : Core.Expression.Expr) := by
    simp [andE]
  have key : ∀ {tc : Lambda.TyConstrInterp} {op : Lambda.OpInterp tc}
      {fv : Lambda.FreeVarVal Core.CoreLParams tc} {vt : Lambda.TyVarVal}
      {A B : Core.Expression.Expr} (he : A = B)
      (h₁ : Lambda.LExpr.HasTypeA [] A .bool) (h₂ : Lambda.LExpr.HasTypeA [] B .bool),
      Lambda.LExpr.denote tc op fv vt .nil A .bool h₁ =
        Lambda.LExpr.denote tc op fv vt .nil B .bool h₂ := by
    intro tc op fv vt A B he h₁ h₂
    subst he
    rfl
  have hT2 : Lambda.LExpr.HasTypeA [] (.app Core.valueLoc (.app Core.valueLoc
      (.op Core.valueLoc ⟨"Bool.And", ()⟩ (some (.arrow .bool (.arrow .bool .bool))))
      (e₁.annotateFvars (Lambda.ValStore.ann (T := Core.CoreLParams) σ)))
      (e₂.annotateFvars (Lambda.ValStore.ann (T := Core.CoreLParams) σ)) : Core.Expression.Expr) .bool := hE ▸ hT
  obtain ⟨h₁, h₂⟩ : Nonempty ((e₁.annotateFvars
      (Lambda.ValStore.ann (T := Core.CoreLParams) σ)).HasTypeA [] .bool) ∧
      Nonempty ((e₂.annotateFvars
        (Lambda.ValStore.ann (T := Core.CoreLParams) σ)).HasTypeA [] .bool) := by
    have hT' := hT2
    cases hT' with
    | app hf ha => cases hf with
      | app hop hb =>
        cases hop
        exact ⟨⟨hb⟩, ⟨ha⟩⟩
  obtain ⟨h₁⟩ := h₁
  obtain ⟨h₂⟩ := h₂
  have hop : Lambda.LExpr.HasTypeA [] (.op Core.valueLoc ⟨"Bool.And", ()⟩
      (some (.arrow .bool (.arrow .bool .bool))) : Core.Expression.Expr)
      (.arrow .bool (.arrow .bool .bool)) := .op
  have hden' := (key hE hT hT2).symm.trans hden
  rw [Lambda.denote_app .nil (.app hop h₁) h₂ hT2, Lambda.denote_app .nil hop h₁ _,
    Lambda.denote_op] at hden'
  have hand := Bool.and_eq_true_iff.mp ((hops.and _ _).symm.trans hden')
  refine ⟨?_, ?_⟩
  · show Lambda.LExpr.denoteEval f σ e₁ = _
    exact (Lambda.LExpr.denoteEval_eq_ofBool_iff (T := Core.CoreLParams)).mpr
      ⟨hD.mono fun x ty hx => ⟨ty, by simp [ hx]⟩, h₁, hand.1⟩
  · show Lambda.LExpr.denoteEval f σ e₂ = _
    exact (Lambda.LExpr.denoteEval_eq_ofBool_iff (T := Core.CoreLParams)).mpr
      ⟨hD.mono fun x ty hx => ⟨ty, by simp [ hx]⟩, h₂, hand.2⟩

/-- **Swapping two cells through a frame.**  Where the final heap `m` splits into `mF` and a rest
    `r`, and the entry heap `mo` into `f0` and the same `r`, `f0` allocating exactly `ia` and
    `ib`, which differ, and `mF` exactly the same addresses, holding at each the cell `f0` holds
    at the other, `m` holds at `ia` and `ib` the cells `mo` holds at the other address, and
    `mo`'s cells elsewhere. -/
theorem swap_cells_of_splits {f : Core.Expression.Factory}
    (hsplit : f.factory["Map.split"]? = some Core.mapSplitFunc.func)
    {m mo mF f0 r : Lambda.TyDenote f.model.tcInterp f.tyVarVal heapTy} {ia ib : Int}
    (hs : splitI f m mF r (noneI f) = true) (hs₀ : splitI f mo f0 r (noneI f) = true)
    (h0a : selI f f0 ia ≠ noneI f) (h0b : selI f f0 ib ≠ noneI f)
    (h0o : ∀ k, k ≠ ia → k ≠ ib → selI f f0 k = noneI f)
    (hFa : selI f mF ia = selI f f0 ib) (hFb : selI f mF ib = selI f f0 ia)
    (hFo : ∀ k, k ≠ ia → k ≠ ib → selI f mF k = noneI f) :
    selI f m ia = selI f mo ib ∧ selI f m ib = selI f mo ia ∧
      ∀ k, k ≠ ia → k ≠ ib → selI f m k = selI f mo k := by
  have hc : ∀ k, Core.mapSplitCell (selI f m k) (selI f mF k) (selI f r k) (noneI f) = true :=
    (Core.mapSplit_iff_cells f.model hsplit _ _ _ _ _ _).mp hs
  have hc₀ : ∀ k, Core.mapSplitCell (selI f mo k) (selI f f0 k) (selI f r k) (noneI f) = true :=
    (Core.mapSplit_iff_cells f.model hsplit _ _ _ _ _ _).mp hs₀
  refine ⟨?_, ?_, fun k hka hkb => ?_⟩
  · rw [(mapSplitCell_of_left (hc ia) (hFa ▸ h0b)).1, hFa,
      (mapSplitCell_of_left (hc₀ ib) h0b).1]
  · rw [(mapSplitCell_of_left (hc ib) (hFb ▸ h0a)).1, hFb,
      (mapSplitCell_of_left (hc₀ ia) h0a).1]
  · rw [mapSplitCell_of_left_unalloc (hc k) (hFo k hka hkb),
      mapSplitCell_of_left_unalloc (hc₀ k) (h0o k hka hkb)]

/-- An integer variable that evaluation of a formula reads holds an integer of the runtime
    factory, when the procedure types it so. -/
theorem int_of_eval {f : Core.Expression.Factory} {σ : Core.CoreStore}
    {e : Core.Expression.Expr} {w : Core.Expression.Val} {x : Core.Expression.Ident}
    (hev : Core.Expression.eval f σ e = some w) (hx : x ∈ Lambda.LExpr.LExpr.getVars e)
    {u : Core.Expression.Val} (hu : σ x = some u)
    (hty : Core.Logic.Hoare.Procedure.valueHasType .int u) :
    ∃ i, σ x = some (Lambda.SemValue.ofInt f.model.tcInterp i) := by
  obtain ⟨u', hu', htc⟩ := Lambda.LExpr.denoteEval_defines hev x hx
  cases hu.symm.trans hu'
  obtain ⟨i, hi⟩ := Lambda.SemValue.exists_ofInt hty
  exact ⟨i, by rw [hu, hi, htc]⟩

/-! ## `Sort`'s segment (`SeparationBubbleSort.lean`) -/

/-- `Sort`'s first address `lo`. -/
@[expose] def loId : Core.Expression.Ident := ⟨"lo", ()⟩
/-- `Sort`'s number of cells `n`. -/
@[expose] def nId : Core.Expression.Ident := ⟨"n", ()⟩

/-- `x + y`. -/
abbrev addE (x y : Core.Expression.Expr) : Core.Expression.Expr :=
  .app Core.valueLoc (.app Core.valueLoc
    (.op Core.valueLoc ⟨"Int.Add", ()⟩ (some (.arrow .int (.arrow .int .int)))) x) y

/-- The comparison `name(x, y)` of two integers. -/
abbrev cmpIntE (name : String) (x y : Core.Expression.Expr) : Core.Expression.Expr :=
  .app Core.valueLoc (.app Core.valueLoc
    (.op Core.valueLoc ⟨name, ()⟩ (some (.arrow .int (.arrow .int .bool)))) x) y

/-! ## `cellLt` (`SeparationBubbleSort.lean`) -/

/-- The second formal of `cellLt`. -/
@[expose] def cyId : Core.Expression.Ident := ⟨"y", ()⟩

/-- `Cell..data(Option..val(e))`, the data of the cell `e`. -/
abbrev dataE (e : Core.Expression.Expr) : Core.Expression.Expr :=
  .app Core.valueLoc
    (.op Core.valueLoc ⟨"Cell..data", ()⟩ (some (.arrow (.tcons "Cell" [.int, dataTy]) dataTy)))
    (.app Core.valueLoc
      (.op Core.valueLoc ⟨"Option..val", ()⟩ (some (.arrow cellTy (.tcons "Cell" [.int, dataTy]))))
        e)

/-- The body of `cellLt(x, y)`, `str.lt(Cell..data(Option..val(x)), Cell..data(Option..val(y)))`,
    every metadata replaced by `valueLoc`. -/
abbrev cellLtBodyE : Core.Expression.Expr :=
  .app Core.valueLoc (.app Core.valueLoc
    (.op Core.valueLoc ⟨"Str.Lt", ()⟩ (some (.arrow dataTy (.arrow dataTy .bool))))
      (dataE (.read Core.valueLoc sxId (some cellTy))))
    (dataE (.read Core.valueLoc cyId (some cellTy)))

/-- The model's `cellLt`. -/
noncomputable abbrev cellLtI (f : Core.Expression.Factory) :
    Lambda.TyDenote f.model.tcInterp f.tyVarVal cellTy →
      Lambda.TyDenote f.model.tcInterp f.tyVarVal cellTy → Bool :=
  f.model.opInterp "cellLt"
    ((Lambda.LMonoTy.arrow cellTy (.arrow cellTy .bool)).substTyVars f.tyVarVal)

/-- The data of a cell, read with the model's `Option..val` and `Cell..data`. -/
noncomputable abbrev dataI (f : Core.Expression.Factory)
    (y : Lambda.TyDenote f.model.tcInterp f.tyVarVal cellTy) : Strata.SmtStr :=
  f.model.opInterp "Cell..data"
    ((Lambda.LMonoTy.arrow (.tcons "Cell" [.int, dataTy]) dataTy).substTyVars f.tyVarVal)
    (f.model.opInterp "Option..val"
      ((Lambda.LMonoTy.arrow cellTy (.tcons "Cell" [.int, dataTy])).substTyVars f.tyVarVal) y)

/-- **Reading `cellLt`.**  In every model of a factory resolving `cellLt` to the function with
    the formals `x` and `y` and, up to metadata, the body `cellLtBodyE`, and `Str.Lt` to Core's
    function, `cellLt(x, y)` holds exactly when the data of `x` comes before that of `y`. -/
theorem cellLt_iff {f : Core.Expression.Factory}
    (hu : UserFn f "cellLt" [(sxId, cellTy), (cyId, cellTy)] cellLtBodyE)
    (hlt : f.factory["Str.Lt"]? = some Core.strLtFunc.func)
    (x y : Lambda.TyDenote f.model.tcInterp f.tyVarVal cellTy) :
    cellLtI f x y = decide (dataI f x < dataI f y) := by
  letI := f.model.allInhabited
  have heq := userFn_interp f.tyVarVal hu (Lambda.LExpr.typeCheck_to_HasTypeA rfl)
    (.cons x (.cons y .nil))
  change cellLtI f x y = _ at heq
  have hfx := withArgs_fst (f := f) (vt := f.tyVarVal) (x₀ := sxId) (τ₀ := cellTy)
    (rest := [(cyId, cellTy)]) (v₀ := x) (vs := .cons y .nil)
  have hfy : Lambda.IdentInterp.withArgs (someFv f)
      ([(sxId, cellTy), (cyId, cellTy)].map
      fun (p : Core.Expression.Ident × Lambda.LMonoTy) =>
        (p.fst, Lambda.LMonoTy.substTyVars f.tyVarVal p.snd)) (.cons x (.cons y .nil)) cyId
      (cellTy.substTyVars f.tyVarVal) = y :=
    (withArgs_rest (by simp [cyId, sxId])).trans withArgs_fst
  rw [heq]
  refine Lambda.denote_eq_of_Denotes (by denotes) ?_
  rw [hfx, hfy]
  exact Core.strLt_opInterp_of_lookup f.model hlt _ _

/-- `int.le(lo, e) && int.lt(e', int.add(lo, n))`. -/
abbrev inRangeE (e e' : Core.Expression.Expr) : Core.Expression.Expr :=
  andE (cmpIntE "Int.Le" (v loId) e) (cmpIntE "Int.Lt" e' (addE (v loId) (v nId)))

/-- `forall k : int :: int.le(lo, k) && int.lt(k, int.add(lo, n)) ==> h[k] != None()`: `h`
    allocates the `n` cells from `lo`, `Sort`'s precondition and first postcondition. -/
abbrev cellsE : Core.Expression.Expr :=
  .quant Core.valueLoc .all "k" (some .int) (bv 0)
    (impE (inRangeE (bv 0) (bv 0)) (notE (.eq Core.valueLoc (selE (mv hId) (bv 0)) noneE)))

/-- `forall k : int :: int.le(lo, k) && int.lt(int.add(k, 1), int.add(lo, n)) ==>
    !cellLt(h[int.add(k, 1)], h[k])`: the `n` cells from `lo` are sorted, `Sort`'s second
    postcondition. -/
abbrev sortedE : Core.Expression.Expr :=
  .quant Core.valueLoc .all "k" (some .int) (bv 0)
    (impE (inRangeE (bv 0) (addE (bv 0) (.intConst Core.valueLoc 1)))
      (notE (.app Core.valueLoc (.app Core.valueLoc
        (.op Core.valueLoc ⟨"cellLt", ()⟩ (some (.arrow cellTy (.arrow cellTy .bool))))
          (selE (mv hId) (addE (bv 0) (.intConst Core.valueLoc 1)))) (selE (mv hId) (bv 0)))))

/-- `cellsE` is a formula. -/
theorem cellsE_typed : cellsE.HasTypeA [] .bool := Lambda.LExpr.typeCheck_to_HasTypeA rfl

/-- `sortedE` is a formula. -/
theorem sortedE_typed : sortedE.HasTypeA [] .bool := Lambda.LExpr.typeCheck_to_HasTypeA rfl

/-- A Boolean implication `!(decide P) || !decide R` says that `P` implies `¬R`. -/
private theorem imp_not_decide {P R : Prop} [Decidable P] :
    ((!decide P || !(@decide R (Classical.propDecidable R))) = true) ↔ (P → ¬R) := by
  by_cases hP : P <;> by_cases hR : R <;> simp [hP, hR]

/-- The operators of the integers, as the denotation of a formula reads them. -/
private structure IntOps (f : Core.Expression.Factory) : Prop where
  le : ∀ a b : Int, (f.model.opInterp "Int.Le"
    ((Lambda.LMonoTy.int.arrow (Lambda.LMonoTy.int.arrow Lambda.LMonoTy.bool)).substTyVars
      f.tyVarVal) a b : Bool) = decide (a ≤ b)
  lt : ∀ a b : Int, (f.model.opInterp "Int.Lt"
    ((Lambda.LMonoTy.int.arrow (Lambda.LMonoTy.int.arrow Lambda.LMonoTy.bool)).substTyVars
      f.tyVarVal) a b : Bool) = decide (a < b)
  add : ∀ a b : Int, (f.model.opInterp "Int.Add"
    ((Lambda.LMonoTy.int.arrow (Lambda.LMonoTy.int.arrow Lambda.LMonoTy.int)).substTyVars
      f.tyVarVal) a b : Int) = a + b

/-- The integer operators of a model of a factory resolving them to Core's functions. -/
private theorem intOps_of {f : Core.Expression.Factory}
    (hle : f.factory["Int.Le"]? = some (Lambda.intLeFunc (T := Core.CoreLParams)).func)
    (hlt : f.factory["Int.Lt"]? = some (Lambda.intLtFunc (T := Core.CoreLParams)).func)
    (hadd : f.factory["Int.Add"]? = some (Lambda.intAddFunc (T := Core.CoreLParams)).func) :
    IntOps f :=
  ⟨Core.intLe_opInterp_of_lookup f.model hle, Core.intLt_opInterp_of_lookup f.model hlt,
    Core.intAdd_opInterp_of_lookup f.model hadd⟩

/-- **Reading `cellsE`.**  At a store holding the heap `m` and the integers `lo` and `n`,
    `cellsE` denotes `true` exactly when `m` allocates the cells `lo` to `lo + n - 1`. -/
private theorem cells_denote_iff {f : Core.Expression.Factory} {σ : Core.CoreStore}
    (hops : BoolOps f) (hint : IntOps f)
    {m : Lambda.TyDenote f.model.tcInterp f.tyVarVal heapTy} {lo n : Int}
    (hh : σ hId = some ⟨f.model.tcInterp, heapTy.substTyVars f.tyVarVal, m⟩)
    (hl : σ loId = some (Lambda.SemValue.ofInt f.model.tcInterp lo))
    (hn : σ nId = some (Lambda.SemValue.ofInt f.model.tcInterp n)) :
    dval f σ cellsE cellsE_typed = true ↔
      ∀ k, lo ≤ k ∧ k < lo + n → selI f m k ≠ noneI f := by
  letI := f.model.allInhabited
  unfold dval
  have hfh := fvarVal_eq hh
  have hfl : Lambda.ValStore.fvarVal (T := Core.CoreLParams) f.model.tcInterp σ loId
      (intMono.substTyVars f.tyVarVal) = lo := fvarVal_eq hl
  have hfn : Lambda.ValStore.fvarVal (T := Core.CoreLParams) f.model.tcInterp σ nId
      (intMono.substTyVars f.tyVarVal) = n := fvarVal_eq hn
  constructor
  · intro h k
    have h1 := Eq.mp (Lambda.denote_true_iff_of_Denotes (by denotes)) h
    rw [Lambda.classical_decide_eq_true] at h1
    have h2 := Eq.mp (Lambda.denote_true_iff_of_Denotes (by
      repeat (any_goals (first
        | exact Lambda.LExpr.typeCheck_to_HasTypeA rfl
        | apply denotes_imp hops.imp
        | apply denotes_and hops.and
        | apply denotes_not hops.not
        | denotes_step)))) (h1 k)
    dsimp only at h2
    rw [hfl, hfn, hfh, hint.le, hint.add, hint.lt, ← Bool.decide_and] at h2
    exact imp_not_decide.mp h2
  · intro hall
    refine Eq.mpr (Lambda.denote_true_iff_of_Denotes (by denotes)) ?_
    refine @decide_eq_true _ (Classical.propDecidable _) fun (k : Int) => ?_
    refine Eq.mpr (Lambda.denote_true_iff_of_Denotes (by
      repeat (any_goals (first
        | exact Lambda.LExpr.typeCheck_to_HasTypeA rfl
        | apply denotes_imp hops.imp
        | apply denotes_and hops.and
        | apply denotes_not hops.not
        | denotes_step)))) ?_
    dsimp only
    rw [hfl, hfn, hfh, hint.le, hint.add, hint.lt, ← Bool.decide_and]
    exact imp_not_decide.mpr (hall k)

/-- **Establishing `sortedE`.**  At a store holding the heap `m` and the integers `lo` and `n`,
    `sortedE` denotes `true` when no cell of the segment holds data after that of the next
    cell. -/
private theorem sorted_of {f : Core.Expression.Factory} {σ : Core.CoreStore}
    (hops : BoolOps f) (hint : IntOps f)
    (hu : UserFn f "cellLt" [(sxId, cellTy), (cyId, cellTy)] cellLtBodyE)
    (hslt : f.factory["Str.Lt"]? = some Core.strLtFunc.func)
    {m : Lambda.TyDenote f.model.tcInterp f.tyVarVal heapTy} {lo n : Int}
    (hh : σ hId = some ⟨f.model.tcInterp, heapTy.substTyVars f.tyVarVal, m⟩)
    (hl : σ loId = some (Lambda.SemValue.ofInt f.model.tcInterp lo))
    (hn : σ nId = some (Lambda.SemValue.ofInt f.model.tcInterp n))
    (hsorted : ∀ k, lo ≤ k ∧ k + 1 < lo + n →
      ¬ dataI f (selI f m (k + 1)) < dataI f (selI f m k)) :
    dval f σ sortedE sortedE_typed = true := by
  letI := f.model.allInhabited
  unfold dval
  have hfh := fvarVal_eq hh
  have hfl : Lambda.ValStore.fvarVal (T := Core.CoreLParams) f.model.tcInterp σ loId
      (intMono.substTyVars f.tyVarVal) = lo := fvarVal_eq hl
  have hfn : Lambda.ValStore.fvarVal (T := Core.CoreLParams) f.model.tcInterp σ nId
      (intMono.substTyVars f.tyVarVal) = n := fvarVal_eq hn
  refine Eq.mpr (Lambda.denote_true_iff_of_Denotes (by denotes)) ?_
  refine @decide_eq_true _ (Classical.propDecidable _) fun (k : Int) => ?_
  refine Eq.mpr (Lambda.denote_true_iff_of_Denotes (by
    repeat (any_goals (first
      | exact Lambda.LExpr.typeCheck_to_HasTypeA rfl
      | apply denotes_imp hops.imp
      | apply denotes_and hops.and
      | apply denotes_not hops.not
      | denotes_step)))) ?_
  dsimp only
  have h1 : Lambda.denoteConst f.model.tcInterp f.model.opInterp f.tyVarVal
      (Lambda.LConst.intConst 1) = (1 : Int) :=
    rfl
  rw [hfl, hfn, hfh, h1, hint.le, hint.add, hint.add, hint.lt, ← Bool.decide_and]
  show (!decide (lo ≤ k ∧ k + 1 < lo + n) || !cellLtI f (selI f m (k + 1)) (selI f m k)) = true
  rw [cellLt_iff hu hslt]
  by_cases hr : lo ≤ k ∧ k + 1 < lo + n
  · simp [hr, hsorted k hr]
  · simp [hr]

unseal Lambda.LExpr.freeVars in
/-- **Reading `cellsE` off its evaluation**: `cells_denote_iff` for a store holding the heap
    and the two integers, in a model of a factory resolving the integer operators to Core's. -/
theorem cells_iff_eval {f : Core.Expression.Factory} {σ : Core.CoreStore}
    (hops : BoolOps f)
    (hle : f.factory["Int.Le"]? = some (Lambda.intLeFunc (T := Core.CoreLParams)).func)
    (hlt : f.factory["Int.Lt"]? = some (Lambda.intLtFunc (T := Core.CoreLParams)).func)
    (hadd : f.factory["Int.Add"]? = some (Lambda.intAddFunc (T := Core.CoreLParams)).func)
    {m : Lambda.TyDenote f.model.tcInterp f.tyVarVal heapTy} {lo n : Int}
    (hh : σ hId = some ⟨f.model.tcInterp, heapTy.substTyVars f.tyVarVal, m⟩)
    (hl : σ loId = some (Lambda.SemValue.ofInt f.model.tcInterp lo))
    (hn : σ nId = some (Lambda.SemValue.ofInt f.model.tcInterp n)) :
    Core.Expression.eval f σ cellsE = some (HasBool.ttVal f) ↔
      ∀ k, lo ≤ k ∧ k < lo + n → selI f m k ≠ noneI f := by
  have hah := ann_eq (τ := heapTy) rfl hh
  have hal := ann_eq (τ := intMono) rfl hl
  have han := ann_eq (τ := intMono) rfl hn
  refine (eval_tt_iff ?_ ?_ cellsE_typed).trans
    (cells_denote_iff hops (intOps_of hle hlt hadd) hh hl hn)
  · refine Lambda.LExpr.annotateFvars_eq_self _ fun x ty hx => ?_
    rw [show cellsE.freeVars = [(loId, some intMono), (loId, some intMono), (nId, some intMono),
      (hId, some heapTy)] from rfl] at hx
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx
    rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      first | exact ⟨_, rfl, hah⟩ | exact ⟨_, rfl, hal⟩ | exact ⟨_, rfl, han⟩
  · intro x hx
    rw [show Lambda.LExpr.LExpr.getVars cellsE = [loId, loId, nId, hId] from by simp [dataTy, noneE, mv, bv, andE, impE, notE, selEAt, selE, addE, cmpIntE, inRangeE, cellsE]] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;>
      first | exact ⟨_, hh, rfl⟩ | exact ⟨_, hl, rfl⟩ | exact ⟨_, hn, rfl⟩

unseal Lambda.LExpr.freeVars in
/-- **Establishing `sortedE` by evaluation**: `sorted_of` for a store holding the heap and the
    two integers. -/
theorem eval_sorted {f : Core.Expression.Factory} {σ : Core.CoreStore}
    (hops : BoolOps f)
    (hle : f.factory["Int.Le"]? = some (Lambda.intLeFunc (T := Core.CoreLParams)).func)
    (hlt : f.factory["Int.Lt"]? = some (Lambda.intLtFunc (T := Core.CoreLParams)).func)
    (hadd : f.factory["Int.Add"]? = some (Lambda.intAddFunc (T := Core.CoreLParams)).func)
    (hu : UserFn f "cellLt" [(sxId, cellTy), (cyId, cellTy)] cellLtBodyE)
    (hslt : f.factory["Str.Lt"]? = some Core.strLtFunc.func)
    {m : Lambda.TyDenote f.model.tcInterp f.tyVarVal heapTy} {lo n : Int}
    (hh : σ hId = some ⟨f.model.tcInterp, heapTy.substTyVars f.tyVarVal, m⟩)
    (hl : σ loId = some (Lambda.SemValue.ofInt f.model.tcInterp lo))
    (hn : σ nId = some (Lambda.SemValue.ofInt f.model.tcInterp n))
    (hsorted : ∀ k, lo ≤ k ∧ k + 1 < lo + n →
      ¬ dataI f (selI f m (k + 1)) < dataI f (selI f m k)) :
    Core.Expression.eval f σ sortedE = some (HasBool.ttVal f) := by
  have hah := ann_eq (τ := heapTy) rfl hh
  have hal := ann_eq (τ := intMono) rfl hl
  have han := ann_eq (τ := intMono) rfl hn
  refine (eval_tt_iff ?_ ?_ sortedE_typed).mpr
    (sorted_of hops (intOps_of hle hlt hadd) hu hslt hh hl hn hsorted)
  · refine Lambda.LExpr.annotateFvars_eq_self _ fun x ty hx => ?_
    rw [show sortedE.freeVars = [(loId, some intMono), (loId, some intMono), (nId, some intMono),
      (hId, some heapTy), (hId, some heapTy)] from rfl] at hx
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx
    rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      first | exact ⟨_, rfl, hah⟩ | exact ⟨_, rfl, hal⟩ | exact ⟨_, rfl, han⟩
  · intro x hx
    rw [show Lambda.LExpr.LExpr.getVars sortedE = [loId, loId, nId, hId, hId] from by simp [Lambda.LExpr.intConst, dataTy, cellTy, mv, bv, andE, impE, notE, selEAt, selE, addE, cmpIntE, inRangeE, sortedE]] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;>
      first | exact ⟨_, hh, rfl⟩ | exact ⟨_, hl, rfl⟩ | exact ⟨_, hn, rfl⟩

/-! ## The formulas of the list reversal in `SeparationListReverse.lean`

The heap is the prelude's `Map int (Option (Cell int Node))`, a cell holding `None()` being
unallocated, and a cell `Some(Data(MkNode(d, y)))` holds a node with the data `d` and the
address `y` of the next node, `0` being null.
`lseg(h, x, xs, n)` says that `h` is exactly a list of `n` nodes from `x` to null holding the
data `xs`, and `revOnto(xs, acc, rs, n)` that `rs` is the `n` data of `xs`, reversed, followed
by `acc`. Both are recursive functions with a body.

In every model of a factory with these bodies (`UserFn`), read with `userFn_interp`:

- `lseg_cases` unfolds `lseg` one node, and `lseg_nil` and `lseg_cons` fold it back;
- `revOnto_nil` and `revOnto_cons` establish `revOnto`;
- `lseg_of_eval` reads `Reverse`'s precondition off its evaluation, and `eval_reversed`
  establishes its postcondition.

The destructors at a constructor (`val_some`, `data_mkNode`, `next_mkNode`) follow from their
concrete evaluators (`Core.opInterp_of_concreteEval_subst`), and `someL_ne_none` from the
disjointness of constructors every model has.
-/

/-! ### Types and expressions -/

/-- The type of a node, `Node`. -/
abbrev nodeTy : Lambda.LMonoTy := .tcons "Node" []
/-- The prelude's cell holding a node, `Cell Node`. -/
abbrev cellNTy : Lambda.LMonoTy := .tcons "Cell" [.int, nodeTy]
/-- The type of a heap cell, `Option (Cell int Node)`. -/
abbrev ocTy : Lambda.LMonoTy := cellTyAt .int nodeTy
/-- The type of the heap, `Map int (Option (Cell int Node))`. -/
abbrev lheapTy : Lambda.LMonoTy := heapTyAt .int nodeTy
/-- The type of the ghost lists of data, `SList`. -/
abbrev slTy : Lambda.LMonoTy := .tcons "SList" []

/-- The formal `xs`. -/
@[expose] def xsId : Core.Expression.Ident := ⟨"xs", ()⟩
/-- The formal `acc`. -/
@[expose] def accId : Core.Expression.Ident := ⟨"acc", ()⟩
/-- The formal `rs`. -/
@[expose] def rsId : Core.Expression.Ident := ⟨"rs", ()⟩
/-- `Reverse`'s output `r`. -/
@[expose] def rId : Core.Expression.Ident := ⟨"r", ()⟩

/-- A heap-annotated variable. -/
abbrev lmv (x : Core.Expression.Ident) : Core.Expression.Expr :=
  .read Core.valueLoc x (some lheapTy)
/-- A list-annotated variable. -/
abbrev slv (x : Core.Expression.Ident) : Core.Expression.Expr := .read Core.valueLoc x (some slTy)
/-- The integer `k`. -/
abbrev ic (k : Int) : Core.Expression.Expr := .intConst Core.valueLoc k
/-- `int.sub(x, y)`. -/
abbrev subE (x y : Core.Expression.Expr) : Core.Expression.Expr :=
  .app Core.valueLoc (.app Core.valueLoc
    (.op Core.valueLoc ⟨"Int.Sub", ()⟩ (some (.arrow .int (.arrow .int .int)))) x) y
/-- `m[k]`. -/
abbrev lselE (m k : Core.Expression.Expr) : Core.Expression.Expr :=
  .app Core.valueLoc (.app Core.valueLoc
    (.op Core.valueLoc ⟨"select", ()⟩ (some (.arrow lheapTy (.arrow .int ocTy)))) m) k
/-- `None()`. -/
abbrev lnoneE : Core.Expression.Expr := noneEAt .int nodeTy
/-- `Some(e)`. -/
abbrev someE (e : Core.Expression.Expr) : Core.Expression.Expr :=
  .app Core.valueLoc (.op Core.valueLoc ⟨"Some", ()⟩ (some (.arrow cellNTy ocTy))) e
/-- `Data(e)`. -/
abbrev dataCE (e : Core.Expression.Expr) : Core.Expression.Expr :=
  .app Core.valueLoc (.op Core.valueLoc ⟨"Data", ()⟩ (some (.arrow nodeTy cellNTy))) e
/-- `pointsTo(m, x, w)`, at `T = Node`. -/
abbrev lptE (m x w : Core.Expression.Expr) : Core.Expression.Expr :=
  .app Core.valueLoc (.app Core.valueLoc (.app Core.valueLoc (.op Core.valueLoc ⟨"pointsTo", ()⟩
    (some (.arrow lheapTy (.arrow .int (.arrow ocTy .bool))))) m) x) w
/-- `MkNode(d, y)`. -/
abbrev mkNodeE (d y : Core.Expression.Expr) : Core.Expression.Expr :=
  .app Core.valueLoc (.app Core.valueLoc
    (.op Core.valueLoc ⟨"MkNode", ()⟩ (some (.arrow dataTy (.arrow .int nodeTy)))) d) y
/-- `SNil()`. -/
abbrev snilE : Core.Expression.Expr := .op Core.valueLoc ⟨"SNil", ()⟩ (some slTy)
/-- `SCons(d, ys)`. -/
abbrev sconsE (d ys : Core.Expression.Expr) : Core.Expression.Expr :=
  .app Core.valueLoc (.app Core.valueLoc
    (.op Core.valueLoc ⟨"SCons", ()⟩ (some (.arrow dataTy (.arrow slTy slTy)))) d) ys
/-- `fun n : Map int (Option (Cell int Node)) => body`. -/
abbrev llamE (n : String) (body : Core.Expression.Expr) : Core.Expression.Expr :=
  .abs Core.valueLoc n (some lheapTy) body
/-- `Map.sepConj(h, P1, P2, None())`. -/
abbrev lsepConjE (h P1 P2 : Core.Expression.Expr) : Core.Expression.Expr :=
  .app Core.valueLoc (.app Core.valueLoc (.app Core.valueLoc (.app Core.valueLoc
    (.op Core.valueLoc ⟨"Map.sepConj", ()⟩ (some (Core.mapSepConjTy .int ocTy))) h) P1) P2)
    lnoneE
/-- `lseg(h, x, xs, n)`. -/
abbrev lsegE (h x xs n : Core.Expression.Expr) : Core.Expression.Expr :=
  .app Core.valueLoc (.app Core.valueLoc (.app Core.valueLoc (.app Core.valueLoc
    (.op Core.valueLoc ⟨"lseg", ()⟩
      (some (.arrow lheapTy (.arrow .int (.arrow slTy (.arrow .int .bool)))))) h) x) xs) n
/-- `revOnto(xs, acc, rs, n)`. -/
abbrev revOntoE (xs acc rs n : Core.Expression.Expr) : Core.Expression.Expr :=
  .app Core.valueLoc (.app Core.valueLoc (.app Core.valueLoc (.app Core.valueLoc
    (.op Core.valueLoc ⟨"revOnto", ()⟩
      (some (.arrow slTy (.arrow slTy (.arrow slTy (.arrow .int .bool)))))) xs) acc) rs) n
/-- `exists n : τ :: body`. -/
abbrev exE (n : String) (τ : Lambda.LMonoTy) (body : Core.Expression.Expr) :
    Core.Expression.Expr :=
  .quant Core.valueLoc .exist n (some τ) (bv 0) body
/-- `forall k : int :: body`. -/
abbrev allIntE (body : Core.Expression.Expr) : Core.Expression.Expr :=
  .quant Core.valueLoc .all "k" (some .int) (bv 0) body

/-- The body of `lseg(h, x, xs, n)`, every metadata replaced by `valueLoc`:
    `if int.le(n, 0) then x == 0 && xs == SNil() && (forall k :: h[k] == None()) else
    x != 0 && exists d, ys, y :: xs == SCons(d, ys) && Map.sepConj(h,
    fun hx => pointsTo(hx, x, Some(Data(MkNode(d, y)))), fun hr => lseg(hr, y, ys, n - 1),
    None())`. -/
abbrev lsegBodyE : Core.Expression.Expr :=
  .ite Core.valueLoc (cmpIntE "Int.Le" (v nId) (ic 0))
    (andE (andE (.eq Core.valueLoc (v sxId) (ic 0)) (.eq Core.valueLoc (slv xsId) snilE))
      (allIntE (.eq Core.valueLoc (lselE (lmv hId) (bv 0)) lnoneE)))
    (andE (notE (.eq Core.valueLoc (v sxId) (ic 0)))
      (exE "d" dataTy (exE "ys" slTy (exE "y" .int
        (andE (.eq Core.valueLoc (slv xsId) (sconsE (bv 2) (bv 1)))
          (lsepConjE (lmv hId)
            (llamE "hx" (lptE (bv 0) (v sxId) (someE (dataCE (mkNodeE (bv 3) (bv 1))))))
            (llamE "hr" (lsegE (bv 0) (bv 1) (bv 2) (subE (v nId) (ic 1))))))))))

/-- The body of `revOnto(xs, acc, rs, n)`, every metadata replaced by `valueLoc`:
    `if int.le(n, 0) then xs == SNil() && rs == acc else exists d, ys :: xs == SCons(d, ys) &&
    revOnto(ys, SCons(d, acc), rs, n - 1)`. -/
abbrev revOntoBodyE : Core.Expression.Expr :=
  .ite Core.valueLoc (cmpIntE "Int.Le" (v nId) (ic 0))
    (andE (.eq Core.valueLoc (slv xsId) snilE) (.eq Core.valueLoc (slv rsId) (slv accId)))
    (exE "d" dataTy (exE "ys" slTy
      (andE (.eq Core.valueLoc (slv xsId) (sconsE (bv 1) (bv 0)))
        (revOntoE (bv 0) (sconsE (bv 1) (slv accId)) (slv rsId) (subE (v nId) (ic 1))))))

/-- `Reverse`'s precondition `list`, `exists xs :: lseg(h, x, xs, n)`. -/
abbrev listE : Core.Expression.Expr := exE "xs" slTy (lsegE (lmv hId) (v sxId) (bv 0) (v nId))

/-- `Reverse`'s postcondition `reversed`, `exists xs, rs :: lseg(old(h), x, xs, n) &&
    (revOnto(xs, SNil(), rs, n) && lseg(h, r, rs, n))`. -/
abbrev reversedE : Core.Expression.Expr :=
  exE "xs" slTy (exE "rs" slTy (andE (lsegE (lmv hOldId) (v sxId) (bv 1) (v nId))
    (andE (revOntoE (bv 1) snilE (bv 0) (v nId)) (lsegE (lmv hId) (v rId) (bv 0) (v nId)))))

/-! ### The model's functions -/

/-- The sort of a cell under the runtime factory `f`. -/
abbrev ocS (f : Core.Expression.Factory) : Lambda.LSort := ocTy.substTyVars f.tyVarVal
/-- The sort of the ghost lists under the runtime factory `f`. -/
abbrev slS (f : Core.Expression.Factory) : Lambda.LSort := slTy.substTyVars f.tyVarVal
/-- The sort of a node under the runtime factory `f`. -/
abbrev nodeS (f : Core.Expression.Factory) : Lambda.LSort := nodeTy.substTyVars f.tyVarVal
/-- The model's heaps: maps from addresses to cells. -/
abbrev LMap (f : Core.Expression.Factory) : Type :=
  Int → Lambda.SortDenote f.model.tcInterp (ocS f)
/-- The model's ghost lists. -/
abbrev SL (f : Core.Expression.Factory) : Type := Lambda.SortDenote f.model.tcInterp (slS f)
/-- The model's nodes. -/
abbrev ND (f : Core.Expression.Factory) : Type := Lambda.SortDenote f.model.tcInterp (nodeS f)
/-- The model's cells holding a node. -/
abbrev CN (f : Core.Expression.Factory) : Type :=
  Lambda.SortDenote f.model.tcInterp (cellNTy.substTyVars f.tyVarVal)

/-- The model's `select` on heaps. -/
noncomputable abbrev lsel (f : Core.Expression.Factory) (m : LMap f) (k : Int) :
    Lambda.SortDenote f.model.tcInterp (ocS f) := Core.selectInterp f.model (intS f) (ocS f) m k
/-- The model's `None()`, an unallocated cell. -/
noncomputable abbrev lnone (f : Core.Expression.Factory) :
    Lambda.SortDenote f.model.tcInterp (ocS f) := f.model.opInterp "None" (ocS f)
/-- The model's `Some`. -/
noncomputable abbrev someL (f : Core.Expression.Factory) :
    CN f → Lambda.SortDenote f.model.tcInterp (ocS f) :=
  f.model.opInterp "Some" ((Lambda.LMonoTy.arrow cellNTy ocTy).substTyVars f.tyVarVal)
/-- The model's `Data`. -/
noncomputable abbrev dataCL (f : Core.Expression.Factory) : ND f → CN f :=
  f.model.opInterp "Data" ((Lambda.LMonoTy.arrow nodeTy cellNTy).substTyVars f.tyVarVal)
/-- The model's `MkNode`. -/
noncomputable abbrev mkNodeL (f : Core.Expression.Factory) : Strata.SmtStr → Int → ND f :=
  f.model.opInterp "MkNode" ((Lambda.LMonoTy.arrow dataTy (.arrow .int nodeTy)).substTyVars
    f.tyVarVal)
/-- The cell `Some(Data(MkNode(d, y)))` holding a node. -/
noncomputable abbrev nodeCell (f : Core.Expression.Factory) (d : Strata.SmtStr) (y : Int) :
    Lambda.SortDenote f.model.tcInterp (ocS f) :=
  someL f (dataCL f (mkNodeL f d y))
/-- The model's `SNil()`. -/
noncomputable abbrev snilL (f : Core.Expression.Factory) : SL f :=
  f.model.opInterp "SNil" (slS f)
/-- The model's `SCons`. -/
noncomputable abbrev sconsL (f : Core.Expression.Factory) : Strata.SmtStr → SL f → SL f :=
  f.model.opInterp "SCons" ((Lambda.LMonoTy.arrow dataTy (.arrow slTy slTy)).substTyVars
    f.tyVarVal)
/-- The model's `lseg`. -/
noncomputable abbrev lsegL (f : Core.Expression.Factory) : LMap f → Int → SL f → Int → Bool :=
  f.model.opInterp "lseg"
    ((Lambda.LMonoTy.arrow lheapTy (.arrow .int (.arrow slTy (.arrow .int .bool)))).substTyVars
      f.tyVarVal)
/-- The model's `Map.split` on heaps, `None()` meaning unallocated. -/
noncomputable abbrev lsplit (f : Core.Expression.Factory) (m m₁ m₂ : LMap f) : Bool :=
  Core.mapSplitInterp f.model (intS f) (ocS f) m m₁ m₂ (lnone f)

/-- Build a denotation derivation with Core's connectives and `fun` terms. -/
local macro "dn " hops:term : tactic => `(tactic| repeat (any_goals (first
  | exact Lambda.LExpr.typeCheck_to_HasTypeA rfl
  | apply denotes_and ($hops).and
  | apply denotes_imp ($hops).imp
  | apply denotes_not ($hops).not
  | apply Lambda.Denotes.abs_denote
  | denotes_step)))

/-- The formals of `lseg`, with the sorts of their values. -/
private abbrev lsegFormals (vt : Lambda.TyVarVal) : List (Core.Expression.Ident × Lambda.LSort) :=
  [(hId, lheapTy), (sxId, Lambda.LMonoTy.int), (xsId, slTy), (nId, Lambda.LMonoTy.int)].map
    fun (x : Core.Expression.Ident × Lambda.LMonoTy) => (x.fst, x.snd.substTyVars vt)

/-- `withArgs` at the formals of `lseg` reads its four arguments. -/
private theorem lsegArgs {f : Core.Expression.Factory} {vt : Lambda.TyVarVal}
    {va : Lambda.SortDenote f.model.tcInterp (lheapTy.substTyVars vt)} {vb : Int}
    {vc : Lambda.SortDenote f.model.tcInterp (slTy.substTyVars vt)} {vd : Int} :
    Lambda.IdentInterp.withArgs (someFv f) (lsegFormals vt)
      (.cons va (.cons vb (.cons vc (.cons vd .nil)))) hId (lheapTy.substTyVars vt) = va ∧
    Lambda.IdentInterp.withArgs (someFv f) (lsegFormals vt)
      (.cons va (.cons vb (.cons vc (.cons vd .nil)))) sxId (intMono.substTyVars vt) = vb ∧
    Lambda.IdentInterp.withArgs (someFv f) (lsegFormals vt)
      (.cons va (.cons vb (.cons vc (.cons vd .nil)))) xsId (slTy.substTyVars vt) = vc ∧
    Lambda.IdentInterp.withArgs (someFv f) (lsegFormals vt)
      (.cons va (.cons vb (.cons vc (.cons vd .nil)))) nId (intMono.substTyVars vt) = vd :=
  ⟨withArgs_fst, (withArgs_rest (by simp [sxId, hId])).trans withArgs_fst,
    (withArgs_rest (by simp [xsId, hId])).trans
      ((withArgs_rest (by simp [xsId, sxId])).trans withArgs_fst),
    (withArgs_rest (by simp [nId, hId])).trans ((withArgs_rest (by simp [nId, sxId])).trans
      ((withArgs_rest (by simp [nId, xsId])).trans withArgs_fst))⟩

set_option maxHeartbeats 400000 in
-- Building the denotation of the recursive call `lseg(hr, y, ys, n - 1)` under the four
-- binders of the body takes more than the default budget.
/-- **Folding a node into `lseg`.**  In every model of a factory with `lseg`'s body, where `m`
    splits into a map holding exactly `Some(Data(MkNode(d, y)))` at `x ≠ 0` and a list of `n - 1`
    nodes from `y` holding `ys`, `m` is a list of `n > 0` nodes from `x` holding
    `SCons(d, ys)`. -/
theorem lseg_cons {f : Core.Expression.Factory} (hops : BoolOps f)
    (hle : f.factory["Int.Le"]? = some (Lambda.intLeFunc (T := Core.CoreLParams)).func)
    (hsub : f.factory["Int.Sub"]? = some (Lambda.intSubFunc (T := Core.CoreLParams)).func)
    (hsep : f.factory["Map.sepConj"]? = some Core.mapSepConjFunc.func)
    (hu : UserFn f "lseg" [(hId, lheapTy), (sxId, .int), (xsId, slTy), (nId, .int)] lsegBodyE)
    (hpt : UserFn f "pointsTo" [(smId, heapTyAt tvK tvT), (sxId, tvK), (svId, cellTyAt tvK tvT)]
      pointsToBodyE)
    {m m₁ m₂ : LMap f} {x y n : Int} {d : Strata.SmtStr} {ys : SL f} (hn : ¬ n ≤ 0) (hx : x ≠ 0)
    (hs : lsplit f m m₁ m₂ = true) (h₁ : lsel f m₁ x = nodeCell f d y)
    (hw : nodeCell f d y ≠ lnone f) (ho : ∀ k, k ≠ x → lsel f m₁ k = lnone f)
    (h₂ : lsegL f m₂ y ys (n - 1) = true) :
    lsegL f m x (sconsL f d ys) n = true := by
  letI := f.model.allInhabited
  have heq := userFn_interp f.tyVarVal hu (Lambda.LExpr.typeCheck_to_HasTypeA rfl)
    (.cons m (.cons x (.cons (sconsL f d ys) (.cons n .nil))))
  change lsegL f m x _ n = _ at heq
  obtain ⟨hfm, hfx, hfxs, hfn⟩ := lsegArgs (f := f) (vt := f.tyVarVal) (va := m) (vb := x)
    (vc := sconsL f d ys) (vd := n)
  have hle' : ∀ a b : Int, (f.model.opInterp "Int.Le"
      ((Lambda.LMonoTy.int.arrow (Lambda.LMonoTy.int.arrow Lambda.LMonoTy.bool)).substTyVars
        f.tyVarVal) a b : Bool) = decide (a ≤ b) := Core.intLe_opInterp_of_lookup f.model hle
  have hsub' : ∀ a b : Int, (f.model.opInterp "Int.Sub"
      ((Lambda.LMonoTy.int.arrow (Lambda.LMonoTy.int.arrow Lambda.LMonoTy.int)).substTyVars
        f.tyVarVal) a b : Int) = a - b := Core.intSub_opInterp_of_lookup f.model hsub
  rw [heq]
  refine Eq.mpr (Lambda.denote_true_iff_of_Denotes (by dn hops)) ?_
  dsimp only
  rw [hfn, hfx, hfxs]
  rw (config := { transparency := .default }) [hle']
  have h0 : Lambda.denoteConst f.model.tcInterp f.model.opInterp f.tyVarVal
      (Lambda.LConst.intConst 0) = (0 : Int) :=
    rfl
  rw (config := { transparency := .default }) [h0, decide_eq_false hn]
  refine (Bool.and_eq_true _ _).mpr
    ⟨(Bool.not_eq_true' _).mpr (@decide_eq_false _ (Classical.propDecidable _) hx),
      @decide_eq_true _ (Classical.propDecidable _)
    ⟨d, Eq.mpr (Lambda.denote_true_iff_of_Denotes (by dn hops)) ?_⟩⟩
  refine @decide_eq_true _ (Classical.propDecidable _)
    ⟨ys, Eq.mpr (Lambda.denote_true_iff_of_Denotes (by dn hops)) ?_⟩
  refine @decide_eq_true _ (Classical.propDecidable _)
    ⟨y, Eq.mpr (Lambda.denote_true_iff_of_Denotes (by dn hops)) ?_⟩
  dsimp only
  rw [hfxs, hfm]
  refine (Bool.and_eq_true _ _).mpr ⟨@decide_eq_true _ (Classical.propDecidable _) rfl,
    (Core.mapSepConj_iff_split f.model hsep hops.and (intS f) (ocS f) m _ _ _).mpr ⟨m₁, m₂, hs, ?_,
      ?_⟩⟩
  · refine Eq.mpr (Lambda.denote_true_iff_of_Denotes (by dn hops)) ?_
    dsimp only
    rw [hfx]
    exact (pointsTo_iff_at nodeTy hops hpt m₁ x _).mpr ⟨hw, h₁, ho⟩
  · refine Eq.mpr (Lambda.denote_true_iff_of_Denotes (by denotes)) ?_
    dsimp only
    have h1 : Lambda.denoteConst f.model.tcInterp f.model.opInterp f.tyVarVal
        (Lambda.LConst.intConst 1) =
      (1 : Int) := rfl
    rw [hfn]
    rw (config := { transparency := .default }) [h1, hsub']
    exact h₂


/-- **The empty `lseg`.**  An empty heap is a list of `n ≤ 0` nodes from `0` holding
    `SNil()`. -/
theorem lseg_nil {f : Core.Expression.Factory} (hops : BoolOps f)
    (hle : f.factory["Int.Le"]? = some (Lambda.intLeFunc (T := Core.CoreLParams)).func)
    (hu : UserFn f "lseg" [(hId, lheapTy), (sxId, .int), (xsId, slTy), (nId, .int)] lsegBodyE)
    {m : LMap f} {n : Int} (hn : n ≤ 0) (hm : ∀ k, lsel f m k = lnone f) :
    lsegL f m 0 (snilL f) n = true := by
  letI := f.model.allInhabited
  have heq := userFn_interp f.tyVarVal hu (Lambda.LExpr.typeCheck_to_HasTypeA rfl)
    (.cons m (.cons (0 : Int) (.cons (snilL f) (.cons n .nil))))
  change lsegL f m 0 _ n = _ at heq
  obtain ⟨hfm, hfx, hfxs, hfn⟩ := lsegArgs (f := f) (vt := f.tyVarVal) (va := m) (vb := 0)
    (vc := snilL f) (vd := n)
  have hle' : ∀ a b : Int, (f.model.opInterp "Int.Le"
      ((Lambda.LMonoTy.int.arrow (Lambda.LMonoTy.int.arrow Lambda.LMonoTy.bool)).substTyVars
        f.tyVarVal) a b : Bool) = decide (a ≤ b) := Core.intLe_opInterp_of_lookup f.model hle
  rw [heq]
  refine Eq.mpr (Lambda.denote_true_iff_of_Denotes (by dn hops)) ?_
  dsimp only
  rw [hfn, hfx, hfxs]
  rw (config := { transparency := .default }) [hle']
  have h0 : Lambda.denoteConst f.model.tcInterp f.model.opInterp f.tyVarVal
      (Lambda.LConst.intConst 0) = (0 : Int) :=
    rfl
  rw (config := { transparency := .default }) [h0, decide_eq_true hn]
  refine (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr
    ⟨@decide_eq_true _ (Classical.propDecidable _) rfl,
      @decide_eq_true _ (Classical.propDecidable _) rfl⟩,
    @decide_eq_true _ (Classical.propDecidable _) fun k =>
      Eq.mpr (Lambda.denote_true_iff_of_Denotes (by dn hops)) ?_⟩
  dsimp only
  rw [hfm]
  exact @decide_eq_true _ (Classical.propDecidable _) (hm k)

set_option maxHeartbeats 400000 in
-- Building the denotation of the recursive call `lseg(hr, y, ys, n - 1)` under the four
-- binders of the body takes more than the default budget.
/-- **Unfolding `lseg`.**  A list of `n` nodes from `x` holding `xs` is, when `n ≤ 0`, the
    empty heap with `x = 0` and `xs = SNil()`; otherwise `x ≠ 0`, `xs = SCons(d, ys)`, and the
    heap splits into a map holding exactly `Some(Data(MkNode(d, y)))` at `x` and a list of `n - 1`
    nodes from `y` holding `ys`. -/
theorem lseg_cases {f : Core.Expression.Factory} (hops : BoolOps f)
    (hle : f.factory["Int.Le"]? = some (Lambda.intLeFunc (T := Core.CoreLParams)).func)
    (hsub : f.factory["Int.Sub"]? = some (Lambda.intSubFunc (T := Core.CoreLParams)).func)
    (hsep : f.factory["Map.sepConj"]? = some Core.mapSepConjFunc.func)
    (hu : UserFn f "lseg" [(hId, lheapTy), (sxId, .int), (xsId, slTy), (nId, .int)] lsegBodyE)
    (hpt : UserFn f "pointsTo" [(smId, heapTyAt tvK tvT), (sxId, tvK), (svId, cellTyAt tvK tvT)]
      pointsToBodyE)
    {m : LMap f} {x : Int} {xs : SL f} {n : Int} (h : lsegL f m x xs n = true) :
    (n ≤ 0 ∧ x = 0 ∧ xs = snilL f ∧ ∀ k, lsel f m k = lnone f) ∨
      (¬ n ≤ 0 ∧ x ≠ 0 ∧ ∃ d ys y, xs = sconsL f d ys ∧ ∃ m₁ m₂, lsplit f m m₁ m₂ = true ∧
        lsel f m₁ x = nodeCell f d y ∧ (∀ k, k ≠ x → lsel f m₁ k = lnone f) ∧
        lsegL f m₂ y ys (n - 1) = true) := by
  letI := f.model.allInhabited
  have heq := userFn_interp f.tyVarVal hu (Lambda.LExpr.typeCheck_to_HasTypeA rfl)
    (.cons m (.cons x (.cons xs (.cons n .nil))))
  change lsegL f m x xs n = _ at heq
  obtain ⟨hfm, hfx, hfxs, hfn⟩ := lsegArgs (f := f) (vt := f.tyVarVal) (va := m) (vb := x)
    (vc := xs) (vd := n)
  have hle' : ∀ a b : Int, (f.model.opInterp "Int.Le"
      ((Lambda.LMonoTy.int.arrow (Lambda.LMonoTy.int.arrow Lambda.LMonoTy.bool)).substTyVars
        f.tyVarVal) a b : Bool) = decide (a ≤ b) := Core.intLe_opInterp_of_lookup f.model hle
  have hsub' : ∀ a b : Int, (f.model.opInterp "Int.Sub"
      ((Lambda.LMonoTy.int.arrow (Lambda.LMonoTy.int.arrow Lambda.LMonoTy.int)).substTyVars
        f.tyVarVal) a b : Int) = a - b := Core.intSub_opInterp_of_lookup f.model hsub
  have h0 : Lambda.denoteConst f.model.tcInterp f.model.opInterp f.tyVarVal
      (Lambda.LConst.intConst 0) = (0 : Int) :=
    rfl
  have h1c : Lambda.denoteConst f.model.tcInterp f.model.opInterp f.tyVarVal
      (Lambda.LConst.intConst 1) =
    (1 : Int) := rfl
  rw [heq] at h
  have h1 := Eq.mp (Lambda.denote_true_iff_of_Denotes (by dn hops)) h
  dsimp only at h1
  rw [hfn, hfx, hfxs] at h1
  rw (config := { transparency := .default }) [hle', h0] at h1
  by_cases hn : n ≤ 0
  · rw (config := { transparency := .default }) [decide_eq_true hn] at h1
    obtain ⟨h2, h3⟩ := (Bool.and_eq_true _ _).mp h1
    obtain ⟨h4, h5⟩ := (Bool.and_eq_true _ _).mp h2
    refine .inl ⟨hn, @of_decide_eq_true _ (Classical.propDecidable _) h4,
      @of_decide_eq_true _ (Classical.propDecidable _) h5, fun k => ?_⟩
    have h6 := Eq.mp (Lambda.denote_true_iff_of_Denotes (by dn hops))
      (@of_decide_eq_true _ (Classical.propDecidable _) h3 k)
    dsimp only at h6
    rw [hfm] at h6
    exact @of_decide_eq_true _ (Classical.propDecidable _) h6
  · rw (config := { transparency := .default }) [decide_eq_false hn] at h1
    obtain ⟨h2, h3⟩ := (Bool.and_eq_true _ _).mp h1
    have hx : x ≠ 0 := @of_decide_eq_false _ (Classical.propDecidable _)
      ((Bool.not_eq_true' _).mp h2)
    obtain ⟨d, h4⟩ := @of_decide_eq_true _ (Classical.propDecidable _) h3
    have h5 := Eq.mp (Lambda.denote_true_iff_of_Denotes (by dn hops)) h4
    obtain ⟨ys, h6⟩ := @of_decide_eq_true _ (Classical.propDecidable _) h5
    have h7 := Eq.mp (Lambda.denote_true_iff_of_Denotes (by dn hops)) h6
    obtain ⟨y, h8⟩ := @of_decide_eq_true _ (Classical.propDecidable _) h7
    have h9 := Eq.mp (Lambda.denote_true_iff_of_Denotes (by dn hops)) h8
    dsimp only at h9
    rw [hfxs, hfm] at h9
    obtain ⟨h10, h11⟩ := (Bool.and_eq_true _ _).mp h9
    obtain ⟨m₁, m₂, hs, hp1, hp2⟩ :=
      (Core.mapSepConj_iff_split f.model hsep hops.and (intS f) (ocS f) m _ _ _).mp h11
    have hq1 := Eq.mp (Lambda.denote_true_iff_of_Denotes (by dn hops)) hp1
    dsimp only at hq1
    rw [hfx] at hq1
    obtain ⟨-, hq2, hq3⟩ := (pointsTo_iff_at nodeTy hops hpt m₁ x _).mp hq1
    have hq4 := Eq.mp (Lambda.denote_true_iff_of_Denotes (by denotes)) hp2
    dsimp only at hq4
    rw [hfn] at hq4
    rw (config := { transparency := .default }) [h1c, hsub'] at hq4
    exact .inr ⟨hn, hx, d, ys, y, @of_decide_eq_true _ (Classical.propDecidable _) h10, m₁, m₂,
      hs, hq2, hq3, hq4⟩

/-- The formals of `revOnto`, with the sorts of their values. -/
private abbrev revFormals (vt : Lambda.TyVarVal) : List (Core.Expression.Ident × Lambda.LSort) :=
  [(xsId, slTy), (accId, slTy), (rsId, slTy), (nId, Lambda.LMonoTy.int)].map
    fun (x : Core.Expression.Ident × Lambda.LMonoTy) => (x.fst, x.snd.substTyVars vt)

/-- `withArgs` at the formals of `revOnto` reads its four arguments. -/
private theorem revArgs {f : Core.Expression.Factory} {vt : Lambda.TyVarVal}
    {va vb vc : Lambda.SortDenote f.model.tcInterp (slTy.substTyVars vt)} {vd : Int} :
    Lambda.IdentInterp.withArgs (someFv f) (revFormals vt)
      (.cons va (.cons vb (.cons vc (.cons vd .nil)))) xsId (slTy.substTyVars vt) = va ∧
    Lambda.IdentInterp.withArgs (someFv f) (revFormals vt)
      (.cons va (.cons vb (.cons vc (.cons vd .nil)))) accId (slTy.substTyVars vt) = vb ∧
    Lambda.IdentInterp.withArgs (someFv f) (revFormals vt)
      (.cons va (.cons vb (.cons vc (.cons vd .nil)))) rsId (slTy.substTyVars vt) = vc ∧
    Lambda.IdentInterp.withArgs (someFv f) (revFormals vt)
      (.cons va (.cons vb (.cons vc (.cons vd .nil)))) nId (intMono.substTyVars vt) = vd :=
  ⟨withArgs_fst, (withArgs_rest (by simp [accId, xsId])).trans withArgs_fst,
    (withArgs_rest (by simp [rsId, xsId])).trans
      ((withArgs_rest (by simp [rsId, accId])).trans withArgs_fst),
    (withArgs_rest (by simp [nId, xsId])).trans ((withArgs_rest (by simp [nId, accId])).trans
      ((withArgs_rest (by simp [nId, rsId])).trans withArgs_fst))⟩

/-- The model's `revOnto`. -/
noncomputable abbrev revOntoL (f : Core.Expression.Factory) : SL f → SL f → SL f → Int → Bool :=
  f.model.opInterp "revOnto"
    ((Lambda.LMonoTy.arrow slTy (.arrow slTy (.arrow slTy (.arrow .int .bool)))).substTyVars
      f.tyVarVal)

/-- **`revOnto` of the empty list**: for `n ≤ 0`, the reverse of `SNil()` onto `acc` is
    `acc`. -/
theorem revOnto_nil {f : Core.Expression.Factory} (hops : BoolOps f)
    (hle : f.factory["Int.Le"]? = some (Lambda.intLeFunc (T := Core.CoreLParams)).func)
    (hu : UserFn f "revOnto" [(xsId, slTy), (accId, slTy), (rsId, slTy), (nId, .int)]
      revOntoBodyE)
    {acc : SL f} {n : Int} (hn : n ≤ 0) : revOntoL f (snilL f) acc acc n = true := by
  letI := f.model.allInhabited
  have heq := userFn_interp f.tyVarVal hu (Lambda.LExpr.typeCheck_to_HasTypeA rfl)
    (.cons (snilL f) (.cons acc (.cons acc (.cons n .nil))))
  change revOntoL f _ acc acc n = _ at heq
  obtain ⟨hfx, hfa, hfr, hfn⟩ := revArgs (f := f) (vt := f.tyVarVal) (va := snilL f) (vb := acc)
    (vc := acc) (vd := n)
  have hle' : ∀ a b : Int, (f.model.opInterp "Int.Le"
      ((Lambda.LMonoTy.int.arrow (Lambda.LMonoTy.int.arrow Lambda.LMonoTy.bool)).substTyVars
        f.tyVarVal) a b : Bool) = decide (a ≤ b) := Core.intLe_opInterp_of_lookup f.model hle
  have h0 : Lambda.denoteConst f.model.tcInterp f.model.opInterp f.tyVarVal
      (Lambda.LConst.intConst 0) = (0 : Int) :=
    rfl
  rw [heq]
  refine Eq.mpr (Lambda.denote_true_iff_of_Denotes (by dn hops)) ?_
  dsimp only
  rw [hfn, hfx, hfa, hfr]
  rw (config := { transparency := .default }) [hle', h0, decide_eq_true hn]
  exact (Bool.and_eq_true _ _).mpr ⟨@decide_eq_true _ (Classical.propDecidable _) rfl,
    @decide_eq_true _ (Classical.propDecidable _) rfl⟩

/-- **`revOnto` of a cons**: for `n > 0`, `rs` is the reverse of `SCons(d, ys)` onto `acc` when
    it is the reverse of `ys` onto `SCons(d, acc)` with `n - 1` data. -/
theorem revOnto_cons {f : Core.Expression.Factory} (hops : BoolOps f)
    (hle : f.factory["Int.Le"]? = some (Lambda.intLeFunc (T := Core.CoreLParams)).func)
    (hsub : f.factory["Int.Sub"]? = some (Lambda.intSubFunc (T := Core.CoreLParams)).func)
    (hu : UserFn f "revOnto" [(xsId, slTy), (accId, slTy), (rsId, slTy), (nId, .int)]
      revOntoBodyE)
    {d : Strata.SmtStr} {ys acc rs : SL f} {n : Int} (hn : ¬ n ≤ 0)
    (h : revOntoL f ys (sconsL f d acc) rs (n - 1) = true) :
    revOntoL f (sconsL f d ys) acc rs n = true := by
  letI := f.model.allInhabited
  have heq := userFn_interp f.tyVarVal hu (Lambda.LExpr.typeCheck_to_HasTypeA rfl)
    (.cons (sconsL f d ys) (.cons acc (.cons rs (.cons n .nil))))
  change revOntoL f _ acc rs n = _ at heq
  obtain ⟨hfx, hfa, hfr, hfn⟩ := revArgs (f := f) (vt := f.tyVarVal) (va := sconsL f d ys)
    (vb := acc) (vc := rs) (vd := n)
  have hle' : ∀ a b : Int, (f.model.opInterp "Int.Le"
      ((Lambda.LMonoTy.int.arrow (Lambda.LMonoTy.int.arrow Lambda.LMonoTy.bool)).substTyVars
        f.tyVarVal) a b : Bool) = decide (a ≤ b) := Core.intLe_opInterp_of_lookup f.model hle
  have hsub' : ∀ a b : Int, (f.model.opInterp "Int.Sub"
      ((Lambda.LMonoTy.int.arrow (Lambda.LMonoTy.int.arrow Lambda.LMonoTy.int)).substTyVars
        f.tyVarVal) a b : Int) = a - b := Core.intSub_opInterp_of_lookup f.model hsub
  have h0 : Lambda.denoteConst f.model.tcInterp f.model.opInterp f.tyVarVal
      (Lambda.LConst.intConst 0) = (0 : Int) :=
    rfl
  have h1 : Lambda.denoteConst f.model.tcInterp f.model.opInterp f.tyVarVal
      (Lambda.LConst.intConst 1) =
    (1 : Int) := rfl
  rw [heq]
  refine Eq.mpr (Lambda.denote_true_iff_of_Denotes (by dn hops)) ?_
  dsimp only
  rw [hfn]
  rw (config := { transparency := .default }) [hle', h0, decide_eq_false hn]
  refine @decide_eq_true _ (Classical.propDecidable _)
    ⟨d, Eq.mpr (Lambda.denote_true_iff_of_Denotes (by dn hops)) ?_⟩
  refine @decide_eq_true _ (Classical.propDecidable _)
    ⟨ys, Eq.mpr (Lambda.denote_true_iff_of_Denotes (by dn hops)) ?_⟩
  dsimp only
  rw [hfx, hfa, hfr, hfn]
  rw (config := { transparency := .default }) [h1, hsub']
  exact (Bool.and_eq_true _ _).mpr ⟨@decide_eq_true _ (Classical.propDecidable _) rfl, h⟩

/-- **`Some(w)` is not `None()`** in every model: two constructors of a datatype have disjoint
    images (`ConstrInterpConsistent.constr_disjoint`). -/
theorem someL_ne_none {f : Core.Expression.Factory} {fs fn : Lambda.LFunc Core.CoreLParams}
    (hs : f.factory["Some"]? = some fs) (hn : f.factory["None"]? = some fn)
    (hcs : fs.isConstr = true) (hcn : fn.isConstr = true) {vx : Core.Expression.Ident}
    (hins : fs.inputs = [(vx, .ftvar "a")]) (hos : fs.output = .tcons "Option" [.ftvar "a"])
    (hinn : fn.inputs = []) (hon : fn.output = .tcons "Option" [.ftvar "a"]) (w : CN f) :
    someL f w ≠ lnone f := by
  have hns := Lambda.FactoryG.getElem?_name hs
  have hnn := Lambda.FactoryG.getElem?_name hn
  have hd := f.model.constrConsistent.constr_disjoint fs fn
    (Lambda.FactoryG.getElem?_is_some_implies_mem hs)
    (Lambda.FactoryG.getElem?_is_some_implies_mem hn)
    hcs hcn (by rw [hns, hnn]; decide) (fun _ => cellNTy.substTyVars f.tyVarVal)
  obtain ⟨⟨nmS, _, _, _, insS, outS, _⟩, _⟩ := fs
  obtain ⟨⟨nmN, _, _, _, insN, outN, _⟩, _⟩ := fn
  simp only at hns hnn hins hos hinn hon hd
  subst hins hos hinn hon
  rw [hns, hnn] at hd
  exact hd rfl (.cons w .nil) .nil

/-- `listE` is a formula. -/
theorem listE_typed : listE.HasTypeA [] .bool := Lambda.LExpr.typeCheck_to_HasTypeA rfl
/-- `reversedE` is a formula. -/
theorem reversedE_typed : reversedE.HasTypeA [] .bool := Lambda.LExpr.typeCheck_to_HasTypeA rfl

unseal Lambda.LExpr.freeVars in
/-- **Reading `list` off its evaluation**: where `exists xs :: lseg(h, x, xs, n)` evaluates to
    `true` at a store holding the heap `m`, `x` and `n`, the model's `lseg` holds of them and
    some `xs`. -/
theorem lseg_of_eval {f : Core.Expression.Factory} {σ : Core.CoreStore} {m : LMap f}
    {x n : Int}
    (hh : σ hId = some ⟨f.model.tcInterp, lheapTy.substTyVars f.tyVarVal, m⟩)
    (hx : σ sxId = some (Lambda.SemValue.ofInt f.model.tcInterp x))
    (hn : σ nId = some (Lambda.SemValue.ofInt f.model.tcInterp n))
    (hev : Core.Expression.eval f σ listE = some (HasBool.ttVal f)) :
    ∃ xs : SL f, lsegL f m x xs n = true := by
  have hah := ann_eq (τ := lheapTy) rfl hh
  have hax := ann_eq (τ := intMono) rfl hx
  have han := ann_eq (τ := intMono) rfl hn
  have h := (eval_tt_iff ?_ ?_ listE_typed).mp hev
  · letI := f.model.allInhabited
    unfold dval at h
    have h1 := @of_decide_eq_true _ (Classical.propDecidable _)
      (Eq.mp (Lambda.denote_true_iff_of_Denotes (by denotes)) h)
    obtain ⟨xs, h2⟩ := h1
    have h3 := Eq.mp (Lambda.denote_true_iff_of_Denotes (by denotes)) h2
    have hfh := fvarVal_eq hh
    have hfx : Lambda.ValStore.fvarVal (T := Core.CoreLParams) f.model.tcInterp σ sxId
        (intMono.substTyVars f.tyVarVal) = x := fvarVal_eq hx
    have hfn : Lambda.ValStore.fvarVal (T := Core.CoreLParams) f.model.tcInterp σ nId
        (intMono.substTyVars f.tyVarVal) = n := fvarVal_eq hn
    dsimp only at h3
    rw [hfh, hfx, hfn] at h3
    exact ⟨xs, h3⟩
  · refine Lambda.LExpr.annotateFvars_eq_self _ fun y ty hy => ?_
    rw [show listE.freeVars = [(hId, some lheapTy), (sxId, some intMono), (nId, some intMono)]
      from rfl] at hy
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hy
    rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, rfl, hah⟩
    · exact ⟨_, rfl, hax⟩
    · exact ⟨_, rfl, han⟩
  · intro y hy
    rw [show Lambda.LExpr.LExpr.getVars listE = [hId, sxId, nId] from by simp [bv, nodeTy, lheapTy, slTy, lmv, lsegE, exE, listE]] at hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl
    · exact ⟨_, hh, rfl⟩
    · exact ⟨_, hx, rfl⟩
    · exact ⟨_, hn, rfl⟩

unseal Lambda.LExpr.freeVars in
/-- **Establishing `reversed` by evaluation**: at a store holding the heap `m` at `h`, the heap
    `m₀` at `old h`, `x`, `r` and `n`, `reversed` evaluates to `true` given witnesses `xs`, of
    which `m₀` is a list of `n` nodes from `x`, and `rs`, the reverse of `xs`, of which `m` is a
    list of `n` nodes from `r`. -/
theorem eval_reversed {f : Core.Expression.Factory} {σ : Core.CoreStore} (hops : BoolOps f)
    {m m₀ : LMap f} {x r n : Int} {xs rs : SL f}
    (hh : σ hId = some ⟨f.model.tcInterp, lheapTy.substTyVars f.tyVarVal, m⟩)
    (ho : σ hOldId = some ⟨f.model.tcInterp, lheapTy.substTyVars f.tyVarVal, m₀⟩)
    (hx : σ sxId = some (Lambda.SemValue.ofInt f.model.tcInterp x))
    (hr : σ rId = some (Lambda.SemValue.ofInt f.model.tcInterp r))
    (hn : σ nId = some (Lambda.SemValue.ofInt f.model.tcInterp n))
    (hold : lsegL f m₀ x xs n = true)
    (hrev : revOntoL f xs (snilL f) rs n = true) (hseg : lsegL f m r rs n = true) :
    Core.Expression.eval f σ reversedE = some (HasBool.ttVal f) := by
  have hah := ann_eq (τ := lheapTy) rfl hh
  have hao := ann_eq (τ := lheapTy) rfl ho
  have hax := ann_eq (τ := intMono) rfl hx
  have har := ann_eq (τ := intMono) rfl hr
  have han := ann_eq (τ := intMono) rfl hn
  refine (eval_tt_iff ?_ ?_ reversedE_typed).mpr ?_
  · refine Lambda.LExpr.annotateFvars_eq_self _ fun y ty hy => ?_
    rw [show reversedE.freeVars = [(hOldId, some lheapTy), (sxId, some intMono),
      (nId, some intMono), (nId, some intMono), (hId, some lheapTy), (rId, some intMono),
      (nId, some intMono)] from rfl] at hy
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hy
    rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩
    · exact ⟨_, rfl, hao⟩
    · exact ⟨_, rfl, hax⟩
    · exact ⟨_, rfl, han⟩
    · exact ⟨_, rfl, han⟩
    · exact ⟨_, rfl, hah⟩
    · exact ⟨_, rfl, har⟩
    · exact ⟨_, rfl, han⟩
  · intro y hy
    rw [show Lambda.LExpr.LExpr.getVars reversedE = [hOldId, sxId, nId, nId, hId, rId, nId]
      from by simp [bv, andE, nodeTy, lheapTy, slTy, lmv, snilE, lsegE, revOntoE, exE, reversedE]] at hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, ho, rfl⟩
    · exact ⟨_, hx, rfl⟩
    · exact ⟨_, hn, rfl⟩
    · exact ⟨_, hn, rfl⟩
    · exact ⟨_, hh, rfl⟩
    · exact ⟨_, hr, rfl⟩
    · exact ⟨_, hn, rfl⟩
  · letI := f.model.allInhabited
    unfold dval
    have hfh := fvarVal_eq hh
    have hfo := fvarVal_eq ho
    have hfx : Lambda.ValStore.fvarVal (T := Core.CoreLParams) f.model.tcInterp σ sxId
        (intMono.substTyVars f.tyVarVal) = x := fvarVal_eq hx
    have hfr : Lambda.ValStore.fvarVal (T := Core.CoreLParams) f.model.tcInterp σ rId
        (intMono.substTyVars f.tyVarVal) = r := fvarVal_eq hr
    have hfn : Lambda.ValStore.fvarVal (T := Core.CoreLParams) f.model.tcInterp σ nId
        (intMono.substTyVars f.tyVarVal) = n := fvarVal_eq hn
    refine Eq.mpr (Lambda.denote_true_iff_of_Denotes (by dn hops)) ?_
    refine @decide_eq_true _ (Classical.propDecidable _)
      ⟨xs, Eq.mpr (Lambda.denote_true_iff_of_Denotes (by dn hops)) ?_⟩
    refine @decide_eq_true _ (Classical.propDecidable _)
      ⟨rs, Eq.mpr (Lambda.denote_true_iff_of_Denotes (by dn hops)) ?_⟩
    dsimp only
    rw [hfh, hfo, hfx, hfr, hfn]
    exact (Bool.and_eq_true _ _).mpr ⟨hold, (Bool.and_eq_true _ _).mpr ⟨hrev, hseg⟩⟩

/-! ### The destructors at a constructor -/

/-- A variable `w` of the type `τ`. -/
abbrev wE (τ : Lambda.LMonoTy) : Core.Expression.Expr := .read Core.valueLoc ⟨"w", ()⟩ (some τ)
/-- A variable `z` of the type `τ`. -/
abbrev zE (τ : Lambda.LMonoTy) : Core.Expression.Expr := .read Core.valueLoc ⟨"z", ()⟩ (some τ)

/-- `Option..val` at `Option (Cell int Node)`. -/
abbrev valS : Lambda.Subst := Lambda.Subst.ofZip ["a"] [cellNTy]
/-- `Cell..data` at `Cell Node`. -/
abbrev cdataS : Lambda.Subst := Lambda.Subst.ofZip ["K", "T"] [.int, nodeTy]

/-- The model's `Option..val` at `Option (Cell int Node)`. -/
noncomputable abbrev valL (f : Core.Expression.Factory) :
    Lambda.SortDenote f.model.tcInterp (ocS f) → CN f :=
  f.model.opInterp "Option..val" ((Lambda.LMonoTy.arrow ocTy cellNTy).substTyVars f.tyVarVal)
/-- The model's `Cell..data` at `Cell Node`. -/
noncomputable abbrev cdataL (f : Core.Expression.Factory) : CN f → ND f :=
  f.model.opInterp "Cell..data" ((Lambda.LMonoTy.arrow cellNTy nodeTy).substTyVars f.tyVarVal)
/-- The model's `Node..data`. -/
noncomputable abbrev dataL (f : Core.Expression.Factory) : ND f → Strata.SmtStr :=
  f.model.opInterp "Node..data" ((Lambda.LMonoTy.arrow nodeTy dataTy).substTyVars f.tyVarVal)
/-- The model's `Node..next`. -/
noncomputable abbrev nextL (f : Core.Expression.Factory) : ND f → Int :=
  f.model.opInterp "Node..next" ((Lambda.LMonoTy.arrow nodeTy .int).substTyVars f.tyVarVal)

/-- **`Option..val(Some(w)) = w`** in every model of a factory whose `Option..val`, at
    `Option (Cell int Node)`, evaluates `Option..val(Some(w))` to `w`. -/
theorem val_some {f : Core.Expression.Factory} {fn : Lambda.LFunc Core.CoreLParams}
    (hlk : f.factory["Option..val"]? = some fn)
    (hin : (fn.inputs.map Prod.snd).map (Lambda.LMonoTy.subst valS) = [ocTy])
    (hout : fn.output.subst valS = cellNTy)
    (heval : fn.concreteEval.bind (fun ce => ce Core.coreLoc (some (fn.instTy valS))
      [someE (wE cellNTy)]) = some (wE cellNTy)) (w : CN f) :
    valL f (someL f w) = w := by
  letI := f.model.allInhabited
  let FV : Lambda.FreeVarVal Core.CoreLParams f.model.tcInterp :=
    Lambda.IdentInterp.withArgs (someFv f) [(⟨"w", ()⟩, cellNTy.substTyVars f.tyVarVal)]
      (.cons w .nil)
  have hw : FV ⟨"w", ()⟩ (cellNTy.substTyVars f.tyVarVal) = w :=
    Lambda.IdentInterp.withArgs_cons_self (T := Core.CoreLParams) _ _ _ _ _ _
  have key := Core.opInterp_of_concreteEval_subst f.model hlk
    (Lambda.FactoryG.getElem?_name hlk) valS heval f.tyVarVal FV
  rw [hin, hout] at key
  have k2 := key (.cons (Lambda.LExpr.typeCheck_to_HasTypeA rfl) .nil)
    (Lambda.LExpr.typeCheck_to_HasTypeA rfl) (Lambda.LExpr.ctorsIn_all (by simp [Lambda.LExpr.ctorsIn, someE, wE]))
    ((Lambda.LExpr.ctorsIn_iff _ _).1 (by simp [Lambda.LExpr.ctorsIn, wE]))
  have hs := Lambda.denote_eq_of_Denotes (tcInterp := f.model.tcInterp)
    (opInterp := f.model.opInterp) (fvarVal := FV) (vt := f.tyVarVal) (bvarVal := .nil)
    (e := someE (wE cellNTy)) (τ := ocTy) (h := Lambda.LExpr.typeCheck_to_HasTypeA rfl)
    (w := someL f w) (by denotes) (by rw [hw])
  exact (congrArg (valL f) hs.symm).trans (k2.symm.trans (by erw [Lambda.denote_fvar]; exact hw))

/-- **`Cell..data(Data(w)) = w`** in every model of a factory whose `Cell..data`, at
    `Cell Node`, evaluates `Cell..data(Data(w))` to `w`. -/
theorem cdata_data {f : Core.Expression.Factory} {fn : Lambda.LFunc Core.CoreLParams}
    (hlk : f.factory["Cell..data"]? = some fn)
    (hin : (fn.inputs.map Prod.snd).map (Lambda.LMonoTy.subst cdataS) = [cellNTy])
    (hout : fn.output.subst cdataS = nodeTy)
    (heval : fn.concreteEval.bind (fun ce => ce Core.coreLoc (some (fn.instTy cdataS))
      [dataCE (wE nodeTy)]) = some (wE nodeTy)) (w : ND f) :
    cdataL f (dataCL f w) = w := by
  letI := f.model.allInhabited
  let FV : Lambda.FreeVarVal Core.CoreLParams f.model.tcInterp :=
    Lambda.IdentInterp.withArgs (someFv f) [(⟨"w", ()⟩, nodeS f)] (.cons w .nil)
  have hw : FV ⟨"w", ()⟩ (nodeS f) = w :=
    Lambda.IdentInterp.withArgs_cons_self (T := Core.CoreLParams) _ _ _ _ _ _
  have key := Core.opInterp_of_concreteEval_subst f.model hlk
    (Lambda.FactoryG.getElem?_name hlk) cdataS heval f.tyVarVal FV
  rw [hin, hout] at key
  have k2 := key (.cons (Lambda.LExpr.typeCheck_to_HasTypeA rfl) .nil)
    (Lambda.LExpr.typeCheck_to_HasTypeA rfl) (Lambda.LExpr.ctorsIn_all (by simp [Lambda.LExpr.ctorsIn, wE]))
    ((Lambda.LExpr.ctorsIn_iff _ _).1 (by simp [Lambda.LExpr.ctorsIn, wE]))
  have hs := Lambda.denote_eq_of_Denotes (tcInterp := f.model.tcInterp)
    (opInterp := f.model.opInterp) (fvarVal := FV) (vt := f.tyVarVal) (bvarVal := .nil)
    (e := dataCE (wE nodeTy)) (τ := cellNTy) (h := Lambda.LExpr.typeCheck_to_HasTypeA rfl)
    (w := dataCL f w) (by denotes) (by rw [hw])
  exact (congrArg (cdataL f) hs.symm).trans (k2.symm.trans (by erw [Lambda.denote_fvar]; exact hw))

/-- The free-variable valuation reading `z` and `w`. -/
private noncomputable abbrev zwFv (f : Core.Expression.Factory) (z : Strata.SmtStr) (w : Int) :
    Lambda.FreeVarVal Core.CoreLParams f.model.tcInterp :=
  Lambda.IdentInterp.withArgs (someFv f)
    [(⟨"z", ()⟩, dataTy.substTyVars f.tyVarVal), (⟨"w", ()⟩, Lambda.LMonoTy.int.substTyVars
      f.tyVarVal)] (.cons z (.cons w .nil))

/-- `MkNode(z, w)` denotes the model's `MkNode` at `z` and `w`. -/
private theorem denote_mkNode {f : Core.Expression.Factory} (z : Strata.SmtStr) (w : Int)
    (h : Lambda.LExpr.HasTypeA [] (mkNodeE (zE dataTy) (wE .int)) nodeTy) :
    (letI := f.model.allInhabited
     Lambda.LExpr.denote f.model.tcInterp f.model.opInterp (zwFv f z w) f.tyVarVal .nil
      (mkNodeE (zE dataTy) (wE .int)) nodeTy h) = mkNodeL f z w := by
  letI := f.model.allInhabited
  have hz : zwFv f z w ⟨"z", ()⟩ (dataTy.substTyVars f.tyVarVal) = z :=
    Lambda.IdentInterp.withArgs_cons_self (T := Core.CoreLParams) _ _ _ _ _ _
  have hw : zwFv f z w ⟨"w", ()⟩ (Lambda.LMonoTy.int.substTyVars f.tyVarVal) = w :=
    (Lambda.IdentInterp.withArgs_cons_of_ne (T := Core.CoreLParams) _ _ _ _ _
      (by simp)).trans (Lambda.IdentInterp.withArgs_cons_self (T := Core.CoreLParams) _ _ _ _ _ _)
  exact Lambda.denote_eq_of_Denotes (tcInterp := f.model.tcInterp)
    (opInterp := f.model.opInterp) (fvarVal := zwFv f z w) (vt := f.tyVarVal) (bvarVal := .nil)
    (e := mkNodeE (zE dataTy) (wE .int)) (τ := nodeTy) (h := h) (w := mkNodeL f z w)
    (by denotes) (by rw [hz, hw])

/-- **`Node..data(MkNode(z, w)) = z`** in every model of a factory whose `Node..data`
    evaluates `Node..data(MkNode(z, w))` to `z`. -/
theorem data_mkNode {f : Core.Expression.Factory} {fn : Lambda.LFunc Core.CoreLParams}
    (hlk : f.factory["Node..data"]? = some fn)
    (hin : (fn.inputs.map Prod.snd).map (Lambda.LMonoTy.subst Lambda.Subst.empty) = [nodeTy])
    (hout : fn.output.subst Lambda.Subst.empty = dataTy)
    (heval : fn.concreteEval.bind (fun ce => ce Core.coreLoc (some (fn.instTy Lambda.Subst.empty))
      [mkNodeE (zE dataTy) (wE .int)]) = some (zE dataTy)) (z : Strata.SmtStr) (w : Int) :
    dataL f (mkNodeL f z w) = z := by
  letI := f.model.allInhabited
  have key := Core.opInterp_of_concreteEval_subst f.model hlk
    (Lambda.FactoryG.getElem?_name hlk) Lambda.Subst.empty heval f.tyVarVal (zwFv f z w)
  rw [hin, hout] at key
  have k2 := key (.cons (Lambda.LExpr.typeCheck_to_HasTypeA rfl) .nil)
    (Lambda.LExpr.typeCheck_to_HasTypeA rfl) (Lambda.LExpr.ctorsIn_all (by simp [Lambda.LExpr.ctorsIn, wE, zE]))
    ((Lambda.LExpr.ctorsIn_iff _ _).1 (by simp [Lambda.LExpr.ctorsIn, zE]))
  have hz : zwFv f z w ⟨"z", ()⟩ (dataTy.substTyVars f.tyVarVal) = z :=
    Lambda.IdentInterp.withArgs_cons_self (T := Core.CoreLParams) _ _ _ _ _ _
  exact (congrArg (dataL f) (denote_mkNode z w _).symm).trans (k2.symm.trans (by erw [Lambda.denote_fvar]; exact hz))

/-- **`Node..next(MkNode(z, w)) = w`** in every model of a factory whose `Node..next`
    evaluates `Node..next(MkNode(z, w))` to `w`. -/
theorem next_mkNode {f : Core.Expression.Factory} {fn : Lambda.LFunc Core.CoreLParams}
    (hlk : f.factory["Node..next"]? = some fn)
    (hin : (fn.inputs.map Prod.snd).map (Lambda.LMonoTy.subst Lambda.Subst.empty) = [nodeTy])
    (hout : fn.output.subst Lambda.Subst.empty = .int)
    (heval : fn.concreteEval.bind (fun ce => ce Core.coreLoc (some (fn.instTy Lambda.Subst.empty))
      [mkNodeE (zE dataTy) (wE .int)]) = some (wE .int)) (z : Strata.SmtStr) (w : Int) :
    nextL f (mkNodeL f z w) = w := by
  letI := f.model.allInhabited
  have key := Core.opInterp_of_concreteEval_subst f.model hlk
    (Lambda.FactoryG.getElem?_name hlk) Lambda.Subst.empty heval f.tyVarVal (zwFv f z w)
  rw [hin, hout] at key
  have k2 := key (.cons (Lambda.LExpr.typeCheck_to_HasTypeA rfl) .nil)
    (Lambda.LExpr.typeCheck_to_HasTypeA rfl) (Lambda.LExpr.ctorsIn_all (by simp [Lambda.LExpr.ctorsIn, wE, zE]))
    ((Lambda.LExpr.ctorsIn_iff _ _).1 (by simp [Lambda.LExpr.ctorsIn, wE]))
  have hw : zwFv f z w ⟨"w", ()⟩ (Lambda.LMonoTy.int.substTyVars f.tyVarVal) = w :=
    (Lambda.IdentInterp.withArgs_cons_of_ne (T := Core.CoreLParams) _ _ _ _ _
      (by simp)).trans (Lambda.IdentInterp.withArgs_cons_self (T := Core.CoreLParams) _ _ _ _ _ _)
  exact (congrArg (nextL f) (denote_mkNode z w _).symm).trans (k2.symm.trans (by erw [Lambda.denote_fvar]; exact hw))

/-! ### Nodes with three integer fields

`SeparationUnstructuredBST.lean` declares a node of a binary search tree,
`datatype Node { MkNode(key: int, left: int, right: int) }`; the cells holding one have the type
of the list's (`ocTy`), so `val_some` and `cdata_data` apply to them. -/

/-- The model's `MkNode`, of a node with three integer fields. -/
noncomputable abbrev mkNode3L (f : Core.Expression.Factory) : Int → Int → Int → ND f :=
  f.model.opInterp "MkNode"
    ((Lambda.LMonoTy.arrow .int (.arrow .int (.arrow .int nodeTy))).substTyVars f.tyVarVal)
/-- The cell `Some(Data(MkNode(k, l, r)))` holding a node with three integer fields. -/
noncomputable abbrev node3Cell (f : Core.Expression.Factory) (k l r : Int) :
    Lambda.SortDenote f.model.tcInterp (ocS f) :=
  someL f (dataCL f (mkNode3L f k l r))
/-- The model's field `n` of a node. -/
noncomputable abbrev fieldL (n : String) (f : Core.Expression.Factory) : ND f → Int :=
  f.model.opInterp n ((Lambda.LMonoTy.arrow nodeTy .int).substTyVars f.tyVarVal)

/-- `MkNode(z, w, u)`, of a node with three integer fields. -/
abbrev mkNode3E (a b c : Core.Expression.Expr) : Core.Expression.Expr :=
  .app Core.valueLoc (.app Core.valueLoc (.app Core.valueLoc (.op Core.valueLoc ⟨"MkNode", ()⟩
    (some (.arrow .int (.arrow .int (.arrow .int nodeTy))))) a) b) c
/-- A variable `u` of the type `τ`. -/
abbrev uE (τ : Lambda.LMonoTy) : Core.Expression.Expr :=
  .read Core.valueLoc ⟨"u", ()⟩ (some τ)

/-- A free-variable valuation, read only at the variables it is updated at. -/
private noncomputable def someFv3 (f : Core.Expression.Factory) :
    Lambda.FreeVarVal Core.CoreLParams f.model.tcInterp :=
  fun _ s => @default _ (@Lambda.SortDenote.instInhabited f.model.tcInterp f.model.allInhabited s)

/-- The free-variable valuation reading `z`, `w` and `u`. -/
private noncomputable abbrev zwuFv (f : Core.Expression.Factory) (z w u : Int) :
    Lambda.FreeVarVal Core.CoreLParams f.model.tcInterp :=
  Lambda.IdentInterp.withArgs (someFv3 f)
    [(⟨"z", ()⟩, Lambda.LMonoTy.int.substTyVars f.tyVarVal),
      (⟨"w", ()⟩, Lambda.LMonoTy.int.substTyVars f.tyVarVal),
      (⟨"u", ()⟩, Lambda.LMonoTy.int.substTyVars f.tyVarVal)] (.cons z (.cons w (.cons u .nil)))

/-- `zwuFv` reads `z`, `w` and `u`. -/
private theorem zwuFv_vals {f : Core.Expression.Factory} {z w u : Int} :
    zwuFv f z w u ⟨"z", ()⟩ (Lambda.LMonoTy.int.substTyVars f.tyVarVal) = z ∧
    zwuFv f z w u ⟨"w", ()⟩ (Lambda.LMonoTy.int.substTyVars f.tyVarVal) = w ∧
    zwuFv f z w u ⟨"u", ()⟩ (Lambda.LMonoTy.int.substTyVars f.tyVarVal) = u :=
  ⟨Lambda.IdentInterp.withArgs_cons_self (T := Core.CoreLParams) _ _ _ _ _ _,
    (Lambda.IdentInterp.withArgs_cons_of_ne (T := Core.CoreLParams) _ _ _ _ _ (by simp)).trans
      (Lambda.IdentInterp.withArgs_cons_self (T := Core.CoreLParams) _ _ _ _ _ _),
    (Lambda.IdentInterp.withArgs_cons_of_ne (T := Core.CoreLParams) _ _ _ _ _ (by simp)).trans
      ((Lambda.IdentInterp.withArgs_cons_of_ne (T := Core.CoreLParams) _ _ _ _ _
        (by simp)).trans (Lambda.IdentInterp.withArgs_cons_self (T := Core.CoreLParams) _ _ _ _
          _ _))⟩

/-- `MkNode(z, w, u)` denotes the model's `MkNode` at `z`, `w` and `u`. -/
private theorem denote_mkNode3 {f : Core.Expression.Factory} (z w u : Int)
    (h : Lambda.LExpr.HasTypeA [] (mkNode3E (zE .int) (wE .int) (uE .int)) nodeTy) :
    (letI := f.model.allInhabited
     Lambda.LExpr.denote f.model.tcInterp f.model.opInterp (zwuFv f z w u) f.tyVarVal .nil
      (mkNode3E (zE .int) (wE .int) (uE .int)) nodeTy h) = mkNode3L f z w u := by
  letI := f.model.allInhabited
  obtain ⟨hz, hw, hu⟩ := zwuFv_vals (f := f) (z := z) (w := w) (u := u)
  exact Lambda.denote_eq_of_Denotes (tcInterp := f.model.tcInterp)
    (opInterp := f.model.opInterp) (fvarVal := zwuFv f z w u) (vt := f.tyVarVal)
    (bvarVal := .nil) (e := mkNode3E (zE .int) (wE .int) (uE .int)) (τ := nodeTy) (h := h)
    (w := mkNode3L f z w u) (by denotes) (by rw [hz, hw, hu])

/-- **A field of `MkNode(z, w, u)`** is what the field's concrete evaluator gives for
    `MkNode(z, w, u)`, the variable `x` among `z`, `w` and `u`. -/
private theorem field_mkNode3 {f : Core.Expression.Factory} {n : String}
    {fn : Lambda.LFunc Core.CoreLParams} (hlk : f.factory[n]? = some fn)
    (hin : (fn.inputs.map Prod.snd).map (Lambda.LMonoTy.subst Lambda.Subst.empty) = [nodeTy])
    (hout : fn.output.subst Lambda.Subst.empty = .int) (x : String)
    (heval : fn.concreteEval.bind (fun ce => ce Core.coreLoc (some (fn.instTy Lambda.Subst.empty))
      [mkNode3E (zE .int) (wE .int) (uE .int)]) =
        some (.read Core.valueLoc ⟨x, ()⟩ (some .int))) (z w u : Int) :
    fieldL n f (mkNode3L f z w u) =
      zwuFv f z w u ⟨x, ()⟩ (Lambda.LMonoTy.int.substTyVars f.tyVarVal) := by
  letI := f.model.allInhabited
  have key := Core.opInterp_of_concreteEval_subst f.model hlk
    (Lambda.FactoryG.getElem?_name hlk) Lambda.Subst.empty heval f.tyVarVal (zwuFv f z w u)
  rw [hin, hout] at key
  have k2 := key (.cons (Lambda.LExpr.typeCheck_to_HasTypeA rfl) .nil)
    (Lambda.LExpr.typeCheck_to_HasTypeA rfl) (Lambda.LExpr.ctorsIn_all (by simp [Lambda.LExpr.ctorsIn, wE, zE]))
    ((Lambda.LExpr.ctorsIn_iff _ _).1 (by simp [Lambda.LExpr.ctorsIn]))
  erw [Lambda.denote_fvar] at k2
  exact (congrArg (fieldL n f) (denote_mkNode3 z w u _).symm).trans k2.symm

/-- **The first field of `MkNode(z, w, u)` is `z`** in every model of a factory whose field `n`
    evaluates `n(MkNode(z, w, u))` to `z`. -/
theorem fieldZ_mkNode3 {f : Core.Expression.Factory} {n : String}
    {fn : Lambda.LFunc Core.CoreLParams} (hlk : f.factory[n]? = some fn)
    (hin : (fn.inputs.map Prod.snd).map (Lambda.LMonoTy.subst Lambda.Subst.empty) = [nodeTy])
    (hout : fn.output.subst Lambda.Subst.empty = .int)
    (heval : fn.concreteEval.bind (fun ce => ce Core.coreLoc (some (fn.instTy Lambda.Subst.empty))
      [mkNode3E (zE .int) (wE .int) (uE .int)]) = some (zE .int)) (z w u : Int) :
    fieldL n f (mkNode3L f z w u) = z :=
  (field_mkNode3 hlk hin hout "z" heval z w u).trans zwuFv_vals.1

/-- **The second field of `MkNode(z, w, u)` is `w`** in every model of a factory whose field
    `n` evaluates `n(MkNode(z, w, u))` to `w`. -/
theorem fieldW_mkNode3 {f : Core.Expression.Factory} {n : String}
    {fn : Lambda.LFunc Core.CoreLParams} (hlk : f.factory[n]? = some fn)
    (hin : (fn.inputs.map Prod.snd).map (Lambda.LMonoTy.subst Lambda.Subst.empty) = [nodeTy])
    (hout : fn.output.subst Lambda.Subst.empty = .int)
    (heval : fn.concreteEval.bind (fun ce => ce Core.coreLoc (some (fn.instTy Lambda.Subst.empty))
      [mkNode3E (zE .int) (wE .int) (uE .int)]) = some (wE .int)) (z w u : Int) :
    fieldL n f (mkNode3L f z w u) = w :=
  (field_mkNode3 hlk hin hout "w" heval z w u).trans zwuFv_vals.2.1

/-- **The third field of `MkNode(z, w, u)` is `u`** in every model of a factory whose field `n`
    evaluates `n(MkNode(z, w, u))` to `u`. -/
theorem fieldU_mkNode3 {f : Core.Expression.Factory} {n : String}
    {fn : Lambda.LFunc Core.CoreLParams} (hlk : f.factory[n]? = some fn)
    (hin : (fn.inputs.map Prod.snd).map (Lambda.LMonoTy.subst Lambda.Subst.empty) = [nodeTy])
    (hout : fn.output.subst Lambda.Subst.empty = .int)
    (heval : fn.concreteEval.bind (fun ce => ce Core.coreLoc (some (fn.instTy Lambda.Subst.empty))
      [mkNode3E (zE .int) (wE .int) (uE .int)]) = some (uE .int)) (z w u : Int) :
    fieldL n f (mkNode3L f z w u) = u :=
  (field_mkNode3 hlk hin hout "u" heval z w u).trans zwuFv_vals.2.2

/-! ## The formulas of `Search` in `SeparationUnstructuredBST.lean`

`Search`'s precondition `bst(h, root, keys, d)` says that the fragment is exactly a binary search
tree from `root`, of depth at most `d`, whose keys are those the map `keys : Map int bool` holds
of. `bst` is a recursive function whose body unfolds one node with `Map.sepConj` and the
prelude's `pointsTo`; `bst_cases` reads its body through its denotation, and `bst_of_eval`
reads the precondition off its evaluation.
-/

/-- The formal `keys`. -/
@[expose] def keysId : Core.Expression.Ident := ⟨"keys", ()⟩
/-- The formal `d`. -/
@[expose] def dId : Core.Expression.Ident := ⟨"d", ()⟩
/-- The type of a key set, `Map int bool`. -/
abbrev kmTy : Lambda.LMonoTy := .tcons "Map" [.int, .bool]
/-- A key-set-annotated variable. -/
abbrev kv (x : Core.Expression.Ident) : Core.Expression.Expr := .read Core.valueLoc x (some kmTy)
/-- `m[k]`, of a key set `m`. -/
abbrev kselE (m k : Core.Expression.Expr) : Core.Expression.Expr :=
  .app Core.valueLoc (.app Core.valueLoc
    (.op Core.valueLoc ⟨"select", ()⟩ (some (.arrow kmTy (.arrow .int .bool)))) m) k
/-- `forall n : int :: body`. -/
abbrev allNE (n : String) (body : Core.Expression.Expr) : Core.Expression.Expr :=
  .quant Core.valueLoc .all n (some .int) (bv 0) body
/-- `bst(h, x, keys, d)`. -/
abbrev bstE (h x ks d : Core.Expression.Expr) : Core.Expression.Expr :=
  .app Core.valueLoc (.app Core.valueLoc (.app Core.valueLoc (.app Core.valueLoc
    (.op Core.valueLoc ⟨"bst", ()⟩
      (some (.arrow lheapTy (.arrow .int (.arrow kmTy (.arrow .int .bool)))))) h) x) ks) d

/-- `(forall z :: !(keys[z])) && (forall a :: h[a] == None())`: no key, and an empty heap. -/
abbrev bstEmptyE : Core.Expression.Expr :=
  andE (allNE "z" (notE (kselE (kv keysId) (bv 0))))
    (allNE "a" (.eq Core.valueLoc (lselE (lmv hId) (bv 0)) lnoneE))

/-- The body of `bst(h, x, keys, d)`, every metadata replaced by `valueLoc`:
    `if int.le(d, 0) then x == 0 && empty else if x == 0 then empty else
    exists kx, l, r, kl, kr :: keys[kx] && (keys agrees with kl below kx) &&
    (keys agrees with kr above kx) && (kl is below kx) && (kr is above kx) &&
    Map.sepConj(h, fun hx => pointsTo(hx, x, Some(Data(MkNode(kx, l, r)))),
      fun hs => Map.sepConj(hs, fun hl => bst(hl, l, kl, d - 1),
        fun hr => bst(hr, r, kr, d - 1), None()), None())`. -/
abbrev bstBodyE : Core.Expression.Expr :=
  .ite Core.valueLoc (cmpIntE "Int.Le" (v dId) (ic 0))
    (andE (andE (.eq Core.valueLoc (v sxId) (ic 0)) (allNE "z" (notE (kselE (kv keysId) (bv 0)))))
      (allNE "a" (.eq Core.valueLoc (lselE (lmv hId) (bv 0)) lnoneE)))
    (.ite Core.valueLoc (.eq Core.valueLoc (v sxId) (ic 0)) bstEmptyE
      (exE "kx" .int (exE "l" .int (exE "r" .int (exE "kl" kmTy (exE "kr" kmTy
        (andE (andE (andE (andE (andE (kselE (kv keysId) (bv 4))
          (allNE "z" (impE (cmpIntE "Int.Lt" (bv 0) (bv 5))
            (.eq Core.valueLoc (kselE (kv keysId) (bv 0)) (kselE (bv 2) (bv 0))))))
          (allNE "z" (impE (cmpIntE "Int.Lt" (bv 5) (bv 0))
            (.eq Core.valueLoc (kselE (kv keysId) (bv 0)) (kselE (bv 1) (bv 0))))))
          (allNE "z" (impE (kselE (bv 2) (bv 0)) (cmpIntE "Int.Lt" (bv 0) (bv 5)))))
          (allNE "z" (impE (kselE (bv 1) (bv 0)) (cmpIntE "Int.Lt" (bv 5) (bv 0)))))
          (lsepConjE (lmv hId)
            (llamE "hx" (lptE (bv 0) (v sxId) (someE (dataCE (mkNode3E (bv 5) (bv 4) (bv 3))))))
            (llamE "hs" (lsepConjE (bv 0)
              (llamE "hl" (bstE (bv 0) (bv 5) (bv 3) (subE (v dId) (ic 1))))
              (llamE "hr" (bstE (bv 0) (bv 4) (bv 2) (subE (v dId) (ic 1))))))))))))))

/-- The sort of a key set under the runtime factory `f`. -/
abbrev kmS (f : Core.Expression.Factory) : Lambda.LSort := kmTy.substTyVars f.tyVarVal
/-- The model's key sets: maps from integers to Booleans. -/
abbrev KM (f : Core.Expression.Factory) : Type :=
  Int → Lambda.SortDenote f.model.tcInterp (Lambda.LMonoTy.bool.substTyVars f.tyVarVal)
/-- The model's `select` on key sets. -/
noncomputable abbrev kselL (f : Core.Expression.Factory) (m : KM f) (z : Int) : Bool :=
  Core.selectInterp f.model (intS f) (Lambda.LMonoTy.bool.substTyVars f.tyVarVal) m z
/-- The model's `bst`. -/
noncomputable abbrev bstL (f : Core.Expression.Factory) : LMap f → Int → KM f → Int → Bool :=
  f.model.opInterp "bst"
    ((Lambda.LMonoTy.arrow lheapTy (.arrow .int (.arrow kmTy (.arrow .int .bool)))).substTyVars
      f.tyVarVal)

/-- The formals of `bst`, with the sorts of their values. -/
private abbrev bstFormals (vt : Lambda.TyVarVal) : List (Core.Expression.Ident × Lambda.LSort) :=
  [(hId, lheapTy), (sxId, Lambda.LMonoTy.int), (keysId, kmTy), (dId, Lambda.LMonoTy.int)].map
    fun (x : Core.Expression.Ident × Lambda.LMonoTy) => (x.fst, x.snd.substTyVars vt)

/-- `withArgs` at the formals of `bst` reads its four arguments. -/
private theorem bstArgs {f : Core.Expression.Factory} {vt : Lambda.TyVarVal}
    {va : Lambda.SortDenote f.model.tcInterp (lheapTy.substTyVars vt)} {vb : Int}
    {vc : Lambda.SortDenote f.model.tcInterp (kmTy.substTyVars vt)} {vd : Int} :
    Lambda.IdentInterp.withArgs (someFv f) (bstFormals vt)
      (.cons va (.cons vb (.cons vc (.cons vd .nil)))) hId (lheapTy.substTyVars vt) = va ∧
    Lambda.IdentInterp.withArgs (someFv f) (bstFormals vt)
      (.cons va (.cons vb (.cons vc (.cons vd .nil)))) sxId (intMono.substTyVars vt) = vb ∧
    Lambda.IdentInterp.withArgs (someFv f) (bstFormals vt)
      (.cons va (.cons vb (.cons vc (.cons vd .nil)))) keysId (kmTy.substTyVars vt) = vc ∧
    Lambda.IdentInterp.withArgs (someFv f) (bstFormals vt)
      (.cons va (.cons vb (.cons vc (.cons vd .nil)))) dId (intMono.substTyVars vt) = vd :=
  ⟨withArgs_fst, (withArgs_rest (by simp [sxId, hId])).trans withArgs_fst,
    (withArgs_rest (by simp [keysId, hId])).trans
      ((withArgs_rest (by simp [keysId, sxId])).trans withArgs_fst),
    (withArgs_rest (by simp [dId, hId])).trans ((withArgs_rest (by simp [dId, sxId])).trans
      ((withArgs_rest (by simp [dId, keysId])).trans withArgs_fst))⟩

set_option maxHeartbeats 800000 in
-- Building the denotation of the body of `bst`, with its five binders and two recursive calls,
-- takes more than the default budget.
/-- **Unfolding `bst`.**  A binary search tree from `x` of depth at most `d` with the keys `km`
    is, when `x = 0`, the empty heap with no key; otherwise `d > 0`, and some key `kx`, addresses
    `l` and `r` and key sets `kl` and `kr` are such that `km` holds of `kx`, agrees with `kl`
    below `kx` and with `kr` above it, `kl` is below `kx` and `kr` above it, and the heap splits
    into a map holding exactly `Some(Data(MkNode(kx, l, r)))` at `x` and a map that splits into
    binary search trees from `l` with the keys `kl` and from `r` with the keys `kr`, of depth at
    most `d - 1`. -/
theorem bst_cases {f : Core.Expression.Factory} (hops : BoolOps f)
    (hle : f.factory["Int.Le"]? = some (Lambda.intLeFunc (T := Core.CoreLParams)).func)
    (hlt : f.factory["Int.Lt"]? = some (Lambda.intLtFunc (T := Core.CoreLParams)).func)
    (hsub : f.factory["Int.Sub"]? = some (Lambda.intSubFunc (T := Core.CoreLParams)).func)
    (hsep : f.factory["Map.sepConj"]? = some Core.mapSepConjFunc.func)
    (hu : UserFn f "bst" [(hId, lheapTy), (sxId, .int), (keysId, kmTy), (dId, .int)] bstBodyE)
    (hpt : UserFn f "pointsTo" [(smId, heapTyAt tvK tvT), (sxId, tvK), (svId, cellTyAt tvK tvT)]
      pointsToBodyE)
    {m : LMap f} {x : Int} {km : KM f} {d : Int} (h : bstL f m x km d = true) :
    (x = 0 ∧ (∀ z, kselL f km z = false) ∧ ∀ a, lsel f m a = lnone f) ∨
      (¬ d ≤ 0 ∧ x ≠ 0 ∧ ∃ (kx l r : Int) (kl kr : KM f), kselL f km kx = true ∧
        (∀ z, z < kx → kselL f km z = kselL f kl z) ∧
        (∀ z, kx < z → kselL f km z = kselL f kr z) ∧
        (∀ z, kselL f kl z = true → z < kx) ∧ (∀ z, kselL f kr z = true → kx < z) ∧
        ∃ m₁ ms, lsplit f m m₁ ms = true ∧ lsel f m₁ x = node3Cell f kx l r ∧
          (∀ k, k ≠ x → lsel f m₁ k = lnone f) ∧
          ∃ ml mr, lsplit f ms ml mr = true ∧ bstL f ml l kl (d - 1) = true ∧
            bstL f mr r kr (d - 1) = true) := by
  letI := f.model.allInhabited
  have heq := userFn_interp f.tyVarVal hu (Lambda.LExpr.typeCheck_to_HasTypeA rfl)
    (.cons m (.cons x (.cons km (.cons d .nil))))
  change bstL f m x km d = _ at heq
  obtain ⟨hfm, hfx, hfk, hfd⟩ := bstArgs (f := f) (vt := f.tyVarVal) (va := m) (vb := x)
    (vc := km) (vd := d)
  have hle' : ∀ a b : Int, (f.model.opInterp "Int.Le"
      ((Lambda.LMonoTy.int.arrow (Lambda.LMonoTy.int.arrow Lambda.LMonoTy.bool)).substTyVars
        f.tyVarVal) a b : Bool) = decide (a ≤ b) := Core.intLe_opInterp_of_lookup f.model hle
  have hlt' : ∀ a b : Int, (f.model.opInterp "Int.Lt"
      ((Lambda.LMonoTy.int.arrow (Lambda.LMonoTy.int.arrow Lambda.LMonoTy.bool)).substTyVars
        f.tyVarVal) a b : Bool) = decide (a < b) := Core.intLt_opInterp_of_lookup f.model hlt
  have hsub' : ∀ a b : Int, (f.model.opInterp "Int.Sub"
      ((Lambda.LMonoTy.int.arrow (Lambda.LMonoTy.int.arrow Lambda.LMonoTy.int)).substTyVars
        f.tyVarVal) a b : Int) = a - b := Core.intSub_opInterp_of_lookup f.model hsub
  have h0 : Lambda.denoteConst f.model.tcInterp f.model.opInterp f.tyVarVal
      (Lambda.LConst.intConst 0) = (0 : Int) :=
    rfl
  have h1c : Lambda.denoteConst f.model.tcInterp f.model.opInterp f.tyVarVal
      (Lambda.LConst.intConst 1) =
    (1 : Int) := rfl
  rw [heq] at h
  have h1 := Eq.mp (Lambda.denote_true_iff_of_Denotes (by dn hops)) h
  dsimp only at h1
  rw [hfd, hfx] at h1
  rw (config := { transparency := .default }) [hle', h0] at h1
  by_cases hd : d ≤ 0
  · rw (config := { transparency := .default }) [decide_eq_true hd, Bool.cond_true] at h1
    obtain ⟨h2, hm⟩ := (Bool.and_eq_true _ _).mp h1
    obtain ⟨hx, hk⟩ := (Bool.and_eq_true _ _).mp h2
    refine .inl ⟨@of_decide_eq_true _ (Classical.propDecidable _) hx, ?_⟩
    refine ⟨fun z => ?_, fun a => ?_⟩
    · have h2 := Eq.mp (Lambda.denote_true_iff_of_Denotes (by dn hops))
        (@of_decide_eq_true _ (Classical.propDecidable _) hk z)
      dsimp only at h2
      rw [hfk] at h2
      exact (Bool.not_eq_true' _).mp h2
    · have h2 := Eq.mp (Lambda.denote_true_iff_of_Denotes (by dn hops))
        (@of_decide_eq_true _ (Classical.propDecidable _) hm a)
      dsimp only at h2
      rw [hfm] at h2
      exact @of_decide_eq_true _ (Classical.propDecidable _) h2
  rw (config := { transparency := .default }) [decide_eq_false hd, Bool.cond_false] at h1
  have hcond : ∀ c a b : Bool, (bif c then a else b) = true →
      (c = true ∧ a = true) ∨ (c = false ∧ b = true) := by decide
  rcases hcond _ _ _ h1 with ⟨hb, h1⟩ | ⟨hb, h1⟩
  · have hx : x = 0 := @of_decide_eq_true _ (Classical.propDecidable _) hb
    obtain ⟨hk, hm⟩ := (Bool.and_eq_true _ _).mp h1
    refine .inl ⟨hx, ?_⟩
    refine ⟨fun z => ?_, fun a => ?_⟩
    · have h2 := Eq.mp (Lambda.denote_true_iff_of_Denotes (by dn hops))
        (@of_decide_eq_true _ (Classical.propDecidable _) hk z)
      dsimp only at h2
      rw [hfk] at h2
      exact (Bool.not_eq_true' _).mp h2
    · have h2 := Eq.mp (Lambda.denote_true_iff_of_Denotes (by dn hops))
        (@of_decide_eq_true _ (Classical.propDecidable _) hm a)
      dsimp only at h2
      rw [hfm] at h2
      exact @of_decide_eq_true _ (Classical.propDecidable _) h2
  have hx : x ≠ 0 := @of_decide_eq_false _ (Classical.propDecidable _) hb
  obtain ⟨kx, h2⟩ := @of_decide_eq_true _ (Classical.propDecidable _) h1
  obtain ⟨l, h3⟩ := @of_decide_eq_true _ (Classical.propDecidable _)
    (Eq.mp (Lambda.denote_true_iff_of_Denotes (by dn hops)) h2)
  obtain ⟨r, h4⟩ := @of_decide_eq_true _ (Classical.propDecidable _)
    (Eq.mp (Lambda.denote_true_iff_of_Denotes (by dn hops)) h3)
  obtain ⟨kl, h5⟩ := @of_decide_eq_true _ (Classical.propDecidable _)
    (Eq.mp (Lambda.denote_true_iff_of_Denotes (by dn hops)) h4)
  obtain ⟨kr, h6⟩ := @of_decide_eq_true _ (Classical.propDecidable _)
    (Eq.mp (Lambda.denote_true_iff_of_Denotes (by dn hops)) h5)
  have h7 := Eq.mp (Lambda.denote_true_iff_of_Denotes (by dn hops)) h6
  dsimp only at h7
  rw [hfk, hfm] at h7
  obtain ⟨h8, hsepc⟩ := (Bool.and_eq_true _ _).mp h7
  obtain ⟨h9, hkr⟩ := (Bool.and_eq_true _ _).mp h8
  obtain ⟨h10, hkl⟩ := (Bool.and_eq_true _ _).mp h9
  obtain ⟨h11, hgt⟩ := (Bool.and_eq_true _ _).mp h10
  obtain ⟨hkx, hlt2⟩ := (Bool.and_eq_true _ _).mp h11
  refine .inr ⟨hd, hx, kx, l, r, kl, kr, hkx, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_,
    fun z hz => ?_, ?_⟩
  · have h := Eq.mp (Lambda.denote_true_iff_of_Denotes (by dn hops))
      (@of_decide_eq_true _ (Classical.propDecidable _) hlt2 z)
    dsimp only at h
    rw [hfk] at h
    rw (config := { transparency := .default }) [hlt'] at h
    have hmp : ∀ a b : Bool, (!a || b) = true → a = true → b = true := by decide
    exact @of_decide_eq_true _ (Classical.propDecidable _)
      (hmp _ _ h (@decide_eq_true _ (Int.decLt _ _) hz))
  · have h := Eq.mp (Lambda.denote_true_iff_of_Denotes (by dn hops))
      (@of_decide_eq_true _ (Classical.propDecidable _) hgt z)
    dsimp only at h
    rw [hfk] at h
    rw (config := { transparency := .default }) [hlt'] at h
    have hmp : ∀ a b : Bool, (!a || b) = true → a = true → b = true := by decide
    exact @of_decide_eq_true _ (Classical.propDecidable _)
      (hmp _ _ h (@decide_eq_true _ (Int.decLt _ _) hz))
  · have h := Eq.mp (Lambda.denote_true_iff_of_Denotes (by dn hops))
      (@of_decide_eq_true _ (Classical.propDecidable _) hkl z)
    dsimp only at h
    rw (config := { transparency := .default }) [hlt'] at h
    have hmp : ∀ a b : Bool, (!a || b) = true → a = true → b = true := by decide
    exact @of_decide_eq_true _ (Int.decLt _ _) (hmp _ _ h hz)
  · have h := Eq.mp (Lambda.denote_true_iff_of_Denotes (by dn hops))
      (@of_decide_eq_true _ (Classical.propDecidable _) hkr z)
    dsimp only at h
    rw (config := { transparency := .default }) [hlt'] at h
    have hmp : ∀ a b : Bool, (!a || b) = true → a = true → b = true := by decide
    exact @of_decide_eq_true _ (Int.decLt _ _) (hmp _ _ h hz)
  · obtain ⟨m₁, ms, hs, hp1, hp2⟩ :=
      (Core.mapSepConj_iff_split f.model hsep hops.and (intS f) (ocS f) m _ _ _).mp hsepc
    have hq1 := Eq.mp (Lambda.denote_true_iff_of_Denotes (by dn hops)) hp1
    dsimp only at hq1
    rw [hfx] at hq1
    obtain ⟨-, hq2, hq3⟩ := (pointsTo_iff_at nodeTy hops hpt m₁ x _).mp hq1
    have hq4 := Eq.mp (Lambda.denote_true_iff_of_Denotes (by dn hops)) hp2
    dsimp only at hq4
    obtain ⟨ml, mr, hs2, hpl, hpr⟩ :=
      (Core.mapSepConj_iff_split f.model hsep hops.and (intS f) (ocS f) ms _ _ _).mp hq4
    have hl := Eq.mp (Lambda.denote_true_iff_of_Denotes (by denotes)) hpl
    dsimp only at hl
    rw [hfd] at hl
    rw (config := { transparency := .default }) [h1c, hsub'] at hl
    have hr := Eq.mp (Lambda.denote_true_iff_of_Denotes (by denotes)) hpr
    dsimp only at hr
    rw [hfd] at hr
    rw (config := { transparency := .default }) [h1c, hsub'] at hr
    exact ⟨m₁, ms, hs, hq2, hq3, ml, mr, hs2, hl, hr⟩

/-- `bst(h, x, keys, d)`, of the root variable `x`, is a formula. -/
theorem bstE_typed (x : Core.Expression.Ident) :
    (bstE (lmv hId) (v x) (kv keysId) (v dId)).HasTypeA [] .bool :=
  Lambda.LExpr.typeCheck_to_HasTypeA rfl

unseal Lambda.LExpr.freeVars in
/-- **Reading `bst` off its evaluation**: where `bst(h, x, keys, d)` evaluates to `true` at a
    store holding the heap `m`, the root `rx` at `x`, the key set `km` and the depth `dd`, the
    model's `bst` holds of them. -/
theorem bst_of_eval {f : Core.Expression.Factory} {σ : Core.CoreStore} {x : Core.Expression.Ident}
    {m : LMap f} {km : KM f} {rx dd : Int}
    (hh : σ hId = some ⟨f.model.tcInterp, lheapTy.substTyVars f.tyVarVal, m⟩)
    (hx : σ x = some (Lambda.SemValue.ofInt f.model.tcInterp rx))
    (hk : σ keysId = some ⟨f.model.tcInterp, kmS f, km⟩)
    (hd : σ dId = some (Lambda.SemValue.ofInt f.model.tcInterp dd))
    (hev : Core.Expression.eval f σ (bstE (lmv hId) (v x) (kv keysId) (v dId)) =
      some (HasBool.ttVal f)) :
    bstL f m rx km dd = true := by
  have hah := ann_eq (τ := lheapTy) rfl hh
  have hax := ann_eq (τ := intMono) rfl hx
  have hak := ann_eq (τ := kmTy) rfl hk
  have had := ann_eq (τ := intMono) rfl hd
  have h := (eval_tt_iff ?_ ?_ (bstE_typed x)).mp hev
  · letI := f.model.allInhabited
    unfold dval at h
    have h3 := Eq.mp (Lambda.denote_true_iff_of_Denotes (by denotes)) h
    have hfh := fvarVal_eq hh
    have hfx : Lambda.ValStore.fvarVal (T := Core.CoreLParams) f.model.tcInterp σ x
        (intMono.substTyVars f.tyVarVal) = rx := fvarVal_eq hx
    have hfk := fvarVal_eq hk
    have hfd : Lambda.ValStore.fvarVal (T := Core.CoreLParams) f.model.tcInterp σ dId
        (intMono.substTyVars f.tyVarVal) = dd := fvarVal_eq hd
    dsimp only at h3
    rw [hfh, hfx, hfk, hfd] at h3
    exact h3
  · refine Lambda.LExpr.annotateFvars_eq_self _ fun y ty hy => ?_
    rw [show (bstE (lmv hId) (v x) (kv keysId) (v dId)).freeVars = [(hId, some lheapTy),
      (x, some intMono), (keysId, some kmTy), (dId, some intMono)] from rfl] at hy
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hy
    rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, rfl, hah⟩
    · exact ⟨_, rfl, hax⟩
    · exact ⟨_, rfl, hak⟩
    · exact ⟨_, rfl, had⟩
  · intro y hy
    rw [show Lambda.LExpr.LExpr.getVars (bstE (lmv hId) (v x) (kv keysId) (v dId)) =
      [hId, x, keysId, dId] from by simp [nodeTy, lheapTy, lmv, kmTy, kv, bstE]] at hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact ⟨_, hh, rfl⟩
    · exact ⟨_, hx, rfl⟩
    · exact ⟨_, hk, rfl⟩
    · exact ⟨_, hd, rfl⟩

/-! ## The formulas of `Put` in `SeparationWand.lean`

`Put(a, v, h)` writes `v` at the cell `a`. Its separation specification states, with the
separating implication `Map.sepImp`, that the fragment is the cell at `a` and a rest which,
composed with a cell at `a` holding `v`, satisfies the uninterpreted `good`:

- `ne_none_of_eval` reads `valid`, `v != None()`;
- `ramified_of_eval` reads `ramified`: Lean maps `m₁` and `m₂` split the fragment, `m₁`
  allocating exactly `a`, and every map that splits into `m₂` and a map holding exactly `v` at
  `a` satisfies `good` (`Core.mapSepImp_iff_split`);
- `eval_good` establishes `good(h)`.
-/

/-- A cell-annotated variable. -/
abbrev cellV (x : Core.Expression.Ident) : Core.Expression.Expr :=
  .read Core.valueLoc x (some cellTy)

/-- `Map.sepImp(h, P1, P2, None())`. -/
abbrev sepImpE (h P1 P2 : Core.Expression.Expr) : Core.Expression.Expr :=
  .app Core.valueLoc (.app Core.valueLoc (.app Core.valueLoc (.app Core.valueLoc
    (.op Core.valueLoc ⟨"Map.sepImp", ()⟩ (some (Core.mapSepImpTy .int cellTy))) h) P1) P2) noneE

/-- `good(m)`. -/
abbrev goodE (m : Core.Expression.Expr) : Core.Expression.Expr :=
  .app Core.valueLoc (.op Core.valueLoc ⟨"good", ()⟩ (some (.arrow heapTy .bool))) m

/-- `Put`'s precondition `valid`, `v != None()`. -/
abbrev someVE : Core.Expression.Expr := notE (.eq Core.valueLoc (cellV svId) noneE)

/-- `Put`'s precondition `ramified`, `Map.sepConj(h, fun ha => singleton(ha, a),
    fun hr => Map.sepImp(hr, fun hb => pointsTo(hb, a, v), fun hq => good(hq), None()),
    None())`: the fragment is the cell at `a` and a rest that, with `a ↦ v` put in, is `good`. -/
abbrev ramifiedE : Core.Expression.Expr :=
  sepConjE (mv hId) (lamE "ha" (singletonE (bv 0) (v aId)))
    (lamE "hr" (sepImpE (bv 0) (lamE "hb" (pointsToE (bv 0) (v aId) (cellV svId)))
      (lamE "hq" (goodE (bv 0)))))

/-- `Put`'s postcondition `good`, `good(h)`. -/
abbrev goodHE : Core.Expression.Expr := goodE (mv hId)

/-- The model's `good`. -/
noncomputable abbrev goodI (f : Core.Expression.Factory) :
    Lambda.TyDenote f.model.tcInterp f.tyVarVal heapTy → Bool :=
  f.model.opInterp "good" ((Lambda.LMonoTy.arrow heapTy .bool).substTyVars f.tyVarVal)

/-- `someVE` is a formula. -/
theorem someVE_typed : someVE.HasTypeA [] .bool := Lambda.LExpr.typeCheck_to_HasTypeA rfl

/-- **Reading `ramified`.**  Where it denotes `true` at a store holding the heap `m`, the
    address `ia` and the cell `w` at `v`, maps `m₁` and `m₂` split `m`, `m₁` allocating exactly
    `ia`, and every map `mB` that splits into `m₂` and a map holding exactly `w` at `ia`, `w`
    being allocated, satisfies `good`. -/
private theorem ramified_of_denote {f : Core.Expression.Factory} {σ : Core.CoreStore}
    (hops : BoolOps f) (hsep : f.factory["Map.sepConj"]? = some Core.mapSepConjFunc.func)
    (hwand : f.factory["Map.sepImp"]? = some Core.mapSepImpFunc.func)
    (hsg : UserFn f "singleton" [(smId, heapTyAt tvK tvT), (sxId, tvK)] singletonBodyE)
    (hpt : UserFn f "pointsTo" [(smId, heapTyAt tvK tvT), (sxId, tvK), (svId, cellTyAt tvK tvT)]
      pointsToBodyE)
    {m : Lambda.TyDenote f.model.tcInterp f.tyVarVal heapTy} {ia : Int}
    {w : Lambda.TyDenote f.model.tcInterp f.tyVarVal cellTy}
    (hh : σ hId = some ⟨f.model.tcInterp, heapTy.substTyVars f.tyVarVal, m⟩)
    (ha : σ aId = some (Lambda.SemValue.ofInt f.model.tcInterp ia))
    (hv : σ svId = some ⟨f.model.tcInterp, cellTy.substTyVars f.tyVarVal, w⟩)
    (hev : dval f σ ramifiedE (Lambda.LExpr.typeCheck_to_HasTypeA rfl) = true) :
    ∃ m₁ m₂, splitI f m m₁ m₂ (noneI f) = true ∧ selI f m₁ ia ≠ noneI f ∧
      (∀ k, k ≠ ia → selI f m₁ k = noneI f) ∧
      ∀ mA mB, splitI f mB m₂ mA (noneI f) = true → w ≠ noneI f → selI f mA ia = w →
        (∀ k, k ≠ ia → selI f mA k = noneI f) → goodI f mB = true := by
  letI := f.model.allInhabited
  unfold dval at *
  have hfh := fvarVal_eq hh
  have hfa : Lambda.ValStore.fvarVal (T := Core.CoreLParams) f.model.tcInterp σ aId
      (intMono.substTyVars f.tyVarVal) = ia := fvarVal_eq ha
  have hfv := fvarVal_eq hv
  have h3 := Eq.mp (Lambda.denote_true_iff_of_Denotes (by
    repeat (any_goals (first
      | exact Lambda.LExpr.typeCheck_to_HasTypeA rfl
      | apply Lambda.Denotes.abs_denote
      | denotes_step)))) hev
  obtain ⟨m₁, m₂, hs, h4, h5⟩ := (Core.mapSepConj_iff_split f.model hsep hops.and
    (intS f) (cellTy.substTyVars f.tyVarVal) _ _ _ _).mp h3
  have h6 := Eq.mp (Lambda.denote_true_iff_of_Denotes (by denotes)) h4
  rw [hfa] at h6
  obtain ⟨hna, hoa⟩ := (singleton_iff hops hsg m₁ ia).mp h6
  have h7 := Eq.mp (Lambda.denote_true_iff_of_Denotes (by
    repeat (any_goals (first
      | exact Lambda.LExpr.typeCheck_to_HasTypeA rfl
      | apply Lambda.Denotes.abs_denote
      | denotes_step)))) h5
  have hw := (Core.mapSepImp_iff_split f.model hwand hops.and hops.imp
    (intS f) (cellTy.substTyVars f.tyVarVal) _ _ _ _).mp h7
  rw [hfh] at hs
  refine ⟨m₁, m₂, hs, hna, hoa, fun mA mB hsplit hwn hsa hoA => ?_⟩
  have h8 := hw mA mB hsplit (by
    refine Eq.mpr (Lambda.denote_true_iff_of_Denotes (by denotes)) ?_
    rw [hfa, hfv]
    exact (pointsTo_iff hops hpt mA ia w).mpr ⟨hwn, hsa, hoA⟩)
  exact Eq.mp (Lambda.denote_true_iff_of_Denotes (by denotes)) h8

unseal Lambda.LExpr.freeVars in
/-- **Reading `ramified` off its evaluation**: `ramified_of_denote` for a store holding the
    heap, the address and the cell. -/
theorem ramified_of_eval {f : Core.Expression.Factory} {σ : Core.CoreStore}
    (hops : BoolOps f) (hsep : f.factory["Map.sepConj"]? = some Core.mapSepConjFunc.func)
    (hwand : f.factory["Map.sepImp"]? = some Core.mapSepImpFunc.func)
    (hsg : UserFn f "singleton" [(smId, heapTyAt tvK tvT), (sxId, tvK)] singletonBodyE)
    (hpt : UserFn f "pointsTo" [(smId, heapTyAt tvK tvT), (sxId, tvK), (svId, cellTyAt tvK tvT)]
      pointsToBodyE)
    {m : Lambda.TyDenote f.model.tcInterp f.tyVarVal heapTy} {ia : Int}
    {w : Lambda.TyDenote f.model.tcInterp f.tyVarVal cellTy}
    (hh : σ hId = some ⟨f.model.tcInterp, heapTy.substTyVars f.tyVarVal, m⟩)
    (ha : σ aId = some (Lambda.SemValue.ofInt f.model.tcInterp ia))
    (hv : σ svId = some ⟨f.model.tcInterp, cellTy.substTyVars f.tyVarVal, w⟩)
    (hev : Core.Expression.eval f σ ramifiedE = some (HasBool.ttVal f)) :
    ∃ m₁ m₂, splitI f m m₁ m₂ (noneI f) = true ∧ selI f m₁ ia ≠ noneI f ∧
      (∀ k, k ≠ ia → selI f m₁ k = noneI f) ∧
      ∀ mA mB, splitI f mB m₂ mA (noneI f) = true → w ≠ noneI f → selI f mA ia = w →
        (∀ k, k ≠ ia → selI f mA k = noneI f) → goodI f mB = true := by
  have hah := ann_eq (τ := heapTy) rfl hh
  have haa := ann_eq (τ := intMono) rfl ha
  have hav := ann_eq (τ := cellTy) rfl hv
  refine ramified_of_denote hops hsep hwand hsg hpt hh ha hv ((eval_tt_iff ?_ ?_ _).mp hev)
  · refine Lambda.LExpr.annotateFvars_eq_self _ fun x ty hx => ?_
    rw [show ramifiedE.freeVars = [(hId, some heapTy), (aId, some intMono), (aId, some intMono),
      (svId, some cellTy)] from rfl] at hx
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx
    rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, rfl, hah⟩
    · exact ⟨_, rfl, haa⟩
    · exact ⟨_, rfl, haa⟩
    · exact ⟨_, rfl, hav⟩
  · intro x hx
    rw [show Lambda.LExpr.LExpr.getVars ramifiedE = [hId, aId, aId, svId] from by simp [dataTy, cellTy, heapTy, noneE, mv, bv, sepConjE, lamE, pointsToE, singletonE, cellV, sepImpE, goodE, ramifiedE]] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨_, hh, rfl⟩
    · exact ⟨_, ha, rfl⟩
    · exact ⟨_, ha, rfl⟩
    · exact ⟨_, hv, rfl⟩

unseal Lambda.LExpr.freeVars in
/-- **Reading `valid` off its evaluation**: where `v != None()` evaluates to `true` at a store
    holding the cell `w` at `v`, `w` is allocated. -/
theorem ne_none_of_eval {f : Core.Expression.Factory} {σ : Core.CoreStore} (hops : BoolOps f)
    {w : Lambda.TyDenote f.model.tcInterp f.tyVarVal cellTy}
    (hv : σ svId = some ⟨f.model.tcInterp, cellTy.substTyVars f.tyVarVal, w⟩)
    (hev : Core.Expression.eval f σ someVE = some (HasBool.ttVal f)) : w ≠ noneI f := by
  have hav := ann_eq (τ := cellTy) rfl hv
  have h := (eval_tt_iff ?_ ?_ someVE_typed).mp hev
  · letI := f.model.allInhabited
    unfold dval at h
    have h1 := Eq.mp (Lambda.denote_true_iff_of_Denotes (by dn hops)) h
    rw [fvarVal_eq hv] at h1
    intro hw
    rw [hw] at h1
    simp at h1
  · refine Lambda.LExpr.annotateFvars_eq_self _ fun x ty hx => ?_
    rw [show someVE.freeVars = [(svId, some cellTy)] from rfl] at hx
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx
    obtain ⟨rfl, rfl⟩ := hx
    exact ⟨_, rfl, hav⟩
  · intro x hx
    rw [show Lambda.LExpr.LExpr.getVars someVE = [svId] from by simp [dataTy, cellTy, noneE, notE, cellV, someVE]] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact ⟨_, hv, rfl⟩

unseal Lambda.LExpr.freeVars in
/-- **Establishing `good(h)` by evaluation**: at a store holding the heap `m`, of which `good`
    holds, `good(h)` evaluates to `true`. -/
theorem eval_good {f : Core.Expression.Factory} {σ : Core.CoreStore}
    {m : Lambda.TyDenote f.model.tcInterp f.tyVarVal heapTy}
    (hh : σ hId = some ⟨f.model.tcInterp, heapTy.substTyVars f.tyVarVal, m⟩)
    (hg : goodI f m = true) :
    Core.Expression.eval f σ goodHE = some (HasBool.ttVal f) := by
  have hah := ann_eq (τ := heapTy) rfl hh
  refine (eval_tt_iff ?_ ?_ (Lambda.LExpr.typeCheck_to_HasTypeA rfl)).mpr ?_
  · refine Lambda.LExpr.annotateFvars_eq_self _ fun x ty hx => ?_
    rw [show goodHE.freeVars = [(hId, some heapTy)] from rfl] at hx
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx
    obtain ⟨rfl, rfl⟩ := hx
    exact ⟨_, rfl, hah⟩
  · intro x hx
    rw [show Lambda.LExpr.LExpr.getVars goodHE = [hId] from by simp [dataTy, heapTy, mv, goodE, goodHE]] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact ⟨_, hh, rfl⟩
  · letI := f.model.allInhabited
    unfold dval
    refine Eq.mpr (Lambda.denote_true_iff_of_Denotes (by denotes)) ?_
    rw [fvarVal_eq hh]
    exact hg

/-! ## The formulas of `SortPair` in `SeparationWithControlFlow.lean`

`SortPair(a, b, h)` sorts the cells at `a` and `b`. Its separation specification ensures
`sortedPair`: where the entry fragment `old(h)` holds the cells out of order
(`cellLt(old(h)[b], old(h)[a])`), the fragment holds them swapped (`swappedFragE`), and
otherwise as they were (`keptFragE`).

- `eval_dval` evaluates a well-typed formula whose variables the store binds to its
  denotation;
- `eval_condPair` evaluates the comparison of the entry cells;
- `eval_keptFrag` establishes `keptFragE`, as `eval_swappedFrag` does `swappedFragE`;
- `eval_sortedPair` establishes `sortedPair` from either.
-/

/-- `cellLt(x, y)`. -/
abbrev cellLtE (x y : Core.Expression.Expr) : Core.Expression.Expr :=
  .app Core.valueLoc (.app Core.valueLoc
    (.op Core.valueLoc ⟨"cellLt", ()⟩ (some (.arrow cellTy (.arrow cellTy .bool)))) x) y

/-- `cellLt(old(h)[b], old(h)[a])`: the entry cells are out of order. -/
abbrev condPairE : Core.Expression.Expr :=
  cellLtE (selE (mv hOldId) (v bId)) (selE (mv hOldId) (v aId))

/-- `Map.sepConj(h, fun ha => pointsTo(ha, a, old(h)[a]), fun hb => pointsTo(hb, b,
    old(h)[b]), None())`: the fragment holds the entry cells where they were. -/
abbrev keptFragE : Core.Expression.Expr :=
  sepConjE (mv hId) (lamE "ha" (pointsToE (bv 0) (v aId) (selE (mv hOldId) (v aId))))
    (lamE "hb" (pointsToE (bv 0) (v bId) (selE (mv hOldId) (v bId))))

/-- `SortPair`'s postconditions `swapped` and `kept`, conjoined:
    `(cellLt(old(h)[b], old(h)[a]) ==> swapped) && (!cellLt(old(h)[b], old(h)[a]) ==> kept)`. -/
abbrev sortedPairE : Core.Expression.Expr :=
  andE (impE condPairE swappedFragE) (impE (notE condPairE) keptFragE)

/-- **A formula evaluates to its denotation** where its free variables carry the annotations of
    the store's values, which the store binds. -/
theorem eval_dval {f : Core.Expression.Factory} {σ : Core.CoreStore}
    {e : Core.Expression.Expr}
    (hann : e.annotateFvars (Lambda.ValStore.ann (T := Core.CoreLParams) σ) = e)
    (hdef : Lambda.ValStore.Defines (T := Core.CoreLParams) σ f.model.tcInterp e)
    (ht : e.HasTypeA [] .bool) :
    Core.Expression.eval f σ e =
      some (Lambda.SemValue.ofBool f.model.tcInterp (dval f σ e ht)) := by
  show Lambda.LExpr.denoteEval f σ e = _
  rw [Lambda.LExpr.denoteEval_eq_ofBool_iff (T := Core.CoreLParams)]
  refine ⟨hdef, ?_⟩
  rw [hann]
  exact ⟨ht, rfl⟩

/-- **Establishing `keptFragE`.**  It denotes `true` at a store holding the heap `m` and, at
    `old h`, the heap `mo`, where `mo` allocates the addresses `ia` and `ib`, which differ, and
    `m` allocates exactly them, holding at each the cell `mo` holds there. -/
private theorem keptFrag_of {f : Core.Expression.Factory} {σ : Core.CoreStore}
    (hops : BoolOps f) (hsep : f.factory["Map.sepConj"]? = some Core.mapSepConjFunc.func)
    (hsplit : f.factory["Map.split"]? = some Core.mapSplitFunc.func)
    (hupd : f.factory["update"]? = some Core.mapUpdateFunc.func)
    (hpt : UserFn f "pointsTo" [(smId, heapTyAt tvK tvT), (sxId, tvK), (svId, cellTyAt tvK tvT)]
      pointsToBodyE)
    {m mo : Lambda.TyDenote f.model.tcInterp f.tyVarVal heapTy} {ia ib : Int}
    (hh : σ hId = some ⟨f.model.tcInterp, heapTy.substTyVars f.tyVarVal, m⟩)
    (ho : σ hOldId = some ⟨f.model.tcInterp, heapTy.substTyVars f.tyVarVal, mo⟩)
    (ha : σ aId = some (Lambda.SemValue.ofInt f.model.tcInterp ia))
    (hb : σ bId = some (Lambda.SemValue.ofInt f.model.tcInterp ib)) (hne : ia ≠ ib)
    (hmoa : selI f mo ia ≠ noneI f) (hmob : selI f mo ib ≠ noneI f)
    (h2a : selI f m ia = selI f mo ia) (h2b : selI f m ib = selI f mo ib)
    (hown2 : ∀ k, k ≠ ia → k ≠ ib → selI f m k = noneI f) :
    dval f σ keptFragE (Lambda.LExpr.typeCheck_to_HasTypeA rfl) = true := by
  letI := f.model.allInhabited
  unfold dval at *
  have hfh := fvarVal_eq hh
  have hfo := fvarVal_eq ho
  have hfa : Lambda.ValStore.fvarVal (T := Core.CoreLParams) f.model.tcInterp σ aId
      (intMono.substTyVars f.tyVarVal) = ia := fvarVal_eq ha
  have hfb : Lambda.ValStore.fvarVal (T := Core.CoreLParams) f.model.tcInterp σ bId
      (intMono.substTyVars f.tyVarVal) = ib := fvarVal_eq hb
  obtain ⟨ma, mb, hsab, hma, hoa, hmb, hob⟩ := split_two hupd hsplit hne hown2
  refine Eq.mpr (Lambda.denote_true_iff_of_Denotes (by
    repeat (any_goals (first
      | exact Lambda.LExpr.typeCheck_to_HasTypeA rfl
      | apply Lambda.Denotes.abs_denote
      | denotes_step)))) ?_
  refine (Core.mapSepConj_iff_split f.model hsep hops.and (intS f) (cellTy.substTyVars f.tyVarVal) _
    _ _
    _).mpr ⟨ma, mb, by rw [hfh]; exact hsab, ?_, ?_⟩
  · refine Eq.mpr (Lambda.denote_true_iff_of_Denotes (by denotes)) ?_
    rw [hfa, hfo]
    exact (pointsTo_iff hops hpt ma ia _).mpr ⟨hmoa, hma.trans h2a, hoa⟩
  · refine Eq.mpr (Lambda.denote_true_iff_of_Denotes (by denotes)) ?_
    rw [hfb, hfo]
    exact (pointsTo_iff hops hpt mb ib _).mpr ⟨hmob, hmb.trans h2b, hob⟩

unseal Lambda.LExpr.freeVars in
/-- The free variables of `keptFragE` carry the annotations of a store holding heaps at `h` and
    `old h` and integers at `a` and `b`, which it binds. -/
private theorem keptFrag_wf {f : Core.Expression.Factory} {σ : Core.CoreStore}
    {m mo : Lambda.TyDenote f.model.tcInterp f.tyVarVal heapTy} {ia ib : Int}
    (hh : σ hId = some ⟨f.model.tcInterp, heapTy.substTyVars f.tyVarVal, m⟩)
    (ho : σ hOldId = some ⟨f.model.tcInterp, heapTy.substTyVars f.tyVarVal, mo⟩)
    (ha : σ aId = some (Lambda.SemValue.ofInt f.model.tcInterp ia))
    (hb : σ bId = some (Lambda.SemValue.ofInt f.model.tcInterp ib)) :
    keptFragE.annotateFvars (Lambda.ValStore.ann (T := Core.CoreLParams) σ) = keptFragE ∧
      Lambda.ValStore.Defines (T := Core.CoreLParams) σ f.model.tcInterp keptFragE := by
  have hah := ann_eq (τ := heapTy) rfl hh
  have hao := ann_eq (τ := heapTy) rfl ho
  have haa := ann_eq (τ := intMono) rfl ha
  have hab' := ann_eq (τ := intMono) rfl hb
  refine ⟨Lambda.LExpr.annotateFvars_eq_self _ fun x ty hx => ?_, fun x hx => ?_⟩
  · rw [show keptFragE.freeVars = [(hId, some heapTy), (aId, some intMono),
      (hOldId, some heapTy), (aId, some intMono), (bId, some intMono), (hOldId, some heapTy),
      (bId, some intMono)] from rfl] at hx
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx
    rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ <;>
      first | exact ⟨_, rfl, hah⟩ | exact ⟨_, rfl, hao⟩ | exact ⟨_, rfl, haa⟩ |
        exact ⟨_, rfl, hab'⟩
  · rw [show Lambda.LExpr.LExpr.getVars keptFragE = [hId, aId, hOldId, aId, bId, hOldId, bId]
      from by simp [dataTy, cellTy, heapTy, noneE, mv, bv, selEAt, selE, sepConjE, lamE, pointsToE, keptFragE]] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact ⟨_, hh, rfl⟩ | exact ⟨_, ho, rfl⟩ | exact ⟨_, ha, rfl⟩ |
        exact ⟨_, hb, rfl⟩

unseal Lambda.LExpr.freeVars in
/-- The free variables of `swappedFragE` carry the annotations of a store holding heaps at `h`
    and `old h` and integers at `a` and `b`, which it binds. -/
private theorem swappedFrag_wf {f : Core.Expression.Factory} {σ : Core.CoreStore}
    {m mo : Lambda.TyDenote f.model.tcInterp f.tyVarVal heapTy} {ia ib : Int}
    (hh : σ hId = some ⟨f.model.tcInterp, heapTy.substTyVars f.tyVarVal, m⟩)
    (ho : σ hOldId = some ⟨f.model.tcInterp, heapTy.substTyVars f.tyVarVal, mo⟩)
    (ha : σ aId = some (Lambda.SemValue.ofInt f.model.tcInterp ia))
    (hb : σ bId = some (Lambda.SemValue.ofInt f.model.tcInterp ib)) :
    swappedFragE.annotateFvars (Lambda.ValStore.ann (T := Core.CoreLParams) σ) = swappedFragE ∧
      Lambda.ValStore.Defines (T := Core.CoreLParams) σ f.model.tcInterp swappedFragE := by
  have hah := ann_eq (τ := heapTy) rfl hh
  have hao := ann_eq (τ := heapTy) rfl ho
  have haa := ann_eq (τ := intMono) rfl ha
  have hab' := ann_eq (τ := intMono) rfl hb
  refine ⟨Lambda.LExpr.annotateFvars_eq_self _ fun x ty hx => ?_, fun x hx => ?_⟩
  · rw [show swappedFragE.freeVars = [(hId, some heapTy), (aId, some intMono),
      (hOldId, some heapTy), (bId, some intMono), (bId, some intMono), (hOldId, some heapTy),
      (aId, some intMono)] from rfl] at hx
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx
    rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ <;>
      first | exact ⟨_, rfl, hah⟩ | exact ⟨_, rfl, hao⟩ | exact ⟨_, rfl, haa⟩ |
        exact ⟨_, rfl, hab'⟩
  · rw [show Lambda.LExpr.LExpr.getVars swappedFragE = [hId, aId, hOldId, bId, bId, hOldId, aId]
      from by simp [dataTy, cellTy, heapTy, noneE, mv, bv, selEAt, selE, sepConjE, lamE, pointsToE, swappedFragE]] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact ⟨_, hh, rfl⟩ | exact ⟨_, ho, rfl⟩ | exact ⟨_, ha, rfl⟩ |
        exact ⟨_, hb, rfl⟩

/-- `cellLt(old(h)[b], old(h)[a])` evaluates to the model's `cellLt` of the entry cells. -/
theorem eval_condPair {f : Core.Expression.Factory} {σ : Core.CoreStore}
    {mo : Lambda.TyDenote f.model.tcInterp f.tyVarVal heapTy} {ia ib : Int}
    (ho : σ hOldId = some ⟨f.model.tcInterp, heapTy.substTyVars f.tyVarVal, mo⟩)
    (ha : σ aId = some (Lambda.SemValue.ofInt f.model.tcInterp ia))
    (hb : σ bId = some (Lambda.SemValue.ofInt f.model.tcInterp ib)) :
    Core.Expression.eval f σ condPairE = some (Lambda.SemValue.ofBool f.model.tcInterp
      (cellLtI f (selI f mo ib) (selI f mo ia))) :=
  Core.eval_app2_op "cellLt" (c := .bool) rfl rfl rfl
    (Core.eval_select (V := cellTy) rfl rfl (Core.eval_fvar _ ho rfl) (Core.eval_fvar_int _ hb))
    (Core.eval_select (V := cellTy) rfl rfl (Core.eval_fvar _ ho rfl) (Core.eval_fvar_int _ ha)) rfl

/-- **Establishing `sortedPair` by evaluation**: at a store holding the final heap `m`, the
    entry heap `mo` at `old h`, and the addresses, `sortedPair` evaluates to `true` when `m`
    holds the entry cells swapped where they are out of order, and where they were otherwise. -/
theorem eval_sortedPair {f : Core.Expression.Factory} {σ : Core.CoreStore}
    (hops : BoolOps f) (hsep : f.factory["Map.sepConj"]? = some Core.mapSepConjFunc.func)
    (hsplit : f.factory["Map.split"]? = some Core.mapSplitFunc.func)
    (hupd : f.factory["update"]? = some Core.mapUpdateFunc.func)
    (hpt : UserFn f "pointsTo" [(smId, heapTyAt tvK tvT), (sxId, tvK), (svId, cellTyAt tvK tvT)]
      pointsToBodyE)
    {m mo : Lambda.TyDenote f.model.tcInterp f.tyVarVal heapTy} {ia ib : Int}
    (hh : σ hId = some ⟨f.model.tcInterp, heapTy.substTyVars f.tyVarVal, m⟩)
    (ho : σ hOldId = some ⟨f.model.tcInterp, heapTy.substTyVars f.tyVarVal, mo⟩)
    (ha : σ aId = some (Lambda.SemValue.ofInt f.model.tcInterp ia))
    (hb : σ bId = some (Lambda.SemValue.ofInt f.model.tcInterp ib)) (hne : ia ≠ ib)
    (hmoa : selI f mo ia ≠ noneI f) (hmob : selI f mo ib ≠ noneI f)
    (hown2 : ∀ k, k ≠ ia → k ≠ ib → selI f m k = noneI f)
    (hsw : cellLtI f (selI f mo ib) (selI f mo ia) = true →
      selI f m ia = selI f mo ib ∧ selI f m ib = selI f mo ia)
    (hkp : cellLtI f (selI f mo ib) (selI f mo ia) = false →
      selI f m ia = selI f mo ia ∧ selI f m ib = selI f mo ib) :
    Core.Expression.eval f σ sortedPairE = some (HasBool.ttVal f) := by
  obtain ⟨hsann, hsdef⟩ := swappedFrag_wf hh ho ha hb
  obtain ⟨hkann, hkdef⟩ := keptFrag_wf hh ho ha hb
  have hc := eval_condPair (f := f) ho ha hb
  have hs := eval_dval hsann hsdef (Lambda.LExpr.typeCheck_to_HasTypeA rfl)
  have hk := eval_dval hkann hkdef (Lambda.LExpr.typeCheck_to_HasTypeA rfl)
  have hnc := Core.eval_app1_op "Bool.Not" (m := Core.valueLoc) (m' := Core.valueLoc)
    (a := .bool) (c := .bool) rfl rfl hc (hops.not (cellLtI f (selI f mo ib) (selI f mo ia)))
  have h₁ := Core.eval_app2_op "Bool.Implies" (m := Core.valueLoc) (m' := Core.valueLoc)
    (m'' := Core.valueLoc) (a := .bool) (b := .bool) (c := .bool) rfl rfl rfl hc hs
    (hops.imp _ _)
  have h₂ := Core.eval_app2_op "Bool.Implies" (m := Core.valueLoc) (m' := Core.valueLoc)
    (m'' := Core.valueLoc) (a := .bool) (b := .bool) (c := .bool) rfl rfl rfl hnc hk
    (hops.imp _ _)
  have h₃ := Core.eval_app2_op "Bool.And" (m := Core.valueLoc) (m' := Core.valueLoc)
    (m'' := Core.valueLoc) (a := .bool) (b := .bool) (c := .bool) rfl rfl rfl h₁ h₂
    (hops.and _ _)
  refine h₃.trans ?_
  cases hlt : cellLtI f (selI f mo ib) (selI f mo ia)
  · obtain ⟨h2a, h2b⟩ := hkp hlt
    rw [keptFrag_of hops hsep hsplit hupd hpt hh ho ha hb hne hmoa hmob h2a h2b hown2]
    simp only [Bool.not_false, Bool.true_or, Bool.not_true, Bool.false_or, Bool.and_self]
    rfl
  · obtain ⟨h2a, h2b⟩ := hsw hlt
    rw [swappedFrag_of hops hsep hsplit hupd hpt hh ho ha hb hne hmoa hmob h2a h2b hown2]
    simp only [Bool.not_true, Bool.false_or, Bool.not_false, Bool.true_or, Bool.and_self]
    rfl

/-! ## Helpers shared by the tests

Definitions and lemmas that several of the `Separation*.lean` tests use, independent of their
programs: the heap of `Option (Cell int string)` cells (`strHeap`) and facts about cells and
maps of it, the variables `y`, `p`, `k` and `c`, readings of evaluated conditions and
integers, the expressions reading the node of a `Cell int Node` cell, and the tables
procedures see. -/

section Shared

open Core.Logic.SeparationUsingMapHeapPrelude (xId cellHeap)
open Strata.Util (Heap)

/-- The heap of the programs storing strings: the prelude's maps from integer addresses to
    `Option (Cell int string)`, a cell holding `None()` being unallocated. -/
noncomputable abbrev strHeap : HeapKind := cellHeap AddrKind.int dataTy rfl

/-- The heap of the programs storing nodes: the prelude's maps from integer addresses to
    `Option (Cell int Node)`, a cell holding `None()` being unallocated. -/
noncomputable abbrev nodeHeap : HeapKind := cellHeap AddrKind.int nodeTy rfl

/-- Declarations that are all procedures add no function to a table. -/
theorem foldl_addToRuntimeFactory_procs (ds : List Core.Decl)
    (F : Lambda.Factory Core.CoreLParams) (hds : ds.all (·.kind == .proc)) :
    ds.foldl Core.Decl.addToRuntimeFactory F = F := by
  induction ds generalizing F with
  | nil => rfl
  | cons d ds ih =>
    rw [List.all_cons, Bool.and_eq_true] at hds
    cases d <;> first | exact ih _ hds.2 | simp [Core.Decl.kind] at hds

/-- The Boolean connectives of a runtime factory over the table a procedure sees. -/
theorem boolOps_before {p : Core.Program} {n : String} {f : Core.Expression.Factory}
    (hF : f.factory = p.factoryBeforeProcedure n) : BoolOps f :=
  ⟨Core.boolAnd_opInterp_of_lookup f.model
      (hF ▸ Core.Program.factoryBeforeProcedure_getElem?_of_core _ _ Core.coreFactory_boolAnd),
    Core.boolImplies_opInterp_of_lookup f.model
      (hF ▸ Core.Program.factoryBeforeProcedure_getElem?_of_core _ _ Core.coreFactory_boolImplies),
    Core.boolNot_opInterp_of_lookup f.model
      (hF ▸ Core.Program.factoryBeforeProcedure_getElem?_of_core _ _ Core.coreFactory_boolNot)⟩

/-- The table a procedure sees has the functions a heap command needs. -/
theorem heapFactory_before (p : Core.Program) (n : String) :
    HeapFactory (p.factoryBeforeProcedure n) :=
  ⟨Core.Program.factoryBeforeProcedure_getElem?_of_core _ _ Core.coreFactory_update,
    Core.Program.factoryBeforeProcedure_getElem?_of_core _ _ Core.coreFactory_boolNot⟩

/-- The value `y` of a cell under the runtime factory `f`. -/
noncomputable abbrev cellVal (f : Core.Expression.Factory)
    (y : Lambda.SortDenote f.model.tcInterp (strHeap.sort f)) : Core.Expression.Val :=
  ⟨f.model.tcInterp, strHeap.sort f, y⟩

/-- The map `m` from addresses to cells under the runtime factory `f`. -/
noncomputable abbrev heapVal (f : Core.Expression.Factory)
    (m : Lambda.SortDenote f.model.tcInterp (strHeap.keySort f) →
      Lambda.SortDenote f.model.tcInterp (strHeap.sort f)) : Core.Expression.Val :=
  Core.keyMapVal f (intS f) (strHeap.sort f) m

/-- The sort of the heap under the runtime factory `f`. -/
noncomputable abbrev heapSort (f : Core.Expression.Factory) : Lambda.LSort :=
  .tcons "Map" [.int, strHeap.sort f]

/-- The cell type, as a declaration gives it. -/
abbrev cellLTy : Lambda.LTy := .forAll [] cellTy

/-- The arguments of `call MapHeap.Load(a, h, out x)`. -/
abbrev loadArgs (a x : Core.Expression.Ident) : List (CallArg Core.Expression) :=
  SeparationUsingMapHeapPrelude.loadArgs .int dataTy a x

/-- The arguments of `call MapHeap.Store(a, w, inout h)`. -/
abbrev storeArgs (a w : Core.Expression.Ident) : List (CallArg Core.Expression) :=
  SeparationUsingMapHeapPrelude.storeArgs .int dataTy a w

/-- `y`. -/
@[expose] def yId : Core.Expression.Ident := ⟨"y", ()⟩

/-- The heap holding `ca` at `ia` and `cb` at `ib`, and nothing else. -/
@[expose] def two (ia : Int) (ca : Lambda.SemValue) (ib : Int) (cb : Lambda.SemValue) :
    Heap Int Lambda.SemValue :=
  fun k => if k = ia then some ca else if k = ib then some cb else none

/-- Writing the first cell of `two`. -/
theorem two_write_left (ia ib : Int) (ca cb c : Lambda.SemValue) :
    (two ia ca ib cb).write ia (some c) = two ia c ib cb := by
  funext k
  simp only [Heap.write, two]
  grind

/-- Writing the second cell of `two`, when the cells are distinct. -/
theorem two_write_right {ia ib : Int} (hab : ia ≠ ib) (ca cb c : Lambda.SemValue) :
    (two ia ca ib cb).write ib (some c) = two ia ca ib c := by
  funext k
  simp only [Heap.write, two]
  grind

/-- A cell-typed value of the runtime factory is a cell. -/
theorem cell_of_valueOfTy {f : Core.Expression.Factory} {u : Core.Expression.Val}
    (h : HasVal.valueOfTy (P := Core.Expression) f u cellLTy) : ∃ y, u = cellVal f y := by
  obtain ⟨htc, hty⟩ := h
  obtain ⟨tc, s, y⟩ := u
  obtain rfl : s = strHeap.sort f :=
    Lambda.LSort.toMonoTy_injective (t := strHeap.sort f) (Option.some.inj hty).symm
  simp only at htc
  subst htc
  exact ⟨y, rfl⟩

/-- `c` is the value of an allocated cell under the runtime factory of `ρ`. -/
abbrev AllocVal (ρ : Env Core.Expression) (c : Lambda.SemValue) : Prop :=
  ∃ y, c = cellVal ρ.factory y ∧ y ≠ strHeap.unalloc ρ.factory

/-- A cell a heap held at a variable allocates holds the value of an allocated cell. -/
theorem allocVal_of_heapAt {ρ : Env Core.Expression} {x : Core.Expression.Ident}
    {H : Heap Int Lambda.SemValue} (hH : HeapAt strHeap x ρ H) {k : Int} {c : Lambda.SemValue}
    (hk : H k = some c) : AllocVal ρ c := by
  obtain ⟨m, -, rfl⟩ := hH
  unfold heapOf cellOf at hk
  split at hk
  · cases hk
  · next hne => exact ⟨_, (Option.some.inj hk).symm, hne⟩

/-- Storing the value of an allocated cell allocates it. -/
theorem cellOf_alloc {ρ : Env Core.Expression} {c : Lambda.SemValue}
    (hc : AllocVal ρ c) {b : Lambda.SortDenote ρ.factory.model.tcInterp (strHeap.sort ρ.factory)}
    (hb : cellVal ρ.factory b = c) : cellOf (strHeap.unalloc ρ.factory) b = some c := by
  obtain ⟨y, rfl, hy⟩ := hc
  obtain rfl : b = y := eq_of_heq (Lambda.SemValue.mk.inj hb).2.2
  unfold cellOf
  simp [hy]

/-- `x` holds `c`. -/
abbrev XIs (c : Lambda.SemValue) (ρ : Env Core.Expression) : Prop :=
  ρ.store xId = some c

/-- `y` holds `c`. -/
abbrev YIs (c : Lambda.SemValue) (ρ : Env Core.Expression) : Prop :=
  ρ.store yId = some c

/-- The read `ρ.store a = some (intOf ρ.factory ia)` fixes the address. -/
theorem addr_eq {ρ : Env Core.Expression} {a : Core.Expression.Ident} {i j : Int}
    (hi : ρ.store a = some (intOf ρ.factory i)) (hj : ρ.store a = some (intOf ρ.factory j)) :
    i = j :=
  Lambda.SemValue.ofInt_injective (Option.some.inj (hi.symm.trans hj))

/-- A value other than the unallocated one makes an allocated cell. -/
theorem cellOf_of_ne {tc : Lambda.TyConstrInterp} {S : Lambda.LSort}
    {d x : Lambda.SortDenote tc S} (hx : x ≠ d) : cellOf d x = some ⟨tc, S, x⟩ := by
  unfold cellOf
  simp [hx]

/-- The heap of a map allocating exactly `ia` and `ib` is `two` of its two cells. -/
theorem heapOf_two {f : Core.Expression.Factory} {ia ib : Int}
    {hab : Lambda.TyDenote f.model.tcInterp f.tyVarVal heapTy}
    (hna : selI f hab ia ≠ noneI f) (hnb : selI f hab ib ≠ noneI f)
    (hown : ∀ k, k ≠ ia → k ≠ ib → selI f hab k = noneI f) :
    heapOf f.model (strHeap.keySort f) (strHeap.sort f) (strHeap.key f) (strHeap.unalloc f) hab =
      two ia (cellVal f (selI f hab ia)) ib (cellVal f (selI f hab ib)) := by
  funext k
  unfold heapOf two
  by_cases hka : k = ia
  · subst hka; simp only [↓reduceIte]; exact cellOf_of_ne hna
  · by_cases hkb : k = ib
    · subst hkb; simp only [hka, ↓reduceIte]; exact cellOf_of_ne hnb
    · simp only [hka, hkb, ↓reduceIte]
      show cellOf _ (selI f hab k) = none
      rw [hown k hka hkb]
      unfold cellOf
      simp

/-- `withHeapMaps` reads a variable other than `h` and `old h` off the environment. -/
theorem withHeapMaps_other {κ : HeapKind} {ρ : Env Core.Expression}
    {m m₀ : Lambda.SortDenote ρ.factory.model.tcInterp (κ.keySort ρ.factory) →
      Lambda.SortDenote ρ.factory.model.tcInterp (κ.sort ρ.factory)}
    {k : Core.Expression.Ident} (hh : k ≠ hId) (ho : k ≠ hOldId) :
    (withHeapMaps κ hId ρ m m₀).store k = ρ.store k :=
  withHeapMaps_store_of_ne hh (by simpa [hOldId, hId] using ho)

/-- `withHeapMaps` puts the map `m` at `h`. -/
theorem withHeapMaps_h {ρ : Env Core.Expression}
    {m m₀ : Lambda.SortDenote ρ.factory.model.tcInterp (strHeap.keySort ρ.factory) →
      Lambda.SortDenote ρ.factory.model.tcInterp (strHeap.sort ρ.factory)} :
    (withHeapMaps strHeap hId ρ m m₀).store hId = some (heapVal ρ.factory m) :=
  withHeapMaps_store_self

/-- `withHeapMaps` puts the map `m₀` at `old h`. -/
theorem withHeapMaps_old {ρ : Env Core.Expression}
    {m m₀ : Lambda.SortDenote ρ.factory.model.tcInterp (strHeap.keySort ρ.factory) →
      Lambda.SortDenote ρ.factory.model.tcInterp (strHeap.sort ρ.factory)} :
    (withHeapMaps strHeap hId ρ m m₀).store hOldId = some (heapVal ρ.factory m₀) :=
  withHeapMaps_store_old (by simp [hId, Core.CoreIdent.mkOld, Core.CoreIdent.oldStr])

/-- The integer `w` holds under the runtime factory `f`, or `0`. -/
@[expose] noncomputable def intIn (f : Core.Expression.Factory) (w : Option Core.Expression.Val) :
    Int :=
  open Classical in if h : ∃ k, w = some (intOf f k) then h.choose else 0

/-- `intIn` reads the integer a value is. -/
theorem intIn_eq {f : Core.Expression.Factory} {w : Option Core.Expression.Val} {k : Int}
    (h : w = some (intOf f k)) : intIn f w = k := by
  have hex : ∃ k, w = some (intOf f k) := ⟨k, h⟩
  unfold intIn
  split
  · next h' =>
    exact Lambda.SemValue.ofInt_injective (Option.some.inj (h'.choose_spec.symm.trans h))
  · next h' => exact absurd hex h'

/-- A write to `z` leaves every other variable alone. -/
theorem keep {σ σ' : Core.CoreStore} {z w : Core.Expression.Ident}
    (hrest : ∀ y, z ≠ y → σ' y = σ y)
    (hne : z ≠ w := by first | decide | simp [xId, yId, hId, hOldId, Core.CoreIdent.mkOld,
      Core.CoreIdent.oldStr]) : σ' w = σ w :=
  hrest w hne

/-- A condition that evaluates to the Boolean `b` and to `true` has `b = true`. -/
theorem of_eval_tt {f : Core.Expression.Factory} {σ : Core.CoreStore}
    {e : Core.Expression.Expr} {b : Bool}
    (h₁ : Core.Expression.eval f σ e = some (Lambda.SemValue.ofBool f.model.tcInterp b))
    (h₂ : Core.Expression.eval f σ e = some (HasBool.ttVal f)) : b = true := by
  cases b
  · exact absurd (Option.some.inj (h₁.symm.trans h₂)).symm (HasBool.ttVal_ne_ffVal f)
  · rfl

/-- A condition that evaluates to the Boolean `b` and to `false` has `b = false`. -/
theorem of_eval_ff {f : Core.Expression.Factory} {σ : Core.CoreStore}
    {e : Core.Expression.Expr} {b : Bool}
    (h₁ : Core.Expression.eval f σ e = some (Lambda.SemValue.ofBool f.model.tcInterp b))
    (h₂ : Core.Expression.eval f σ e = some (HasBool.ffVal f)) : b = false := by
  cases b
  · rfl
  · exact absurd (Option.some.inj (h₁.symm.trans h₂)) (HasBool.ttVal_ne_ffVal f)

/-- The variable `x` holds an integer-typed value. -/
abbrev Typed (x : Core.Expression.Ident) (ρ : Env Core.Expression) : Prop :=
  ∃ u, ρ.store x = some u ∧ HasVal.valueOfTy (P := Core.Expression) ρ.factory u intLTy

/-- `p`. -/
@[expose] def pId : Core.Expression.Ident := ⟨"p", ()⟩

/-- `k`. -/
@[expose] def kId : Core.Expression.Ident := ⟨"k", ()⟩

/-- `c`. -/
@[expose] def cId : Core.Expression.Ident := ⟨"c", ()⟩

/-- The variable `c`, annotated with its type. -/
abbrev cv : Core.Expression.Expr := .read Core.valueLoc cId (some ocTy)

/-- `Option..val(e)`. -/
abbrev valE (e : Core.Expression.Expr) : Core.Expression.Expr :=
  .app Core.valueLoc (.op Core.valueLoc ⟨"Option..val", ()⟩ (some (.arrow ocTy cellNTy))) e

/-- `Cell..data(e)`. -/
abbrev cdataE (e : Core.Expression.Expr) : Core.Expression.Expr :=
  .app Core.valueLoc (.op Core.valueLoc ⟨"Cell..data", ()⟩ (some (.arrow cellNTy nodeTy))) e

/-- The node of `c`: `Cell..data(Option..val(c))`. -/
abbrev nodeOfC : Core.Expression.Expr := cdataE (valE cv)

/-- A function a factory finds is the one `get!` reads. -/
theorem lookup_get! {F : Lambda.Factory Core.CoreLParams} {n : String}
    (hs : (F[n]?).isSome = true) : F[n]? = some (F[n]?).get! := by
  cases h : F[n]? with
  | none => rw [h] at hs; cases hs
  | some _ => rfl

end Shared

end Strata.SeparationUtils

end -- public section
