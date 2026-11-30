/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Logic.SeparationTotal
public import Strata.Languages.Core.Logic.SeparationUsingMapHeapProps
public import Strata.Languages.Core.FactoryOpsEvalProps.MapEvalProps
public import Strata.Languages.Core.FactoryOpsEvalProps.IntEvalProps
public import Strata.Languages.Core.FactoryOpsEvalProps.BoolEvalProps
import all Strata.DL.Lambda.Denote.LExprDenoteCompute
import all Strata.DL.Lambda.Denote.LExprDenote
import all Strata.DL.Lambda.FactoryProps
import all Strata.Languages.Core.AggregateTypesFactory
import all Strata.DL.Lambda.IntBoolFactory

/-! # Separation logic for a heap held in a Core map variable

A Core program keeps a heap in a variable `h` of type `Map K V`, for a ground type `K` of
addresses and a ground type `V` of cell values one of which, `u`, means "unallocated" (a
`HeapKind`): for example `Map int int` with `0`, or `Map int (Option Cell)` with `None()` for a
datatype `Option`. An `AddrKind` reads the addresses, the values of `K` in each model, as the
values of a Lean type `A` (`AddrKind.int` reads `int` as `Int`), so that heap fragments are
`Heap A`, whatever the runtime factory. The heap's cells are what `select` reads off the map,
those holding `u` being unallocated (`heapOf`), and `HeapAt κ h` is the `HeapReading` of
`Core.Logic.Separation` for such a variable.

Core reads and writes of a map never fail, so the commands that touch the heap are guarded:
a load `assert h[e] != u; x := h[e]` (`SeparationTotal.Triple.load_init`,
`SeparationTotal.Triple.load_set`) and a store `assert h[e] != u; h := h[e := v]`
(`SeparationTotal.Triple.store`), where `h[e] != u` says that the cell is allocated, and the
precondition owns it. The assertion is then valid, and the command touches only the owned
fragment: each is a local action (`SeparationTotal.Triple.of_local`), under total
correctness.

A contract states a separating conjunction with the functions `Map.split` and `Map.sepConj`
of `Core.Factory` (`Core.Logic.SeparationUsingMapHeap`), and a separating implication with
`Map.sepImp`. `mapSplit_opInterp`, `mapSepConj_opInterp` and `mapSepImp_opInterp` relate them to
`Strata.Logic.Separation.HeapSplit`, in every model of a factory resolving them to Core's
functions.

## Contents

- `AddrKind`, `HeapKind`, `cellOf`, `heapOf` and `HeapAt`;
- the heap shapes `heapVar`, `heapRead`, `heapWrite`, `allocated`, the functions they need
  (`HeapFactory`), what a guarded command reads at an owned cell (`eval_owned_cell`), and the
  total-correctness rules `SeparationTotal.Triple.init_nondet`, `SeparationTotal.Triple.set`,
  `SeparationTotal.Triple.load_init`, `SeparationTotal.Triple.load_set` and
  `SeparationTotal.Triple.store`;
- `mapSplitCell_iff`, `mapSplit_opInterp`, `mapSepConj_opInterp` and `mapSepImp_opInterp`.
-/

public section

namespace Core.Logic.Separation

open Core Imperative Strata.Util

variable (π : String → Option Procedure)

/-! ## Heaps held in maps -/

/-- The addresses of a heap: the values of a ground type `K`, read in the model of each runtime
    factory as the values of a Lean type `A` (`key`, with inverse `addr`). -/
structure AddrKind where
  /-- The type of an address. -/
  K : Lambda.LMonoTy
  /-- The type of an address is ground. -/
  keyGround : K.IsGround
  /-- The addresses, as Lean values. -/
  A : Type
  /-- The value of the type `K` of an address, in the model of each runtime factory. -/
  key : (f : Expression.Factory) → A → Lambda.SortDenote f.model.tcInterp (K.substTyVars f.tyVarVal)
  /-- The address of a value of the type `K`, in the model of each runtime factory. -/
  addr : (f : Expression.Factory) →
    Lambda.SortDenote f.model.tcInterp (K.substTyVars f.tyVarVal) → A
  /-- `addr` undoes `key`. -/
  addr_key : ∀ f a, addr f (key f a) = a
  /-- `key` undoes `addr`. -/
  key_addr : ∀ f k, key f (addr f k) = k
  /-- Addresses have decidable equality. -/
  decEq : DecidableEq A

/-- Addresses have decidable equality. -/
instance (α : AddrKind) : DecidableEq α.A := α.decEq

/-- Integer addresses: the values of `int`, which every model reads as integers. -/
abbrev AddrKind.int : AddrKind where
  K := .int
  keyGround := rfl
  A := Int
  key _ a := a
  addr _ k := k
  addr_key _ _ := rfl
  key_addr _ _ := rfl
  decEq := inferInstance

/-- The sort of an address under the runtime factory `f`. -/
abbrev AddrKind.keySort (α : AddrKind) (f : Expression.Factory) : Lambda.LSort :=
  α.K.substTyVars f.tyVarVal

/-- The address `a`, as a value of the runtime factory `f`. -/
abbrev AddrKind.addrVal (α : AddrKind) (f : Expression.Factory) (a : α.A) : Expression.Val :=
  ⟨f.model.tcInterp, α.keySort f, α.key f a⟩

/-- Every value of the type of an address is one. -/
theorem AddrKind.key_surj (α : AddrKind) (f : Expression.Factory) :
    ∀ k, ∃ a, α.key f a = k :=
  fun k => ⟨α.addr f k, α.key_addr f k⟩

/-- Two addresses with the same value are the same. -/
theorem AddrKind.key_inj (α : AddrKind) (f : Expression.Factory) {a b : α.A}
    (h : α.key f a = α.key f b) : a = b := by
  rw [← α.addr_key f a, h, α.addr_key]

/-- A kind of heap a Core variable holds: a map from addresses of the kind `α` to values of the
    ground type `V`, in which a cell holding the value of `u` is unallocated. -/
structure HeapKind extends AddrKind where
  /-- The type of a cell's value. -/
  V : Lambda.LMonoTy
  /-- The type of a cell's value is ground. -/
  ground : V.IsGround
  /-- The value of an unallocated cell, as an expression. -/
  u : Expression.Expr
  /-- The value of an unallocated cell, in the model of each runtime factory. -/
  unalloc : (f : Expression.Factory) → Lambda.SortDenote f.model.tcInterp (V.substTyVars f.tyVarVal)
  /-- `u` evaluates to the value of an unallocated cell. -/
  eval_u : ∀ f σ, Expression.eval f σ u =
    some ⟨f.model.tcInterp, V.substTyVars f.tyVarVal, unalloc f⟩

/-- The sort of a cell's value under the runtime factory `f`. -/
abbrev HeapKind.sort (κ : HeapKind) (f : Expression.Factory) : Lambda.LSort :=
  κ.V.substTyVars f.tyVarVal

/-- The cell holding `x`, a value of the sort `S`: unallocated if `x` is `d`, else holding
    `x`. -/
@[expose] noncomputable def cellOf {tc : Lambda.TyConstrInterp} {S : Lambda.LSort}
    (d x : Lambda.SortDenote tc S) : Option Lambda.SemValue :=
  open Classical in if x = d then none else some ⟨tc, S, x⟩

/-- Two values give the same cell exactly when they are equal. -/
theorem cellOf_inj {tc : Lambda.TyConstrInterp} {S : Lambda.LSort}
    {d x y : Lambda.SortDenote tc S} : cellOf d x = cellOf d y ↔ x = y := by
  unfold cellOf
  by_cases hx : x = d <;> by_cases hy : y = d
  · simp only [hx, hy, ↓reduceIte]
  · subst hx; simp only [↓reduceIte, hy, reduceCtorEq, false_iff]; exact fun h => hy h.symm
  · subst hy; simp only [↓reduceIte, hx, reduceCtorEq]
  · simp only [hx, hy, ↓reduceIte, Option.some.injEq, Lambda.SemValue.mk.injEq, heq_eq_eq,
      true_and]

/-- The heap a map from keys of the sort `K` to values of the sort `S` holds, at the addresses
    `key` reads as keys, a cell holding `d` being unallocated: its cells, as `select` reads them
    in `model`. -/
@[expose] noncomputable def heapOf {factory : Lambda.Factory CoreLParams}
    (model : Lambda.Interp factory) (K S : Lambda.LSort) {A : Type}
    (key : A → Lambda.SortDenote model.tcInterp K) (d : Lambda.SortDenote model.tcInterp S)
    (m : Lambda.SortDenote model.tcInterp K → Lambda.SortDenote model.tcInterp S) :
    Heap A Lambda.SemValue :=
  fun a => cellOf d (selectInterp model K S m (key a))

/-- The variable `h` of the environment holds a map of the kind `κ` whose heap, in the runtime
    factory's model, is `H`. -/
@[expose] def HeapAt (κ : HeapKind) (h : Expression.Ident) (ρ : Imperative.Env Expression)
    (H : Heap κ.A Lambda.SemValue) : Prop :=
  ∃ mv, ρ.store h = some (keyMapVal ρ.factory (κ.keySort ρ.factory) (κ.sort ρ.factory) mv) ∧
    heapOf ρ.factory.model (κ.keySort ρ.factory) (κ.sort ρ.factory) (κ.key ρ.factory)
      (κ.unalloc ρ.factory) mv = H

/-! ## Heap commands -/

/-- The heap variable `h` of kind `κ`, annotated with its map type. -/
abbrev heapVar (m : ExpressionMetadata) (κ : HeapKind) (h : Expression.Ident) :
    Expression.Expr :=
  .fvar m h (some (keyMapTy κ.K κ.V))

/-- The read `h[e]`. -/
abbrev heapRead (m : ExpressionMetadata) (κ : HeapKind) (h : Expression.Ident)
    (e : Expression.Expr) : Expression.Expr :=
  .app m (.app m (.op m ⟨"select", ()⟩ (some (keySelectTy κ.K κ.V))) (heapVar m κ h)) e

/-- The written map `h[e := v]`. -/
abbrev heapWrite (m : ExpressionMetadata) (κ : HeapKind) (h : Expression.Ident)
    (e v : Expression.Expr) : Expression.Expr :=
  .app m (.app m (.app m (.op m ⟨"update", ()⟩ (some (keyUpdateTy κ.K κ.V))) (heapVar m κ h)) e) v

/-- The guard `h[e] != u`: the cell `e` is allocated. -/
abbrev allocated (m : ExpressionMetadata) (κ : HeapKind) (h : Expression.Ident)
    (e : Expression.Expr) : Expression.Expr :=
  .app m (.op m ⟨"Bool.Not", ()⟩ (some (.arrow .bool .bool))) (.eq m (heapRead m κ h e) κ.u)

/-- The functions a heap command needs: Core's `update` and `Bool.Not`. -/
structure HeapFactory (factory : Lambda.Factory CoreLParams) : Prop where
  /-- `update` is Core's built-in function, so its axioms hold in every model. -/
  update : factory["update"]? = some mapUpdateFunc.func
  /-- `Bool.Not` is Core's built-in negation. -/
  boolNot : factory["Bool.Not"]? = some (Lambda.boolNotFunc (T := CoreLParams)).func

/-- `Core.Factory` has the functions a heap command needs. -/
theorem HeapFactory.core : HeapFactory Core.Factory := ⟨coreFactory_update, coreFactory_boolNot⟩

/-- **Reading an owned cell.**  Where the heap held at `h` extends a fragment `H` allocating
    the cell `e` evaluates to, `h[e]` evaluates to what `H` holds there, a value of the cell
    sort, and the guard `h[e] != u` to `true`. -/
theorem eval_owned_cell {κ : HeapKind} {factory : Lambda.Factory CoreLParams}
    (hF : HeapFactory factory) {m : ExpressionMetadata} {h : Expression.Ident}
    {e : Expression.Expr} {ρ : Imperative.Env Expression} (hfac : ρ.factory.factory = factory)
    {mv : Lambda.SortDenote ρ.factory.model.tcInterp (κ.keySort ρ.factory) →
      Lambda.SortDenote ρ.factory.model.tcInterp (κ.sort ρ.factory)}
    (hh : ρ.store h = some (keyMapVal ρ.factory (κ.keySort ρ.factory) (κ.sort ρ.factory) mv))
    {H Hf : Heap κ.A Lambda.SemValue}
    (hsel : heapOf ρ.factory.model (κ.keySort ρ.factory) (κ.sort ρ.factory) (κ.key ρ.factory)
      (κ.unalloc ρ.factory) mv = Hf)
    (hext : Hf.Extends H) {a : κ.A}
    (ha : Expression.eval ρ.factory ρ.store e = some (κ.addrVal ρ.factory a))
    (hown : H a ≠ none) :
    Expression.eval ρ.factory ρ.store (heapRead m κ h e) = H a ∧
    (∃ y, H a = some ⟨ρ.factory.model.tcInterp, κ.sort ρ.factory, y⟩) ∧
    Expression.eval ρ.factory ρ.store (allocated m κ h e) =
      some (Imperative.HasBool.ttVal ρ.factory) := by
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hown
  have hcell := hext a x hx
  rw [← hsel] at hcell
  unfold heapOf cellOf at hcell
  split at hcell
  · cases hcell
  · next hne =>
    obtain rfl := Option.some.inj hcell
    have hrd := eval_select (m := m) (m' := m) (m'' := m) (e := heapVar m κ h) (k := e)
      κ.keyGround κ.ground (eval_fvar _ hh rfl) ha
    refine ⟨hrd.trans hx.symm, ⟨_, hx⟩, ?_⟩
    have heq := eval_eq_false (m := m) ρ.factory hrd (κ.eval_u ρ.factory ρ.store) rfl
      (fun hv => hne (eq_of_heq (Lambda.SemValue.mk.inj hv).2.2))
    exact eval_app1_op "Bool.Not" (c := .bool) rfl rfl heq
      (boolNot_opInterp_of_lookup _ (hfac ▸ hF.boolNot) _)

/-- **Declaration of a variable other than the heap**, under partial correctness: `var x : ty`
    changes no cell. Unlike `SeparationTotal.Triple.init_nondet`, it asks for no value of the
    type. -/
theorem Triple.init_nondet {params : InitEnvWFParams} {κ : HeapKind}
    {factory : Lambda.Factory CoreLParams} {h x : Expression.Ident} (hx : x ≠ h)
    {ty : Expression.Ty} {md : Imperative.MetaData Expression} {P Q : HAssn κ.A}
    (hpost : ∀ ρ H σ' v, P ρ H → Imperative.InitState Expression ρ.store x v σ' →
      HasVal.valueOfTy (P := Expression) ρ.factory v ty → Q { ρ with store := σ' } H) :
    Triple π params (HeapAt κ h) factory P [Statement.init x ty .nondet md] Q := by
  refine Triple.of_local π fun H Hf => Hoare.init_nondet π params _ _ _ _ _ ?_
  rintro ρ σ' v ⟨hfac, ⟨mv, hh, hsel⟩, hext, hp⟩ hinit hty
  have hinit' := hinit
  obtain ⟨_, _, hrest⟩ := hinit
  refine ⟨hfac, H, fun _ hk => hk, ⟨mv, (hrest h hx).trans hh, ?_⟩, hpost ρ H σ' v hp hinit' hty⟩
  rw [Heap.overwrite_self hext]; exact hsel

/-- **Assignment to a variable other than the heap**, under partial correctness: `x := e`
    changes no cell. Unlike `SeparationTotal.Triple.set`, it does not ask that `e` evaluate. -/
theorem Triple.set {params : InitEnvWFParams} {κ : HeapKind}
    {factory : Lambda.Factory CoreLParams} {h x : Expression.Ident} (hx : x ≠ h)
    {e : Expression.Expr} {md : Imperative.MetaData Expression} {P Q : HAssn κ.A}
    (hpost : ∀ ρ H σ' v, ρ.factory.factory = factory → P ρ H →
      Expression.eval ρ.factory ρ.store e = some v →
      Imperative.UpdateState Expression ρ.store x v σ' → Q { ρ with store := σ' } H) :
    Triple π params (HeapAt κ h) factory P [Statement.set x e md] Q := by
  refine Triple.of_local π fun H Hf => Hoare.set π params _ _ _ _ _ ?_
  rintro ρ σ' v ⟨hfac, ⟨mv, hh, hsel⟩, hext, hp⟩ hev hup
  have hup' := hup
  obtain ⟨_, _, hrest⟩ := hup
  refine ⟨hfac, H, fun _ hk => hk, ⟨mv, (hrest h hx).trans hh, ?_⟩,
    hpost ρ H σ' v hfac hp hev hup'⟩
  rw [Heap.overwrite_self hext]; exact hsel

end Core.Logic.Separation

/-! ## Guarded heap commands under total correctness -/

namespace Core.Logic.SeparationTotal

open Core Imperative Strata.Util
open Core.Logic.Separation hiding Triple LocalTriple
open Strata.Logic.Separation (HeapSplit star lift)

variable (π : String → Option Procedure)

/-- The precondition of a local action, at a heap `Hf` extending the owned fragment `H`. -/
private abbrev LocalPre (κ : HeapKind) (factory : Lambda.Factory CoreLParams)
    (h : Expression.Ident) (P : HAssn κ.A) (H Hf : Heap κ.A Lambda.SemValue)
    (ρ : Imperative.Env Expression) : Prop :=
  ρ.factory.factory = factory ∧ HeapAt κ h ρ Hf ∧ Hf.Extends H ∧ P ρ H

/-- The guard `assert h[e] != u` of a local action that owns the cell `e`: its condition holds,
    and it changes nothing. -/
private theorem assert_owned {params : InitEnvWFParams} {κ : HeapKind}
    {factory : Lambda.Factory CoreLParams} (hF : HeapFactory factory) {h : Expression.Ident}
    {m : ExpressionMetadata} {e : Expression.Expr} {label : String}
    {md : Imperative.MetaData Expression} {P : HAssn κ.A}
    (haddr : ∀ ρ H, P ρ H → ∃ a, Expression.eval ρ.factory ρ.store e =
      some (κ.addrVal ρ.factory a) ∧ H a ≠ none)
    (H Hf : Heap κ.A Lambda.SemValue) :
    HoareTotal.Triple π params (LocalPre κ factory h P H Hf)
      [Statement.assert label (allocated m κ h e) md] (LocalPre κ factory h P H Hf)
      (factory := factory) := by
  refine HoareTotal.assert_eval π params _ _ _ _ (fun _ hp => hp.1) ?_
  rintro ρ ⟨hfac, ⟨mv, hh, hsel⟩, hext, hp⟩
  obtain ⟨a, ha, hown⟩ := haddr ρ H hp
  exact (eval_owned_cell hF hfac hh hsel hext ha hown).2.2

/-- **Declaration of a variable other than the heap.**  `var x : ty` changes no cell. -/
theorem Triple.init_nondet {params : InitEnvWFParams} {κ : HeapKind}
    {factory : Lambda.Factory CoreLParams} {h x : Expression.Ident} (hx : x ≠ h)
    {ty : Expression.Ty} {md : Imperative.MetaData Expression} {P Q : HAssn κ.A}
    (hval : ∀ ρ H, P ρ H → ∃ v, HasVal.valueOfTy (P := Expression) ρ.factory v ty)
    (hpost : ∀ ρ H σ' v, P ρ H → Imperative.InitState Expression ρ.store x v σ' →
      HasVal.valueOfTy (P := Expression) ρ.factory v ty → Q { ρ with store := σ' } H) :
    Triple π params (HeapAt κ h) factory P [Statement.init x ty .nondet md] Q := by
  refine Triple.of_local π fun H Hf => HoareTotal.init_nondet π params _ _ _ _ _
    (fun ρ ⟨_, _, _, hp⟩ _ => hval ρ H hp) ?_
  rintro ρ σ' v ⟨hfac, ⟨mv, hh, hsel⟩, hext, hp⟩ hinit hty
  have hinit' := hinit
  obtain ⟨_, _, hrest⟩ := hinit
  refine ⟨hfac, H, fun _ hk => hk, ⟨mv, (hrest h hx).trans hh, ?_⟩, hpost ρ H σ' v hp hinit' hty⟩
  rw [Heap.overwrite_self hext]; exact hsel

/-- **Assignment to a variable other than the heap.**  `x := e` changes no cell. -/
theorem Triple.set {params : InitEnvWFParams} {κ : HeapKind}
    {factory : Lambda.Factory CoreLParams} {h x : Expression.Ident} (hx : x ≠ h)
    {e : Expression.Expr} {md : Imperative.MetaData Expression} {P Q : HAssn κ.A}
    (hval : ∀ ρ H, ρ.factory.factory = factory → P ρ H →
      ∃ v, Expression.eval ρ.factory ρ.store e = some v ∧
        HasVal.valueOfStoredTy (P := Expression) ρ.factory ρ.store x v)
    (hpost : ∀ ρ H σ' v, ρ.factory.factory = factory → P ρ H →
      Expression.eval ρ.factory ρ.store e = some v →
      Imperative.UpdateState Expression ρ.store x v σ' → Q { ρ with store := σ' } H) :
    Triple π params (HeapAt κ h) factory P [Statement.set x e md] Q := by
  refine Triple.of_local π fun H Hf => HoareTotal.set π params _ _ _ _ _
    (fun ρ ⟨hf, _, _, hp⟩ _ => hval ρ H hf hp) ?_
  rintro ρ σ' v ⟨hfac, ⟨mv, hh, hsel⟩, hext, hp⟩ hev hup
  have hup' := hup
  obtain ⟨_, _, hrest⟩ := hup
  refine ⟨hfac, H, fun _ hk => hk, ⟨mv, (hrest h hx).trans hh, ?_⟩,
    hpost ρ H σ' v hfac hp hev hup'⟩
  rw [Heap.overwrite_self hext]; exact hsel

/-- **Guarded load into a new variable.**  `assert h[e] != u; var x : V := h[e]` from an
    assertion that owns the cell `e`: `x` gets the value the owned fragment holds there. -/
theorem Triple.load_init {params : InitEnvWFParams} {κ : HeapKind}
    {factory : Lambda.Factory CoreLParams} (hF : HeapFactory factory) {h x : Expression.Ident}
    (hx : x ≠ h) {m : ExpressionMetadata} {e : Expression.Expr} {label : String}
    {md md' : Imperative.MetaData Expression} {P Q : HAssn κ.A}
    (haddr : ∀ ρ H, P ρ H → ∃ a, Expression.eval ρ.factory ρ.store e =
      some (κ.addrVal ρ.factory a) ∧ H a ≠ none)
    (hpost : ∀ ρ H a c σ', P ρ H →
      Expression.eval ρ.factory ρ.store e = some (κ.addrVal ρ.factory a) →
      H a = some c → Imperative.InitState Expression ρ.store x c σ' →
      Q { ρ with store := σ' } H) :
    Triple π params (HeapAt κ h) factory P
      [Statement.assert label (allocated m κ h e) md,
        Statement.init x (.forAll [] κ.V) (.det (heapRead m κ h e)) md'] Q := by
  refine Triple.of_local π fun H Hf => HoareTotal.seq (ss₁ := [_]) (ss₂ := [_]) π params
    (assert_owned π hF haddr H Hf) ?_ (by simp [Block.exitsCoveredByBlocks,
      Stmt.exitsCoveredByBlocks])
  refine HoareTotal.init π params _ _ _ _ _ _ (fun ρ ⟨hfac, ⟨mv, hh, hsel⟩, hext, hp⟩ _ => ?_) ?_
  · obtain ⟨a, ha, hown⟩ := haddr ρ H hp
    obtain ⟨hrd, ⟨y, hy⟩, -⟩ := eval_owned_cell (m := m) hF hfac hh hsel hext ha hown
    exact ⟨_, hrd.trans hy, valueOfTy_ground κ.ground y⟩
  · rintro ρ σ' v ⟨hfac, ⟨mv, hh, hsel⟩, hext, hp⟩ hev hinit
    obtain ⟨a, ha, hown⟩ := haddr ρ H hp
    rw [(eval_owned_cell (m := m) hF hfac hh hsel hext ha hown).1] at hev
    obtain ⟨_, _, hrest⟩ := hinit
    refine ⟨hfac, H, fun _ hk => hk, ⟨mv, (hrest h hx).trans hh, ?_⟩,
      hpost ρ H a v σ' hp ha hev ⟨‹_›, ‹_›, hrest⟩⟩
    rw [Heap.overwrite_self hext]; exact hsel

/-- **Guarded load into a variable.**  `assert h[e] != u; x := h[e]` from an assertion that
    owns the cell `e`, where `x` holds a value of the cell sort: `x` gets the value the owned
    fragment holds there. -/
theorem Triple.load_set {params : InitEnvWFParams} {κ : HeapKind}
    {factory : Lambda.Factory CoreLParams} (hF : HeapFactory factory) {h x : Expression.Ident}
    (hx : x ≠ h) {m : ExpressionMetadata} {e : Expression.Expr} {label : String}
    {md md' : Imperative.MetaData Expression} {P Q : HAssn κ.A}
    (haddr : ∀ ρ H, P ρ H → ∃ a, Expression.eval ρ.factory ρ.store e =
      some (κ.addrVal ρ.factory a) ∧ H a ≠ none)
    (hxval : ∀ ρ H, P ρ H → ∃ y, ρ.store x =
      some ⟨ρ.factory.model.tcInterp, κ.sort ρ.factory, y⟩)
    (hpost : ∀ ρ H a c σ', P ρ H →
      Expression.eval ρ.factory ρ.store e = some (κ.addrVal ρ.factory a) →
      H a = some c → Imperative.UpdateState Expression ρ.store x c σ' →
      Q { ρ with store := σ' } H) :
    Triple π params (HeapAt κ h) factory P
      [Statement.assert label (allocated m κ h e) md,
        Statement.set x (heapRead m κ h e) md'] Q := by
  refine Triple.of_local π fun H Hf => HoareTotal.seq (ss₁ := [_]) (ss₂ := [_]) π params
    (assert_owned π hF haddr H Hf) ?_ (by simp [Block.exitsCoveredByBlocks,
      Stmt.exitsCoveredByBlocks])
  refine HoareTotal.set π params _ _ _ _ _ (fun ρ ⟨hfac, ⟨mv, hh, hsel⟩, hext, hp⟩ _ => ?_) ?_
  · obtain ⟨a, ha, hown⟩ := haddr ρ H hp
    obtain ⟨y₀, hy₀⟩ := hxval ρ H hp
    obtain ⟨hrd, ⟨y, hy⟩, -⟩ := eval_owned_cell (m := m) hF hfac hh hsel hext ha hown
    exact ⟨_, hrd.trans hy, valueOfStoredTy_ground κ.ground hy₀ y⟩
  · rintro ρ σ' v ⟨hfac, ⟨mv, hh, hsel⟩, hext, hp⟩ hev hupd
    obtain ⟨a, ha, hown⟩ := haddr ρ H hp
    rw [(eval_owned_cell (m := m) hF hfac hh hsel hext ha hown).1] at hev
    obtain ⟨_, _, hrest⟩ := hupd
    refine ⟨hfac, H, fun _ hk => hk, ⟨mv, (hrest h hx).trans hh, ?_⟩,
      hpost ρ H a v σ' hp ha hev ⟨‹_›, ‹_›, hrest⟩⟩
    rw [Heap.overwrite_self hext]; exact hsel

/-- **Guarded store.**  `assert h[e] != u; h := h[e := v]` from an assertion that owns the
    cell `e`: the owned fragment holds the cell of the value of `v` there, which is unallocated
    if that value is `u`'s. -/
theorem Triple.store {params : InitEnvWFParams} {κ : HeapKind}
    {factory : Lambda.Factory CoreLParams} (hF : HeapFactory factory) {h : Expression.Ident}
    {m : ExpressionMetadata} {e v : Expression.Expr} {label : String}
    {md md' : Imperative.MetaData Expression} {P Q : HAssn κ.A}
    (haddr : ∀ ρ H, P ρ H → ∃ a, Expression.eval ρ.factory ρ.store e =
      some (κ.addrVal ρ.factory a) ∧ H a ≠ none)
    (hval : ∀ ρ H, P ρ H → ∃ b, Expression.eval ρ.factory ρ.store v =
      some ⟨ρ.factory.model.tcInterp, κ.sort ρ.factory, b⟩)
    (hpost : ∀ ρ H a b σ' w, P ρ H →
      Expression.eval ρ.factory ρ.store e = some (κ.addrVal ρ.factory a) →
      Expression.eval ρ.factory ρ.store v =
        some ⟨ρ.factory.model.tcInterp, κ.sort ρ.factory, b⟩ →
      Imperative.UpdateState Expression ρ.store h w σ' →
      Q { ρ with store := σ' } (H.write a (cellOf (κ.unalloc ρ.factory) b))) :
    Triple π params (HeapAt κ h) factory P
      [Statement.assert label (allocated m κ h e) md,
        Statement.set h (heapWrite m κ h e v) md'] Q := by
  refine Triple.of_local π fun H Hf => HoareTotal.seq (ss₁ := [_]) (ss₂ := [_]) π params
    (assert_owned π hF haddr H Hf) ?_ (by simp [Block.exitsCoveredByBlocks,
      Stmt.exitsCoveredByBlocks])
  refine HoareTotal.set π params _ _ _ _ _ (fun ρ ⟨_, ⟨mv, hh, _⟩, _, hp⟩ _ => ?_) ?_
  · obtain ⟨a, ha⟩ := (haddr ρ H hp).imp fun _ h => h.1
    obtain ⟨b, hb⟩ := hval ρ H hp
    exact ⟨_, eval_update κ.keyGround κ.ground (eval_fvar _ hh rfl) ha hb,
      valueOfStoredTy_ground (V := keyMapTy κ.K κ.V) (keyMapTy_isGround κ.keyGround κ.ground) hh
        _⟩
  · rintro ρ σ' w ⟨hfac, ⟨mv, hh, hsel⟩, hext, hp⟩ hev hupd
    obtain ⟨a, ha, hown⟩ := haddr ρ H hp
    obtain ⟨b, hb⟩ := hval ρ H hp
    rw [eval_update κ.keyGround κ.ground (eval_fvar _ hh rfl) ha hb] at hev
    cases hev
    have hupd' := hupd
    obtain ⟨_, hnew, _⟩ := hupd
    refine ⟨hfac, H.write a (cellOf (κ.unalloc ρ.factory) b), fun k hk => ?_,
      ⟨_, hnew, funext fun k => ?_⟩, hpost ρ H a b σ' _ hp ha hb hupd'⟩
    · unfold Heap.write
      rw [ite_eq_right (fun (hka : k = a) => absurd (hka ▸ hk) hown)]; exact hk
    · rw [Heap.overwrite_write hext hown, ← hsel]
      show cellOf _ (selectInterp _ _ _ _ _) = _
      classical
      rw [select_update _ (hfac ▸ hF.update)]
      unfold Heap.write heapOf
      by_cases hka : k = a
      · simp only [hka, ↓reduceIte]
      · have hkey : κ.key ρ.factory k ≠ κ.key ρ.factory a := fun h => hka (κ.key_inj _ h)
        simp only [hka, hkey, ↓reduceIte]

end Core.Logic.SeparationTotal

namespace Core.Logic.Separation

open Core Imperative Strata.Util
open Strata.Logic.Separation (HeapSplit)

/-! ## The separating conjunction as Core functions -/

/-- The axiom of `Map.split` accepts a cell exactly when it is allocated in at most one of `h1`
    and `h2`, and `h` holds what they hold together. -/
theorem mapSplitCell_iff {tc : Lambda.TyConstrInterp} {S : Lambda.LSort}
    (x x₁ x₂ d : Lambda.SortDenote tc S) :
    mapSplitCell x x₁ x₂ d = Bool.true ↔
      (cellOf d x₁ = none ∨ cellOf d x₂ = none) ∧ (cellOf d x₁).or (cellOf d x₂) = cellOf d x := by
  have hnone : ∀ y : Lambda.SortDenote tc S, cellOf d y = none ↔ y = d := fun y => by
    unfold cellOf; by_cases hy : y = d <;> simp [hy]
  unfold mapSplitCell
  by_cases h₁ : x₁ = d
  · rw [@decide_eq_true _ (Classical.propDecidable _) h₁, Bool.cond_true,
      Lambda.classical_decide_eq_true, (hnone x₁).mpr h₁, Option.none_or, cellOf_inj]
    simp only [true_or, true_and]
    exact ⟨Eq.symm, Eq.symm⟩
  · rw [@decide_eq_false _ (Classical.propDecidable _) h₁, Bool.cond_false]
    have hc₁ : cellOf d x₁ = some ⟨tc, S, x₁⟩ := by unfold cellOf; simp [h₁]
    by_cases h₂ : x₂ = d
    · rw [@decide_eq_true _ (Classical.propDecidable _) h₂, Bool.cond_true,
        Lambda.classical_decide_eq_true, (hnone x₂).mpr h₂, Option.or_none, cellOf_inj]
      simp only [or_true, true_and]
      exact ⟨Eq.symm, Eq.symm⟩
    · rw [@decide_eq_false _ (Classical.propDecidable _) h₂, Bool.cond_false]
      simp only [Bool.false_eq_true, hnone, h₁, h₂, or_self, false_and]

/-- **`Map.split` is the separating conjunction.**  In every model of a factory resolving
    `Map.split` to Core's function, `Map.split(m, m₁, m₂, d)` holds exactly when the heap
    `m` holds, at the addresses that `key` reads as every key, cells holding `d` being
    unallocated, splits into those `m₁` and `m₂` hold. -/
theorem mapSplit_opInterp {factory : Lambda.Factory CoreLParams}
    (model : Lambda.Interp factory)
    (hlookup : factory["Map.split"]? = some mapSplitFunc.func) (K S : Lambda.LSort) {A : Type}
    (key : A → Lambda.SortDenote model.tcInterp K) (hkey : ∀ k, ∃ a, key a = k)
    (m m₁ m₂ : Lambda.SortDenote model.tcInterp K → Lambda.SortDenote model.tcInterp S)
    (d : Lambda.SortDenote model.tcInterp S) :
    mapSplitInterp model K S m m₁ m₂ d = Bool.true ↔
      HeapSplit (heapOf model K S key d m) (heapOf model K S key d m₁)
        (heapOf model K S key d m₂) := by
  rw [mapSplit_iff_cells model hlookup, HeapSplit]
  simp only [mapSplitCell_iff]
  refine ⟨fun h => ⟨fun a => (h (key a)).1, funext fun a => (h (key a)).2⟩,
    fun ⟨hd, hj⟩ k => ?_⟩
  obtain ⟨a, rfl⟩ := hkey k
  exact ⟨hd a, congrFun hj a⟩

/-- **`Map.sepConj` is the separating conjunction of two predicates.**  In every model of a
    factory resolving `Map.sepConj`, `Map.split` and `Bool.And` to Core's functions,
    `Map.sepConj(m, P₁, P₂, d)` holds exactly when the heap `m` holds, at the addresses that
    `key` reads as every key, cells holding `d` being unallocated, splits into the heaps of
    maps satisfying `P₁` and `P₂`. -/
theorem mapSepConj_opInterp {factory : Lambda.Factory CoreLParams}
    (model : Lambda.Interp factory)
    (hsep : factory["Map.sepConj"]? = some mapSepConjFunc.func)
    (hsplit : factory["Map.split"]? = some mapSplitFunc.func)
    (hand : factory["Bool.And"]? = some (Lambda.boolAndFunc (T := CoreLParams)).func)
    (K S : Lambda.LSort) {A : Type} (key : A → Lambda.SortDenote model.tcInterp K)
    (hkey : ∀ k, ∃ a, key a = k)
    (m : Lambda.SortDenote model.tcInterp K → Lambda.SortDenote model.tcInterp S)
    (P₁ P₂ : (Lambda.SortDenote model.tcInterp K → Lambda.SortDenote model.tcInterp S) → Bool)
    (d : Lambda.SortDenote model.tcInterp S) :
    mapSepConjInterp model K S m P₁ P₂ d = Bool.true ↔
      ∃ m₁ m₂, HeapSplit (heapOf model K S key d m) (heapOf model K S key d m₁)
        (heapOf model K S key d m₂) ∧ P₁ m₁ = Bool.true ∧ P₂ m₂ = Bool.true := by
  rw [mapSepConj_iff_split model hsep (boolAnd_opInterp_of_lookup model hand)]
  simp only [mapSplit_opInterp model hsplit K S key hkey]

/-- **`Map.sepImp` is the separating implication of two predicates.**  In every model of a
    factory resolving `Map.sepImp`, `Map.split`, `Bool.And` and `Bool.Implies` to Core's
    functions, `Map.sepImp(m, P₁, P₂, d)` holds exactly when every map `m₂` whose heap, at the
    addresses that `key` reads as every key, cells holding `d` being unallocated, splits into
    those of `m` and of a map `m₁` satisfying `P₁` satisfies `P₂`.
    It quantifies over the model's maps, while the heap-level wand `PCM.Wand`, which the
    rules `SeparationTotal.Triple.ramify` and `PCM.star_wand_elim` use, quantifies over every
    `Heap A SemValue`, including heaps that no map of the type holds. The two agree for
    extensions that are heaps of maps, and can differ otherwise; a proof that uses a contract's
    `Map.sepImp` establishes `PCM.Wand` for its own predicates. -/
theorem mapSepImp_opInterp {factory : Lambda.Factory CoreLParams}
    (model : Lambda.Interp factory)
    (hwand : factory["Map.sepImp"]? = some mapSepImpFunc.func)
    (hsplit : factory["Map.split"]? = some mapSplitFunc.func)
    (hand : factory["Bool.And"]? = some (Lambda.boolAndFunc (T := CoreLParams)).func)
    (himp : factory["Bool.Implies"]? = some (Lambda.boolImpliesFunc (T := CoreLParams)).func)
    (K S : Lambda.LSort) {A : Type} (key : A → Lambda.SortDenote model.tcInterp K)
    (hkey : ∀ k, ∃ a, key a = k)
    (m : Lambda.SortDenote model.tcInterp K → Lambda.SortDenote model.tcInterp S)
    (P₁ P₂ : (Lambda.SortDenote model.tcInterp K → Lambda.SortDenote model.tcInterp S) → Bool)
    (d : Lambda.SortDenote model.tcInterp S) :
    mapSepImpInterp model K S m P₁ P₂ d = Bool.true ↔
      ∀ m₁ m₂, HeapSplit (heapOf model K S key d m₂) (heapOf model K S key d m)
        (heapOf model K S key d m₁) → P₁ m₁ = Bool.true → P₂ m₂ = Bool.true := by
  rw [mapSepImp_iff_split model hwand (boolAnd_opInterp_of_lookup model hand)
    (boolImplies_opInterp_of_lookup model himp)]
  simp only [mapSplit_opInterp model hsplit K S key hkey]

/-- **The separating implication at a full heap is vacuous.**  Where the heap of `m` allocates
    every address, `Map.sepImp(m, P₁, P₂, d)` holds for every `P₁` that only maps allocating
    some address satisfy, and every `P₂`, even `false`: the only heap disjoint from that of `m`
    is empty. Standard separation logic, over finite heaps and infinitely many addresses, always
    has room for an extension, and there `P₁ -∗ false` fails for every satisfiable `P₁`. -/
theorem mapSepImp_of_full {factory : Lambda.Factory CoreLParams}
    (model : Lambda.Interp factory)
    (hwand : factory["Map.sepImp"]? = some mapSepImpFunc.func)
    (hsplit : factory["Map.split"]? = some mapSplitFunc.func)
    (hand : factory["Bool.And"]? = some (Lambda.boolAndFunc (T := CoreLParams)).func)
    (himp : factory["Bool.Implies"]? = some (Lambda.boolImpliesFunc (T := CoreLParams)).func)
    (K S : Lambda.LSort) {A : Type} (key : A → Lambda.SortDenote model.tcInterp K)
    (hkey : ∀ k, ∃ a, key a = k)
    (m : Lambda.SortDenote model.tcInterp K → Lambda.SortDenote model.tcInterp S)
    (P₁ P₂ : (Lambda.SortDenote model.tcInterp K → Lambda.SortDenote model.tcInterp S) → Bool)
    (d : Lambda.SortDenote model.tcInterp S)
    (hfull : ∀ a, heapOf model K S key d m a ≠ none)
    (hP₁ : ∀ m₁, P₁ m₁ = Bool.true → ∃ a, heapOf model K S key d m₁ a ≠ none) :
    mapSepImpInterp model K S m P₁ P₂ d = Bool.true := by
  refine (mapSepImp_opInterp model hwand hsplit hand himp K S key hkey m P₁ P₂ d).mpr ?_
  intro m₁ m₂ hs hp
  obtain ⟨a, ha⟩ := hP₁ m₁ hp
  exact ((hs.1 a).resolve_left (hfull a) |> ha).elim

end Core.Logic.Separation

end -- public section
