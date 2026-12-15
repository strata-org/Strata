/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import StrataTest.Languages.Core.Tests.Logic.HoareUtils
import Strata.Languages.Core.Logic.SeparationUsingMapHeapLogic
import Strata.Languages.Core.Logic.SeparationUsingMapHeapPrelude
import Strata.Languages.Core.Logic.SeparationUsingMapHeapPreludeProps
import Strata.Languages.Core.Logic.ContractToSeparationTriple
import Strata.Languages.Core.Logic.ContractToSeparationTripleProps
import Strata.Languages.Core.ProgramProps
import StrataTest.Languages.Core.Tests.Logic.SeparationUtils

open Imperative
open StrataDDM (Program)

namespace Strata.SeparationWithControlFlowTest

open HoareUtils
open Core.Logic
open Core.Logic.Separation hiding Triple LocalTriple
open Core.Logic.SeparationTotal hiding Triple LocalTriple
open Strata.Util (Heap PCM)
open Strata.SeparationUtils
open Core.Logic.SeparationUsingMapHeapPrelude (aId hId hOldId xId tvK tvT cellTyAt heapTyAt
  cellHeap ShapeMd PreludeProcs)

/-- The program, without the prelude it uses.  It comes first in the file: the translation
    records the byte offsets of its statements in their metadata, which the body below spells
    out with `loc`, so an edit above it moves them. -/
private def sortPgm : Program :=
#strata
program Core;

// What `SortPair` uses from the prelude, declared for the parser; `withPrelude` replaces these
// by the prelude's declarations.
datatype Cell (K : Type, T : Type) { Addr(addr: K), Data(data: T) };
datatype Option (a : Type) { None(), Some(val: a) };
function singleton<K, T>(m : Map K (Option (Cell K T)), x : K) : bool;
function pointsTo<K, T>(m : Map K (Option (Cell K T)), x : K, v : Option (Cell K T)) : bool;

// The order on the data of two cells.
function cellLt(x : Option (Cell int string), y : Option (Cell int string)) : bool {
  str.lt(Cell..data(Option..val(x)), Cell..data(Option..val(y)))
}

// Sort the cells at a and b: swap them when they are out of order. The contract speaks of the
// fragment of the heap SortPair owns, the two cells; callers see it framed over the whole heap.
procedure SortPair(a : int, b : int, inout h : Map int (Option (Cell int string)))
spec separation(h) {
  requires [owns]: Map.sepConj(h,
    fun ha : Map int (Option (Cell int string)) => singleton(ha, a),
    fun hb : Map int (Option (Cell int string)) => singleton(hb, b), None());
  ensures [swapped]: cellLt(old(h)[b], old(h)[a]) ==> Map.sepConj(h,
    fun ha : Map int (Option (Cell int string)) => pointsTo(ha, a, old(h)[b]),
    fun hb : Map int (Option (Cell int string)) => pointsTo(hb, b, old(h)[a]), None());
  ensures [kept]: !cellLt(old(h)[b], old(h)[a]) ==> Map.sepConj(h,
    fun ha : Map int (Option (Cell int string)) => pointsTo(ha, a, old(h)[a]),
    fun hb : Map int (Option (Cell int string)) => pointsTo(hb, b, old(h)[b]), None());
}
{
  var x : Option (Cell int string);
  call MapHeap.Load(a, h, out x);
  var y : Option (Cell int string);
  call MapHeap.Load(b, h, out y);
  if (cellLt(y, x)) {
    call MapHeap.Store(a, y, inout h);
    call MapHeap.Store(b, x, inout h);
  }
};

#end

open Strata.Logic.Separation (star lift)

/-- `SortPair` after the prelude (`Core.Logic.SeparationUsingMapHeapPrelude`), type-checked. -/
private def sortAST : Core.Program :=
  match Core.typeCheck { Core.VerifyOptions.default with verbose := .quiet }
      (eraseProgLocs (SeparationUsingMapHeapPrelude.withPrelude
        (TransM.run Inhabited.default (translateProgram sortPgm)).fst)) with
  | .ok p => p
  | .error _ => default

/-! # Sorting two heap cells, with control flow

The heap is the prelude's `Map int (Option (Cell int string))`, a cell holding `None()` being
unallocated, kept in `SortPair`'s `inout` variable `h`. `SortPair(a, b, h)` reads the cells at `a`
and `b` with the prelude's `MapHeap.Load`, and, when they are out of order (`cellLt`, which compares
their data with `str.lt`), swaps them with two calls to the prelude's `MapHeap.Store` inside an
`if`; otherwise it does nothing. Its contract, a separation specification (`spec separation(h)`),
speaks of the fragment it owns, the two cells: `owns` requires a cell at `a` and one at `b`, and
`swapped` and `kept` ensure that the fragment holds them swapped when the entry cells, `old(h)`,
were out of order, and as they were otherwise.

- `sort_sep` proves, in separation logic, that from a fragment holding exactly the cells `ca`
  at `a` and `cb` at `b`, the body terminates with valid assertions, every call's precondition
  included, and ends with the cells swapped when `cb` comes before `ca`, and kept otherwise.
  Both branches of the `if` are verified, with `SeparationTotal.Triple.ite`; the empty `else`
  branch with `SeparationTotal.Triple.nil`.
- `sort_meets_sep_contract_total` reads it as `SortPair`'s fragment contract on the fragment
  it owns (`Separation.Procedure.contractSepTripleTotal`), with ghost values for the addresses
  and the entry fragment (`sort_entry`, `sort_exit`, `sort_leave`).
- `sort_meets_contract_total` derives the whole-heap contract callers use
  (`Separation.Procedure.contractTripleTotal_of_contractSepTripleTotal`).
- `sort_sep_partial`, `sort_meets_sep_contract` and `sort_meets_contract` prove the same under
  partial correctness with the partial rules (`Separation.Triple`, the prelude's
  `load_call_local_partial` and `store_call_local_partial`, which use
  `Hoare.Procedure.call_of_contract`, and
  `Separation.Procedure.contractTriple_of_contractSepTriple`), not from the total proofs.

Facts about the translated program (its bodies, signatures and contract clauses) use
`native_decide`: the translation is `partial`, so the kernel cannot reduce it.
-/

/-- `SortPair`'s procedures, by name. -/
private abbrev π : String → Option Core.Procedure := sortAST.findProcByString?

/-! ## The heap -/

/-- The heap of the program: maps from integer addresses to `Option (Cell int string)`, a cell
    holding `None()` being unallocated. -/
private noncomputable abbrev κ : HeapKind := strHeap

/-! ## The procedures `MapHeap.Load` and `MapHeap.Store` -/

/-- The first precondition of the procedure `n`. -/
private def preOf (n : String) : Core.Procedure.Check :=
  ((procOf sortAST n).spec.preconditions.toList.head?.map (·.2)).getD default
/-- The first postcondition of the procedure `n`. -/
private def postOf (n : String) : Core.Procedure.Check :=
  ((procOf sortAST n).spec.postconditions.toList.head?.map (·.2)).getD default
/-- The metadata of the first statement of the procedure `n`, when it is an assignment. -/
private def cmdMdOf (n : String) : MetaData Core.Expression :=
  match bodyOf sortAST n with
  | .cmd (.cmd (.set _ _ md)) :: _ => md
  | _ => #[]

/-- The metadata of the procedure `n`. -/
private def shapeMdOf (n : String) : ShapeMd := ⟨preOf n, postOf n, cmdMdOf n⟩

/-- `cellLt(y, x)`. -/
private abbrev ltE : Core.Expression.Expr := cellLtE (cellV yId) (cellV xId)

/-- The two calls to `MapHeap.Store` of the `then` branch. -/
private abbrev thenBody : Core.Statements :=
  [Core.Statement.call "MapHeap.Store" (some [.forAll [] .int, .forAll [] dataTy])
    (storeArgs aId yId)
      (loc 3009 3043)] ++
  [Core.Statement.call "MapHeap.Store" (some [.forAll [] .int, .forAll [] dataTy])
    (storeArgs bId xId)
      (loc 3048 3082)]

/-- The body of `SortPair`. -/
private abbrev sortBody : Core.Statements :=
  [Core.Statement.init xId cellLTy .nondet (loc 2845 2878)] ++
  ([Core.Statement.call "MapHeap.Load" (some [.forAll [] .int, .forAll [] dataTy])
    (loadArgs aId xId)
      (loc 2881 2912)] ++
  ([Core.Statement.init yId cellLTy .nondet (loc 2915 2948)] ++
  ([Core.Statement.call "MapHeap.Load" (some [.forAll [] .int, .forAll [] dataTy])
    (loadArgs bId yId)
      (loc 2951 2982)] ++
  [.ite (.det ltE) thenBody [] (loc 2985 3086)])))

/-- The translated body of `SortPair` is `sortBody`. -/
private theorem sort_body_eq : bodyOf sortAST "SortPair" = sortBody := by native_decide

/-! ## The functions the procedures see -/

/-- The functions `MapHeap.Load` sees: Core's, those of `Cell` and `Option`, and `cellLt`. -/
private abbrev dtFactory : Lambda.Factory Core.CoreLParams :=
  sortAST.factoryBeforeProcedure "MapHeap.Load"

/-- A procedure whose declarations before it are `MapHeap.Load`'s and procedures sees the functions
    `MapHeap.Load` sees: a procedure adds no function. -/
private theorem factory_eq (name : String)
    (h : sortAST.declsBeforeProcedure name =
      sortAST.declsBeforeProcedure "MapHeap.Load" ++
        (sortAST.declsBeforeProcedure name).drop (sortAST.declsBeforeProcedure
        "MapHeap.Load").length)
    (hprocs : ((sortAST.declsBeforeProcedure name).drop
      (sortAST.declsBeforeProcedure "MapHeap.Load").length).all (·.kind == .proc)) :
    sortAST.factoryBeforeProcedure name = dtFactory := by
  unfold Core.Program.factoryBeforeProcedure
  rw [h, List.foldl_append, foldl_addToRuntimeFactory_procs _ _ hprocs]
  rfl

/-- `MapHeap.Store` sees `dtFactory`. -/
private theorem factory_store : sortAST.factoryBeforeProcedure "MapHeap.Store" = dtFactory :=
  factory_eq _ (by native_decide) (by native_decide)

/-- `SortPair` sees `dtFactory`. -/
private theorem factory_sort : sortAST.factoryBeforeProcedure "SortPair" = dtFactory :=
  factory_eq _ (by native_decide) (by native_decide)

/-- `dtFactory` resolves `Bool.Not` to Core's negation. -/
private theorem dt_boolNot :
    dtFactory["Bool.Not"]? = some (Lambda.boolNotFunc (T := Core.CoreLParams)).func :=
  Core.Program.factoryBeforeProcedure_getElem?_of_core _ _ Core.coreFactory_boolNot

/-- `dtFactory` has the functions a heap command needs. -/
private theorem dt_heapFactory : HeapFactory dtFactory :=
  heapFactory_before _ _

/-- `SortPair`'s program holds the prelude's `MapHeap.Load` and `MapHeap.Store`, which see
    `dtFactory`. -/
private def preludeProcs : PreludeProcs sortAST testParams dtFactory where
  loadMd := shapeMdOf "MapHeap.Load"
  storeMd := shapeMdOf "MapHeap.Store"
  load_find := by native_decide
  store_find := by native_decide
  load_factory := rfl
  store_factory := factory_store
  heapFactory := dt_heapFactory
  load_noAxioms := by native_decide
  store_noAxioms := by native_decide
  noPrefixIdents := rfl
  noPrefixBlockLabels := rfl
  declaredFuncs _ := rfl

/-- `dtFactory` has `cellLt`. -/
private theorem dt_cellLt {f : Core.Expression.Factory} (hF : f.factory = dtFactory) :
    UserFn f "cellLt" [(sxId, cellTy), (cyId, cellTy)] cellLtBodyE :=
  UserFn.of_shape hF (by native_decide)

/-! ## `SortPair` in separation logic -/

section Assertions

variable (ia ib : Int) (ca cb : Lambda.SemValue) (ho : Option Core.Expression.Val)
  (fz : Core.Expression.Factory) (lt : Bool)

/-- `a` and `b` hold the addresses `ia` and `ib`, `old h` holds `ho`, `ca` and `cb` are the
    values of allocated cells, the runtime factory is `fz`, and `lt` is whether the data of `cb`
    comes before that of `ca` (`cellLt`). -/
private abbrev Addrs (ρ : Env Core.Expression) : Prop :=
  (ρ.store aId = some (intOf ρ.factory ia) ∧ ρ.store bId = some (intOf ρ.factory ib) ∧
    ρ.store hOldId = ho) ∧ AllocVal ρ ca ∧ AllocVal ρ cb ∧ ρ.factory = fz ∧
    ∀ xa yb, ca = cellVal ρ.factory xa → cb = cellVal ρ.factory yb →
      cellLtI ρ.factory yb xa = lt

/-- At entry: the fragment holds `ca` at `ia` and `cb` at `ib`. -/
private abbrev S0 : HAssn Int := fun ρ H => Addrs ia ib ca cb ho fz lt ρ ∧ H = two ia ca ib cb

/-- After `var x`: `x` holds a cell. -/
private abbrev S1 : HAssn Int := fun ρ H =>
  S0 ia ib ca cb ho fz lt ρ H ∧ ∃ j, XIs (cellVal ρ.factory j) ρ

/-- After `call MapHeap.Load(a, h, out x)`: `x` holds `ca`. -/
private abbrev S2 : HAssn Int := fun ρ H => S0 ia ib ca cb ho fz lt ρ H ∧ XIs ca ρ

/-- After `var y`: `y` holds a cell. -/
private abbrev S3 : HAssn Int := fun ρ H =>
  S2 ia ib ca cb ho fz lt ρ H ∧ ∃ j, YIs (cellVal ρ.factory j) ρ

/-- After `call MapHeap.Load(b, h, out y)`: `y` holds `cb`. -/
private abbrev S4 : HAssn Int := fun ρ H => S2 ia ib ca cb ho fz lt ρ H ∧ YIs cb ρ

/-- After `call MapHeap.Store(a, y, inout h)`, where the cells are out of order: the fragment holds
    `cb` at both cells. -/
private abbrev S5 : HAssn Int := fun ρ H =>
  (Addrs ia ib ca cb ho fz lt ρ ∧ XIs ca ρ) ∧ H = two ia cb ib cb

/-- At exit: the cells are swapped where `lt`, and kept otherwise. -/
private abbrev S6 : HAssn Int := fun ρ H => Addrs ia ib ca cb ho fz lt ρ ∧
  (lt = true → H = two ia cb ib ca) ∧ (lt = false → H = two ia ca ib cb)

end Assertions

/-- The comparison `cellLt(y, x)` evaluates to `lt` where `x` holds `ca` and `y` holds `cb`. -/
private theorem eval_lt {ia ib : Int} {ca cb : Lambda.SemValue}
    {ho : Option Core.Expression.Val} {fz : Core.Expression.Factory} {lt : Bool}
    {ρ : Env Core.Expression} {H : Heap Int Lambda.SemValue}
    (h : S4 ia ib ca cb ho fz lt ρ H) :
    Core.Expression.eval ρ.factory ρ.store ltE =
      some (Lambda.SemValue.ofBool ρ.factory.model.tcInterp lt) := by
  obtain ⟨⟨⟨⟨_, ⟨xa, rfl, _⟩, ⟨yb, rfl, _⟩, _, hlt⟩, _⟩, hx⟩, hy⟩ := h
  rw [← hlt xa yb rfl rfl]
  exact Core.eval_app2_op "cellLt" (c := .bool) rfl rfl rfl (Core.eval_fvar _ hy rfl)
    (Core.eval_fvar _ hx rfl) rfl

/-- **`SortPair` in separation logic**: from a fragment holding exactly the allocated cells
    `ca` at `ia` and `cb` at `ib`, two distinct addresses, the body terminates with valid
    assertions, every call's precondition included, and ends with the cells swapped where the
    data of `cb` comes before that of `ca` (`lt`), and kept otherwise, whichever branch of the
    `if` runs. -/
theorem sort_sep {ia ib : Int} {ca cb : Lambda.SemValue} {ho : Option Core.Expression.Val}
    {fz : Core.Expression.Factory} {lt : Bool} (hab : ia ≠ ib) :
    SeparationTotal.Triple π testParams (HeapAt κ hId) dtFactory (S0 ia ib ca cb ho fz lt)
      (bodyOf sortAST "SortPair") (S6 ia ib ca cb ho fz lt) := by
  rw [sort_body_eq]
  refine SeparationTotal.Triple.seq π (Q := S1 ia ib ca cb ho fz lt) ?_
    (SeparationTotal.Triple.seq π (Q := S2 ia ib ca cb ho fz lt) ?_
    (SeparationTotal.Triple.seq π (Q := S3 ia ib ca cb ho fz lt) ?_
    (SeparationTotal.Triple.seq π (Q := S4 ia ib ca cb ho fz lt) ?_ ?_ (by covered))
      (by covered)) (by covered)) (by covered)
  · -- `var x : Option (Cell int string)`.
    refine SeparationTotal.Triple.init_nondet π (by decide)
      (fun ρ _ _ => ⟨cellVal ρ.factory (κ.unalloc ρ.factory), rfl, rfl⟩) ?_
    rintro ρ H σ' u ⟨⟨⟨ha, hb, hO⟩, hc⟩, hH⟩ ⟨_, hnew, hrest⟩ hty
    obtain ⟨j, rfl⟩ := cell_of_valueOfTy hty
    exact ⟨⟨⟨⟨(keep hrest).trans ha, (keep hrest).trans hb,
      (keep hrest).trans hO⟩, hc⟩, hH⟩, j, hnew⟩
  · -- `call MapHeap.Load(a, h, out x)` reads `ca`.
    refine SeparationTotal.Triple.of_local π (preludeProcs.load_call_local (x := xId) rfl
      (by simp [xId, hId]) rfl (fun ρ H ⟨⟨⟨⟨ha, _⟩, _⟩, hH⟩, _⟩ => ⟨ia, ha, by simp [hH, two]⟩)
      (fun ρ H ⟨_, hx⟩ => hx) ?_)
    rintro ρ H a c σ' ⟨⟨⟨⟨ha, hb, hO⟩, hc⟩, hH⟩, _⟩ ha' hca ⟨_, hnew, hrest⟩
    obtain rfl := addr_eq ha' ha
    refine ⟨⟨⟨⟨(keep hrest).trans ha, (keep hrest).trans hb,
      (keep hrest).trans hO⟩, hc⟩, hH⟩, ?_⟩
    show σ' xId = _
    rw [hnew]
    rw [hH] at hca
    simp only [two, ↓reduceIte, Option.some.injEq] at hca
    rw [hca]
  · -- `var y : Option (Cell int string)`.
    refine SeparationTotal.Triple.init_nondet π (by decide)
      (fun ρ _ _ => ⟨cellVal ρ.factory (κ.unalloc ρ.factory), rfl, rfl⟩) ?_
    rintro ρ H σ' u ⟨⟨⟨⟨ha, hb, hO⟩, hc⟩, hH⟩, hx⟩ ⟨_, hnew, hrest⟩ hty
    obtain ⟨j, rfl⟩ := cell_of_valueOfTy hty
    exact ⟨⟨⟨⟨⟨(keep hrest).trans ha, (keep hrest).trans hb,
      (keep hrest).trans hO⟩, hc⟩, hH⟩, (keep hrest).trans hx⟩, j, hnew⟩
  · -- `call MapHeap.Load(b, h, out y)` reads `cb`.
    refine SeparationTotal.Triple.of_local π (preludeProcs.load_call_local (x := yId) rfl
      (by simp [yId, hId]) rfl
      (fun ρ H ⟨⟨⟨⟨⟨_, hb, _⟩, _⟩, hH⟩, _⟩, _⟩ => ⟨ib, hb, by simp [hH, two, hab.symm]⟩)
      (fun ρ H ⟨_, hy⟩ => hy) ?_)
    rintro ρ H a c σ' ⟨⟨⟨⟨⟨ha, hb, hO⟩, hc⟩, hH⟩, hx⟩, _⟩ hb' hcb ⟨_, hnew, hrest⟩
    obtain rfl := addr_eq hb' hb
    refine ⟨⟨⟨⟨⟨(keep hrest).trans ha, (keep hrest).trans hb,
      (keep hrest).trans hO⟩, hc⟩, hH⟩, (keep hrest).trans hx⟩, ?_⟩
    show σ' yId = _
    rw [hnew]
    rw [hH] at hcb
    simp only [two, hab.symm, ↓reduceIte, Option.some.injEq] at hcb
    rw [hcb]
  · -- `if (cellLt(y, x)) { … }`: the comparison is `lt`.
    refine SeparationTotal.Triple.ite π
      (fun ρ H _ h => Core.eval_tt_or_ff_of_ofBool (eval_lt h)) ?_ ?_
      (by native_decide) (by native_decide)
    · -- Out of order: the two calls to `MapHeap.Store` swap the cells.
      refine SeparationTotal.Triple.seq π
        (Q := fun ρ H => S5 ia ib ca cb ho fz lt ρ H ∧ lt = true) ?_ ?_ (by covered)
      · refine SeparationTotal.Triple.of_local π (preludeProcs.store_call_local rfl rfl
          (fun ρ H ⟨⟨⟨⟨⟨⟨ha, _⟩, _⟩, hH⟩, _⟩, _⟩, _⟩ => ⟨ia, ha, by simp [hH, two]⟩)
          (fun ρ H ⟨⟨⟨⟨⟨_, _, hcb, _⟩, _⟩, _⟩, hy⟩, _⟩ => by
            obtain ⟨y, rfl, -⟩ := hcb
            exact ⟨y, hy⟩) ?_)
        rintro ρ H a b σ' u ⟨h4, hc⟩ ha' hy' ⟨_, _, hrest⟩
        have hlt : lt = true := by
          have := (eval_lt h4).symm.trans hc
          exact Lambda.SemValue.ofBool_injective (Option.some.inj this)
        obtain ⟨⟨⟨⟨⟨ha, hb, hO⟩, hal⟩, hH⟩, hx⟩, hy⟩ := h4
        obtain rfl := addr_eq ha' ha
        have hcell := cellOf_alloc hal.2.1 (Option.some.inj (hy'.symm.trans hy))
        exact ⟨⟨⟨⟨⟨(keep hrest).trans ha, (keep hrest).trans hb,
          (keep hrest).trans hO⟩, hal⟩, (keep hrest).trans hx⟩,
          by rw [hcell, hH, two_write_left]⟩, hlt⟩
      · refine SeparationTotal.Triple.of_local π (preludeProcs.store_call_local rfl rfl
          (fun ρ H ⟨⟨⟨⟨⟨_, hb, _⟩, _⟩, _⟩, hH⟩, _⟩ => ⟨ib, hb, by simp [hH, two, hab.symm]⟩)
          (fun ρ H ⟨⟨⟨⟨_, hca, _⟩, hx⟩, _⟩, _⟩ => by
            obtain ⟨y, rfl, -⟩ := hca
            exact ⟨y, hx⟩) ?_)
        rintro ρ H a b σ' u ⟨⟨⟨⟨⟨ha, hb, hO⟩, hal⟩, hx⟩, hH⟩, hlt⟩ hb' hx' ⟨_, _, hrest⟩
        obtain rfl := addr_eq hb' hb
        have hcell := cellOf_alloc hal.1 (Option.some.inj (hx'.symm.trans hx))
        refine ⟨⟨⟨(keep hrest).trans ha, (keep hrest).trans hb, (keep hrest).trans hO⟩, hal⟩,
          fun _ => (by rw [hcell, hH, two_write_right hab]), fun hf => ?_⟩
        rw [hlt] at hf
        cases hf
    · -- In order: nothing changes.
      refine SeparationTotal.Triple.consequence π (SeparationTotal.Triple.nil π _)
        (fun _ _ h => h) ?_
      rintro ρ H ⟨h4, hc⟩
      have hlt : lt = false := by
        have := (eval_lt h4).symm.trans hc
        exact Lambda.SemValue.ofBool_injective (Option.some.inj this)
      obtain ⟨⟨⟨haddr, hH⟩, _⟩, _⟩ := h4
      refine ⟨haddr, fun ht => ?_, fun _ => hH⟩
      rw [hlt] at ht
      cases ht

/-- **`SortPair` in separation logic, under partial correctness**, proved with the partial
    rules (`Separation.Triple`), not from `sort_sep`: from a fragment holding exactly the
    allocated cells `ca` at `ia` and `cb` at `ib`, two distinct addresses, every run of the body
    has valid assertions, every call's precondition included, and a finished run ends with the
    cells swapped where the data of `cb` comes before that of `ca` (`lt`), and kept otherwise,
    whichever branch of the `if` runs. -/
theorem sort_sep_partial {ia ib : Int} {ca cb : Lambda.SemValue} {ho : Option Core.Expression.Val}
    {fz : Core.Expression.Factory} {lt : Bool} (hab : ia ≠ ib) :
    Separation.Triple π testParams (HeapAt κ hId) dtFactory (S0 ia ib ca cb ho fz lt)
      (bodyOf sortAST "SortPair") (S6 ia ib ca cb ho fz lt) := by
  rw [sort_body_eq]
  refine Separation.Triple.seq π (Q := S1 ia ib ca cb ho fz lt) ?_
    (Separation.Triple.seq π (Q := S2 ia ib ca cb ho fz lt) ?_
    (Separation.Triple.seq π (Q := S3 ia ib ca cb ho fz lt) ?_
    (Separation.Triple.seq π (Q := S4 ia ib ca cb ho fz lt) ?_ ?_ (by covered))
      (by covered)) (by covered)) (by covered)
  · -- `var x : Option (Cell int string)`.
    refine Separation.Triple.init_nondet π (by decide) ?_
    rintro ρ H σ' u ⟨⟨⟨ha, hb, hO⟩, hc⟩, hH⟩ ⟨_, hnew, hrest⟩ hty
    obtain ⟨j, rfl⟩ := cell_of_valueOfTy hty
    exact ⟨⟨⟨⟨(keep hrest).trans ha, (keep hrest).trans hb,
      (keep hrest).trans hO⟩, hc⟩, hH⟩, j, hnew⟩
  · -- `call MapHeap.Load(a, h, out x)` reads `ca`.
    refine Separation.Triple.of_local π (preludeProcs.load_call_local_partial (x := xId) rfl
      (by simp [xId, hId]) rfl (fun ρ H ⟨⟨⟨⟨ha, _⟩, _⟩, hH⟩, _⟩ => ⟨ia, ha, by simp [hH, two]⟩)
      (fun ρ H ⟨_, hx⟩ => hx) ?_)
    rintro ρ H a c σ' ⟨⟨⟨⟨ha, hb, hO⟩, hc⟩, hH⟩, _⟩ ha' hca ⟨_, hnew, hrest⟩
    obtain rfl := addr_eq ha' ha
    refine ⟨⟨⟨⟨(keep hrest).trans ha, (keep hrest).trans hb,
      (keep hrest).trans hO⟩, hc⟩, hH⟩, ?_⟩
    show σ' xId = _
    rw [hnew]
    rw [hH] at hca
    simp only [two, ↓reduceIte, Option.some.injEq] at hca
    rw [hca]
  · -- `var y : Option (Cell int string)`.
    refine Separation.Triple.init_nondet π (by decide) ?_
    rintro ρ H σ' u ⟨⟨⟨⟨ha, hb, hO⟩, hc⟩, hH⟩, hx⟩ ⟨_, hnew, hrest⟩ hty
    obtain ⟨j, rfl⟩ := cell_of_valueOfTy hty
    exact ⟨⟨⟨⟨⟨(keep hrest).trans ha, (keep hrest).trans hb,
      (keep hrest).trans hO⟩, hc⟩, hH⟩, (keep hrest).trans hx⟩, j, hnew⟩
  · -- `call MapHeap.Load(b, h, out y)` reads `cb`.
    refine Separation.Triple.of_local π (preludeProcs.load_call_local_partial (x := yId) rfl
      (by simp [yId, hId]) rfl
      (fun ρ H ⟨⟨⟨⟨⟨_, hb, _⟩, _⟩, hH⟩, _⟩, _⟩ => ⟨ib, hb, by simp [hH, two, hab.symm]⟩)
      (fun ρ H ⟨_, hy⟩ => hy) ?_)
    rintro ρ H a c σ' ⟨⟨⟨⟨⟨ha, hb, hO⟩, hc⟩, hH⟩, hx⟩, _⟩ hb' hcb ⟨_, hnew, hrest⟩
    obtain rfl := addr_eq hb' hb
    refine ⟨⟨⟨⟨⟨(keep hrest).trans ha, (keep hrest).trans hb,
      (keep hrest).trans hO⟩, hc⟩, hH⟩, (keep hrest).trans hx⟩, ?_⟩
    show σ' yId = _
    rw [hnew]
    rw [hH] at hcb
    simp only [two, hab.symm, ↓reduceIte, Option.some.injEq] at hcb
    rw [hcb]
  · -- `if (cellLt(y, x)) { … }`: the comparison is `lt`.
    refine Separation.Triple.ite π ?_ ?_
      (by native_decide) (by native_decide)
    · -- Out of order: the two calls to `MapHeap.Store` swap the cells.
      refine Separation.Triple.seq π
        (Q := fun ρ H => S5 ia ib ca cb ho fz lt ρ H ∧ lt = true) ?_ ?_ (by covered)
      · refine Separation.Triple.of_local π (preludeProcs.store_call_local_partial rfl rfl
          (fun ρ H ⟨⟨⟨⟨⟨⟨ha, _⟩, _⟩, hH⟩, _⟩, _⟩, _⟩ => ⟨ia, ha, by simp [hH, two]⟩)
          (fun ρ H ⟨⟨⟨⟨⟨_, _, hcb, _⟩, _⟩, _⟩, hy⟩, _⟩ => by
            obtain ⟨y, rfl, -⟩ := hcb
            exact ⟨y, hy⟩) ?_)
        rintro ρ H a b σ' u ⟨h4, hc⟩ ha' hy' ⟨_, _, hrest⟩
        have hlt : lt = true := by
          have := (eval_lt h4).symm.trans hc
          exact Lambda.SemValue.ofBool_injective (Option.some.inj this)
        obtain ⟨⟨⟨⟨⟨ha, hb, hO⟩, hal⟩, hH⟩, hx⟩, hy⟩ := h4
        obtain rfl := addr_eq ha' ha
        have hcell := cellOf_alloc hal.2.1 (Option.some.inj (hy'.symm.trans hy))
        exact ⟨⟨⟨⟨⟨(keep hrest).trans ha, (keep hrest).trans hb,
          (keep hrest).trans hO⟩, hal⟩, (keep hrest).trans hx⟩,
          by rw [hcell, hH, two_write_left]⟩, hlt⟩
      · refine Separation.Triple.of_local π (preludeProcs.store_call_local_partial rfl rfl
          (fun ρ H ⟨⟨⟨⟨⟨_, hb, _⟩, _⟩, _⟩, hH⟩, _⟩ => ⟨ib, hb, by simp [hH, two, hab.symm]⟩)
          (fun ρ H ⟨⟨⟨⟨_, hca, _⟩, hx⟩, _⟩, _⟩ => by
            obtain ⟨y, rfl, -⟩ := hca
            exact ⟨y, hx⟩) ?_)
        rintro ρ H a b σ' u ⟨⟨⟨⟨⟨ha, hb, hO⟩, hal⟩, hx⟩, hH⟩, hlt⟩ hb' hx' ⟨_, _, hrest⟩
        obtain rfl := addr_eq hb' hb
        have hcell := cellOf_alloc hal.1 (Option.some.inj (hx'.symm.trans hx))
        refine ⟨⟨⟨(keep hrest).trans ha, (keep hrest).trans hb, (keep hrest).trans hO⟩, hal⟩,
          fun _ => (by rw [hcell, hH, two_write_right hab]), fun hf => ?_⟩
        rw [hlt] at hf
        cases hf
    · -- In order: nothing changes.
      refine Separation.Triple.consequence π (Separation.Triple.nil π _)
        (fun _ _ h => h) ?_
      rintro ρ H ⟨h4, hc⟩
      have hlt : lt = false := by
        have := (eval_lt h4).symm.trans hc
        exact Lambda.SemValue.ofBool_injective (Option.some.inj this)
      obtain ⟨⟨⟨haddr, hH⟩, _⟩, _⟩ := h4
      refine ⟨haddr, fun ht => ?_, fun _ => hH⟩
      rw [hlt] at ht
      cases ht

/-! ## `SortPair` meets its contract on the fragment it owns -/

/-- The requires clause of `SortPair`'s `spec separation(h)`: `owns`. -/
private abbrev sortReqs : ListMap Core.CoreLabel Core.Procedure.Check :=
  (procOf sortAST "SortPair").spec.preconditions.map fun lc =>
    (lc.1, { expr := ownsFragE, md := lc.2.md })
/-- The ensures clauses of `SortPair`'s `spec separation(h)`: `swapped` and `kept`. The
    elaborated contract keeps the label and metadata of the first only. -/
private abbrev sortEns : ListMap Core.CoreLabel Core.Procedure.Check :=
  (procOf sortAST "SortPair").spec.postconditions.flatMap fun lc =>
    [(lc.1, { expr := impE condPairE swappedFragE, md := lc.2.md }),
      ("kept", { expr := impE (notE condPairE) keptFragE })]
/-- `SortPair`'s contract about the fragment of the heap it owns. -/
private abbrev sortFrag : Core.Procedure.Spec :=
  Core.SeparationSpec.fragmentSpec Core.valueLoc "SortPair" sortReqs sortEns

/-- The fragment contract of `SortPair` ensures `swapped` and `kept`. -/
private theorem sort_post_expr :
    ∀ lc ∈ sortFrag.postconditions.toList, lc.2.expr = sortedPairE := by
  native_decide

/-- The fragment contract of `SortPair` requires `owns`. -/
private theorem sort_has_pre :
    ∃ lc ∈ sortFrag.preconditions.toList, lc.2.expr = ownsFragE := by
  native_decide

/-- The Boolean connectives of a runtime factory over `dtFactory`. -/
private theorem dt_bool_ops {f : Core.Expression.Factory} (hF : f.factory = dtFactory) :
    BoolOps f :=
  boolOps_before hF

/-- `SortPair`'s procedure. -/
private abbrev sortProc : Core.Procedure := procOf sortAST "SortPair"

/-- `SortPair` is found by name. -/
private theorem sort_find : π "SortPair" = some sortProc := by native_decide
/-- The translated body of `SortPair`, as a procedure body. -/
private theorem sort_proc_body : sortProc.body = .structured sortBody false := by native_decide
/-- `SortPair` has no type parameters. -/
private theorem sort_mono : sortProc.header.typeArgs = [] := by native_decide
/-- `SortPair`'s body declares `x` and `y`. -/
private theorem sort_defined :
    Block.definedVars (P := Core.Expression) (C := Core.Command) sortBody true = [xId, yId] := by
  native_decide

/-- `dtFactory` resolves `Map.split` to Core's function. -/
private theorem dt_mapSplit : dtFactory["Map.split"]? = some Core.mapSplitFunc.func :=
  Core.Program.factoryBeforeProcedure_getElem?_of_core _ _ Core.coreFactory_mapSplit

/-- `dtFactory` resolves `Map.sepConj` to Core's function. -/
private theorem dt_mapSepConj : dtFactory["Map.sepConj"]? = some Core.mapSepConjFunc.func :=
  Core.Program.factoryBeforeProcedure_getElem?_of_core _ _ Core.coreFactory_mapSepConj

/-- `dtFactory` has the prelude's `singleton`. -/
private theorem dt_singleton {f : Core.Expression.Factory} (hF : f.factory = dtFactory) :
    UserFn f "singleton" [(smId, heapTyAt tvK tvT), (sxId, tvK)] singletonBodyE :=
  UserFn.of_shape hF (by native_decide)

/-- `dtFactory` has the prelude's `pointsTo`. -/
private theorem dt_pointsTo {f : Core.Expression.Factory} (hF : f.factory = dtFactory) :
    UserFn f "pointsTo" [(smId, heapTyAt tvK tvT), (sxId, tvK), (svId, cellTyAt tvK tvT)]
      pointsToBodyE :=
  UserFn.of_shape hF (by native_decide)

/-- The ghost values of `SortPair`'s proof: the two addresses, the runtime factory, the map
    holding exactly the entry fragment, and the value of `old h`. -/
private structure Ghost : Type 1 where
  /-- The address `a` holds. -/
  ia : Int
  /-- The address `b` holds. -/
  ib : Int
  /-- The runtime factory. -/
  fz : Core.Expression.Factory
  /-- A map holding exactly the entry fragment. -/
  mI : Lambda.TyDenote fz.model.tcInterp fz.tyVarVal heapTy
  /-- The value of `old h`. -/
  ho : Option Core.Expression.Val

/-- What the ghost values say of the entry fragment `H₀`: the addresses differ, the runtime
    factory is over `dtFactory`, and the map `mI` holds exactly `H₀`, allocating exactly the
    two addresses. -/
private def Ghost.OK (H₀ : Heap Int Lambda.SemValue) (g : Ghost) : Prop :=
  g.ia ≠ g.ib ∧ g.fz.factory = dtFactory ∧
    heapOf g.fz.model (κ.keySort g.fz) (κ.sort g.fz) (κ.key g.fz) (κ.unalloc g.fz) g.mI = H₀ ∧
    selI g.fz g.mI g.ia ≠ noneI g.fz ∧ selI g.fz g.mI g.ib ≠ noneI g.fz ∧
    ∀ k, k ≠ g.ia → k ≠ g.ib → selI g.fz g.mI k = noneI g.fz

/-- The cell the entry fragment holds at `a`. -/
private noncomputable abbrev Ghost.ca (g : Ghost) : Lambda.SemValue :=
  cellVal g.fz (selI g.fz g.mI g.ia)
/-- The cell the entry fragment holds at `b`. -/
private noncomputable abbrev Ghost.cb (g : Ghost) : Lambda.SemValue :=
  cellVal g.fz (selI g.fz g.mI g.ib)
/-- Whether the entry cells are out of order. -/
private noncomputable abbrev Ghost.lt (g : Ghost) : Bool :=
  cellLtI g.fz (selI g.fz g.mI g.ib) (selI g.fz g.mI g.ia)

/-- The precondition of the ghost values of `SortPair`'s proof: `S0` of some ghost values the
    entry fragment `H₀` admits. -/
private abbrev GPre (H₀ : Heap Int Lambda.SemValue) : HAssn Int := fun ρ H =>
  ∃ g : {g : Ghost // g.OK H₀}, S0 g.1.ia g.1.ib g.1.ca g.1.cb g.1.ho g.1.fz g.1.lt ρ H

/-- The postcondition of the ghost values of `SortPair`'s proof: `S6` of some ghost values the
    entry fragment `H₀` admits. -/
private abbrev GPost (H₀ : Heap Int Lambda.SemValue) : HAssn Int := fun ρ H =>
  ∃ g : {g : Ghost // g.OK H₀}, S6 g.1.ia g.1.ib g.1.ca g.1.cb g.1.ho g.1.fz g.1.lt ρ H

/-- Leaving the body's block, which drops `x` and `y`, keeps the heap, `a`, `b` and `old h`. -/
private theorem sort_leave (H₀ : Heap Int Lambda.SemValue) (R : Heap Int Lambda.SemValue → Prop) :
    Imperative.Logic.Hoare.PostWF sortBody (Holds (HeapAt κ hId) dtFactory
      (Strata.Logic.Separation.star (GPost H₀) (Strata.Logic.Separation.lift R))) := by
  rintro ρ ⟨hf, H, ⟨mv, hh, hsel⟩, H₁, H₂, hd, hj, ⟨g, ⟨⟨ha, hb, hO⟩, hal⟩, hH1⟩, hr⟩
  have hkeep : ∀ z, z ≠ xId → z ≠ yId →
      dropVars (Block.definedVars (P := Core.Expression) (C := Core.Command) sortBody true)
        ρ.store z = ρ.store z := fun z hx hy => by
    rw [sort_defined]; simp [dropVars, hx, hy]
  refine ⟨hf, H, ⟨mv, (hkeep _ (by decide) (by decide)).trans hh, hsel⟩, H₁, H₂, hd, hj,
    ⟨g, ⟨⟨(hkeep _ (by decide) (by decide)).trans ha, (hkeep _ (by decide) (by decide)).trans hb,
      (hkeep _ (by simp [xId, hOldId, Core.CoreIdent.mkOld, Core.CoreIdent.oldStr])
        (by simp [yId, hOldId, Core.CoreIdent.mkOld, Core.CoreIdent.oldStr])).trans hO⟩, hal⟩,
      hH1⟩, hr⟩

/-- **The entry gives the ghost values**: `owns` read on the fragment. -/
private theorem sort_entry (H₀ : Heap Int Lambda.SemValue) (ρ : Env Core.Expression)
    (H : Heap Int Lambda.SemValue)
    (h : Core.Logic.Separation.Procedure.contractPreAt κ hId dtFactory
      { sortProc with spec := sortFrag } ρ H ∧ H = H₀ ∧
        Core.Specification.AxiomsBeforeProcedureDecl "SortPair" sortAST ρ) :
    GPre H₀ ρ H := by
  revert h
  rintro ⟨⟨m, hmH, hpre, hfac, -, hin, -⟩, rfl, -⟩
  have hfac' : ρ.factory.factory = dtFactory := hfac
  have hops := dt_bool_ops hfac'
  obtain ⟨⟨l, c⟩, hmem, hce⟩ := sort_has_pre
  have hev : Core.Expression.eval ρ.factory (withHeapMaps κ hId ρ m m).store ownsFragE =
      some (HasBool.ttVal ρ.factory) := by
    rcases hpre l c hmem (someValuation _) with ⟨_, hex⟩ | ⟨hne, _⟩
    · rw [← hce]; exact hex
    · exact absurd hfac hne
  obtain ⟨ua, hua, htya⟩ := hin aId .int (by native_decide)
  obtain ⟨ub, hub, htyb⟩ := hin bId .int (by native_decide)
  obtain ⟨ia, ha⟩ := int_of_eval hev (by decide +kernel) hua htya
  obtain ⟨ib, hb⟩ := int_of_eval hev (by decide +kernel) hub htyb
  have hna : aId ≠ hId := by decide
  have hoa : aId ≠ hOldId := by simp [aId, hOldId, Core.CoreIdent.mkOld, Core.CoreIdent.oldStr]
  have hnb : bId ≠ hId := by decide
  have hob : bId ≠ hOldId := by simp [bId, hOldId, Core.CoreIdent.mkOld, Core.CoreIdent.oldStr]
  obtain ⟨hab, hsa, hsb, hown⟩ := ownsFrag_of_eval hops (hfac' ▸ dt_mapSepConj)
    (hfac' ▸ dt_mapSplit) (dt_singleton hfac') withHeapMaps_h ha hb hev
  rw [withHeapMaps_other hna hoa] at ha
  rw [withHeapMaps_other hnb hob] at hb
  refine ⟨⟨⟨ia, ib, ρ.factory, m, ρ.store hOldId⟩, hab, hfac', hmH, hsa, hsb, hown⟩,
    ⟨⟨ha, hb, rfl⟩, ⟨_, rfl, hsa⟩, ⟨_, rfl, hsb⟩, rfl, fun xa yb hxa hyb => ?_⟩,
    hmH.symm.trans (heapOf_two hsa hsb hown)⟩
  obtain rfl : xa = selI ρ.factory m ia := (eq_of_heq (Lambda.SemValue.mk.inj hxa).2.2).symm
  obtain rfl : yb = selI ρ.factory m ib := (eq_of_heq (Lambda.SemValue.mk.inj hyb).2.2).symm
  rfl

/-- **The ghost values give `swapped` and `kept`** on the final fragment. -/
private theorem sort_exit (H₀ : Heap Int Lambda.SemValue) (ρ : Env Core.Expression)
    (H : Heap Int Lambda.SemValue) (h : GPost H₀ ρ H) :
    Core.Logic.Separation.Procedure.contractPostAt κ hId dtFactory
      { sortProc with spec := sortFrag } H₀ ρ H := by
  obtain ⟨σ, f⟩ := ρ
  revert h
  rintro ⟨⟨⟨ia, ib, fz, mI, ho⟩, hab, hfz, hmI, hsa, hsb, hown⟩,
    ⟨⟨ha, hb, _⟩, _, _, hf, _⟩, hsw, hkp⟩
  simp only at hf ha hb
  subst hf
  have hops := dt_bool_ops hfz
  have hupd : f.factory["update"]? = some Core.mapUpdateFunc.func := hfz ▸ dt_heapFactory.update
  have hna : aId ≠ hId := by decide
  have hoa : aId ≠ hOldId := by simp [aId, hOldId, Core.CoreIdent.mkOld, Core.CoreIdent.oldStr]
  have hnb : bId ≠ hId := by decide
  have hob : bId ≠ hOldId := by simp [bId, hOldId, Core.CoreIdent.mkOld, Core.CoreIdent.oldStr]
  -- The final fragment: the entry one, swapped where the cells are out of order.
  let m2 := Core.updateInterp f.model (intS f) (κ.sort f)
    (Core.updateInterp f.model (intS f) (κ.sort f) mI ia (selI f mI ib)) ib (selI f mI ia)
  let mF := if cellLtI f (selI f mI ib) (selI f mI ia) then m2 else mI
  have hsel2 : ∀ k, selI f m2 k =
      if k = ib then selI f mI ia else if k = ia then selI f mI ib else selI f mI k := by
    intro k
    show Core.selectInterp f.model (intS f) _ m2 k = _
    have hin : Core.selectInterp f.model (intS f) (κ.sort f)
        (Core.updateInterp f.model (intS f) (κ.sort f) mI ia (selI f mI ib)) k =
        if k = ia then selI f mI ib else selI f mI k :=
      sel_update_int hupd mI ia (selI f mI ib) k
    erw [sel_update_int hupd, hin]
  have h2a : selI f m2 ia = selI f mI ib := by rw [hsel2]; simp [hab]
  have h2b : selI f m2 ib = selI f mI ia := by rw [hsel2]; simp
  have hown2 : ∀ k, k ≠ ia → k ≠ ib → selI f m2 k = noneI f := fun k hka hkb => by
    rw [hsel2]; simp only [hka, hkb, ↓reduceIte]; exact hown k hka hkb
  have hF : heapOf f.model (κ.keySort f) (κ.sort f) (κ.key f) (κ.unalloc f) mF = H ∧
      (∀ k, k ≠ ia → k ≠ ib → selI f mF k = noneI f) ∧
      (cellLtI f (selI f mI ib) (selI f mI ia) = true →
        selI f mF ia = selI f mI ib ∧ selI f mF ib = selI f mI ia) ∧
      (cellLtI f (selI f mI ib) (selI f mI ia) = false →
        selI f mF ia = selI f mI ia ∧ selI f mF ib = selI f mI ib) := by
    cases hlt : cellLtI f (selI f mI ib) (selI f mI ia)
    · have hmF : mF = mI := by simp only [mF, hlt]; rfl
      rw [hmF]
      exact ⟨(heapOf_two hsa hsb hown).trans (hkp hlt).symm, hown, fun h => (by cases h),
        fun _ => ⟨rfl, rfl⟩⟩
    · have hmF : mF = m2 := by simp only [mF, hlt]; rfl
      rw [hmF]
      have htwo2 := heapOf_two (hab := m2) (by rw [h2a]; exact hsb) (by rw [h2b]; exact hsa)
        hown2
      rw [h2a, h2b] at htwo2
      exact ⟨htwo2.trans (hsw hlt).symm, hown2, fun _ => ⟨h2a, h2b⟩, fun h => (by cases h)⟩
  obtain ⟨hmF, hownF, hswF, hkpF⟩ := hF
  refine ⟨mF, mI, hmF, hmI, ?_⟩
  intro label check hmem _ _
  refine .inl ⟨hfz, ?_⟩
  change Core.Expression.eval f (withHeapMaps κ hId ⟨σ, f⟩ mF mI).store check.expr =
    some (HasBool.ttVal f)
  rw [sort_post_expr _ hmem]
  exact eval_sortedPair hops (hfz ▸ dt_mapSepConj) (hfz ▸ dt_mapSplit) hupd (dt_pointsTo hfz)
    withHeapMaps_h withHeapMaps_old ((withHeapMaps_other hna hoa).trans ha)
    ((withHeapMaps_other hnb hob).trans hb) hab hsa hsb hownF hswF hkpF

/-- **`SortPair` meets its contract on the fragment it owns**, under total correctness: from a
    fragment that `owns` describes, a cell at `a` and one at `b`, every run of the body
    terminates with valid assertions, and ends with a fragment that `swapped` and `kept`
    describe, the two cells sorted (`Separation.Procedure.contractSepTripleTotal`). -/
theorem sort_meets_sep_contract_total :
    Separation.Procedure.contractSepTripleTotal sortAST testParams κ hId "SortPair"
      (fun _ => sortFrag) := by
  refine ⟨sortProc, sort_find,
    Core.Procedure.forall_instance_of_typeArgs_nil sort_mono ⟨by native_decide, ?_⟩⟩
  rw [sort_proc_body]
  intro H₀
  rw [factory_sort]
  -- For each ghost value, the triple of `sort_sep`; leaving the body's block drops `x` and `y`.
  exact SeparationTotal.Triple.consequence π
    (SeparationTotal.Triple.block π (P := GPre H₀) (Q := GPost H₀)
      (SeparationTotal.Triple.exists π fun g => by
        have h := sort_sep (ca := g.1.ca) (cb := g.1.cb) (ho := g.1.ho) (fz := g.1.fz)
          (lt := g.1.lt) g.2.1
        rw [sort_body_eq] at h
        exact h) (sort_leave H₀)) (sort_entry H₀) (sort_exit H₀)

/-- **`SortPair` meets its contract on the fragment it owns**, under partial correctness
    (`Separation.Procedure.contractSepTriple`), proved with the partial rules from
    `sort_sep_partial`. -/
theorem sort_meets_sep_contract :
    Separation.Procedure.contractSepTriple sortAST testParams κ hId "SortPair"
      (fun _ => sortFrag) := by
  refine ⟨sortProc, sort_find,
    Core.Procedure.forall_instance_of_typeArgs_nil sort_mono ⟨by native_decide, ?_⟩⟩
  rw [sort_proc_body]
  intro H₀
  rw [factory_sort]
  exact Separation.Triple.consequence π
    (Separation.Triple.block π (P := GPre H₀) (Q := GPost H₀)
      (Separation.Triple.exists π fun g => by
        have h := sort_sep_partial (ca := g.1.ca) (cb := g.1.cb) (ho := g.1.ho) (fz := g.1.fz)
          (lt := g.1.lt) g.2.1
        rw [sort_body_eq] at h
        exact h) (sort_leave H₀)) (sort_entry H₀) (sort_exit H₀)

/-! ## `SortPair` meets its whole-heap contract -/

/-- `SortPair`'s contract is the whole-heap contract of its `spec separation(h)`. -/
private theorem sort_spec : sortProc.spec =
    Core.SeparationSpec.separationSpec Core.valueLoc "SortPair" hId .int cellTy
      noneE sortReqs sortEns := by
  native_decide

/-- `SortPair`'s inputs. -/
private theorem sort_inputs :
    sortProc.header.inputs.toList = [(aId, .int), (bId, .int), (hId, heapTy)] := by
  native_decide
/-- `SortPair`'s outputs. -/
private theorem sort_outputs : sortProc.header.outputs.toList = [(hId, heapTy)] := by
  native_decide

/-- `dtFactory` resolves `Bool.And` to Core's conjunction. -/
private theorem dt_boolAnd :
    dtFactory["Bool.And"]? = some (Lambda.boolAndFunc (T := Core.CoreLParams)).func :=
  Core.Program.factoryBeforeProcedure_getElem?_of_core _ _ Core.coreFactory_boolAnd

/-- The clauses of `SortPair`'s `spec separation(h)` read `h` and `old h` as heaps. -/
private theorem sort_clauses : SeparationClausesWF κ hId
    (Core.SeparationSpec.joinClauses "SortPair_requires_0" Core.valueLoc sortReqs).2.expr
    (Core.SeparationSpec.joinClauses "SortPair_ensures_0" Core.valueLoc sortEns).2.expr := by
  have hP : (Core.SeparationSpec.joinClauses "SortPair_requires_0" Core.valueLoc
      sortReqs).2.expr = ownsFragE := by native_decide
  have hQ : (Core.SeparationSpec.joinClauses "SortPair_ensures_0" Core.valueLoc
      sortEns).2.expr = sortedPairE := by native_decide
  rw [hP, hQ]
  refine ⟨by native_decide, ?_, ?_, ?_, ?_⟩
  · show (ownsFragE.freeVars.all fun p => p.1 != hId ||
      p.2 == some (Core.SeparationSpec.heapTy .int cellTy)) = true
    native_decide
  · show (ownsFragE.freeVars.all fun p => p.1 != Core.CoreIdent.mkOld hId.name) = true
    native_decide
  · show (sortedPairE.freeVars.all fun p => p.1 != hId ||
      p.2 == some (Core.SeparationSpec.heapTy .int cellTy)) = true
    native_decide
  · show (sortedPairE.freeVars.all fun p => p.1 != Core.CoreIdent.mkOld hId.name ||
      p.2 == some (Core.SeparationSpec.heapTy .int cellTy)) = true
    native_decide

/-- `SortPair`'s header and body fit its `spec separation(h)`. -/
private theorem sort_header : SeparationHeaderWF κ hId [] sortProc where
  input := by rw [sort_inputs]; simp
  inout := by native_decide
  inputTy ty h := by
    rw [sort_inputs] at h
    simp only [aId, bId, hId, List.mem_cons, Prod.mk.injEq, Lambda.Identifier.mk.injEq,
      String.reduceEq, false_and, true_and, List.not_mem_nil, or_false, false_or] at h
    subst h; rfl
  outputTy ty h := by
    rw [sort_outputs] at h
    simp only [List.mem_cons, Prod.mk.injEq, true_and, List.not_mem_nil, or_false] at h
    subst h; rfl
  oldFresh := by unfold Core.Procedure.Header.oldNamesFresh; native_decide
  keepsOld bss b h := by
    rw [sort_proc_body] at h
    cases h
    native_decide
  keepsOldCFG _ _ h := by
    rw [sort_proc_body] at h
    cases h
  keepsPre bss b h := by
    rw [sort_proc_body] at h
    cases h
    native_decide
  keepsPreCFG _ _ h := by
    rw [sort_proc_body] at h
    cases h
  oldsInout := by simp
  keepsOlds _ _ _ := by simp
  keepsOldsCFG _ _ _ := by simp

/-- **`SortPair` meets its whole-heap contract**, under total correctness: from a heap that
    splits into a cell at `a`, a cell at `b` and a rest, every run of the body terminates with
    valid assertions and ends with a heap that splits into the two cells sorted and the same
    rest (`Hoare.Procedure.contractTripleTotal`). It follows from
    `sort_meets_sep_contract_total` by
    `Separation.Procedure.contractTripleTotal_of_contractSepTripleTotal`. -/
theorem sort_meets_contract_total :
    Core.Logic.Hoare.Procedure.contractTripleTotal sortAST testParams "SortPair" :=
  Separation.Procedure.contractTripleTotal_of_contractSepTripleTotal (m := Core.valueLoc)
    (reqs := sortReqs) (ens := sortEns) (factory_sort ▸ dt_mapSepConj)
    (factory_sort ▸ dt_mapSplit) (factory_sort ▸ dt_boolAnd) sort_clauses
    (fun proc₀ hfind => by
      rw [show sortAST.findProcByString? "SortPair" = some sortProc from sort_find] at hfind
      cases hfind
      exact Core.Procedure.forall_instance_of_typeArgs_nil sort_mono ⟨sort_spec, sort_header⟩)
    sort_meets_sep_contract_total

/-- **`SortPair` meets its whole-heap contract**, under partial correctness
    (`Hoare.Procedure.contractTriple`), from `sort_meets_sep_contract` by the partial bridge
    (`Separation.Procedure.contractTriple_of_contractSepTriple`). -/
theorem sort_meets_contract :
    Core.Logic.Hoare.Procedure.contractTriple sortAST testParams "SortPair" :=
  Separation.Procedure.contractTriple_of_contractSepTriple (m := Core.valueLoc)
    (reqs := sortReqs) (ens := sortEns) (factory_sort ▸ dt_mapSepConj)
    (factory_sort ▸ dt_mapSplit) (factory_sort ▸ dt_boolAnd) sort_clauses
    (fun proc₀ hfind => by
      rw [show sortAST.findProcByString? "SortPair" = some sortProc from sort_find] at hfind
      cases hfind
      exact Core.Procedure.forall_instance_of_typeArgs_nil sort_mono ⟨sort_spec, sort_header⟩)
    sort_meets_sep_contract

end Strata.SeparationWithControlFlowTest
