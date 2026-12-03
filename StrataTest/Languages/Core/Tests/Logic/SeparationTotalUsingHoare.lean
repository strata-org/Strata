/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import StrataTest.Languages.Core.Tests.Logic.HoareUtils
import Strata.Languages.Core.Logic.SeparationUsingMapHeapLogic
import Strata.Languages.Core.Logic.SeparationUsingMapHeapPrelude
import Strata.Languages.Core.Logic.SeparationUsingMapHeapPreludeProps
import Strata.Languages.Core.Logic.HoareCallAssign
import Strata.Languages.Core.Analysis.ProcedureCorrectnessProps
import Strata.Languages.Core.ProgramProps
import StrataTest.Languages.Core.Tests.Logic.SeparationUtils

open Imperative
open StrataDDM (Program)

namespace Strata.SeparationTotalUsingHoareTest

open HoareUtils
open Core.Logic
open Core.Logic.Separation hiding Triple LocalTriple
open Core.Logic.SeparationTotal hiding Triple LocalTriple
open Strata.Util (Heap PCM)
open Strata.SeparationUtils
open Core.Logic.SeparationUsingMapHeapPrelude (aId hId hOldId xId tvK tvT cellTyAt heapTyAt
  cellHeap ShapeMd PreludeProcs input_val)

/-- The program, without the prelude it uses.  It comes first in the file: the translation
    records the byte offsets of its statements in their metadata, which the bodies below spell
    out with `loc`, so an edit above it moves them (the prelude's statements carry offsets in
    `SeparationUsingMapHeapPrelude.lean`). -/
private def swapPgm : Program :=
#strata
program Core;

// What `Swap` uses from the prelude, declared for the parser; `withPrelude` replaces these by
// the prelude's declarations. A `#strata` program cannot import another program's declarations;
// if StrataDDM gains such an `import`, these declarations can be replaced by importing the
// prelude.
type Cell (K : Type, T : Type);
type Option (a : Type);
function None<a>() : Option a;
function singleton<K, T>(m : Map K (Option (Cell K T)), x : K) : bool;
function pointsTo<K, T>(m : Map K (Option (Cell K T)), x : K, v : Option (Cell K T)) : bool;

procedure Swap(a : int, b : int, inout h : Map int (Option (Cell int string)))
spec {
  // (a |-> _ * b |-> _) * true
  requires [owns]: Map.sepConj(h,
    fun hab : Map int (Option (Cell int string)) => Map.sepConj(hab,
      fun ha : Map int (Option (Cell int string)) => singleton(ha, a),
      fun hb : Map int (Option (Cell int string)) => singleton(hb, b), None()),
    fun hr : Map int (Option (Cell int string)) => true, None());
  // old(h) is (a |-> _ * b |-> _) * R, and h is (a |-> old(h)[b] * b |-> old(h)[a]) * R
  ensures [swapped]: exists hr : Map int (Option (Cell int string)) ::
    Map.sepConj(old(h),
      fun hab : Map int (Option (Cell int string)) => Map.sepConj(hab,
        fun ha : Map int (Option (Cell int string)) => singleton(ha, a),
        fun hb : Map int (Option (Cell int string)) => singleton(hb, b), None()),
      fun r : Map int (Option (Cell int string)) => r == hr, None()) &&
    Map.sepConj(h,
      fun hab : Map int (Option (Cell int string)) => Map.sepConj(hab,
        fun ha : Map int (Option (Cell int string)) => pointsTo(ha, a, old(h)[b]),
        fun hb : Map int (Option (Cell int string)) => pointsTo(hb, b, old(h)[a]), None()),
      fun r : Map int (Option (Cell int string)) => r == hr, None());
}
{
  var x : Option (Cell int string);
  call MapHeap.Load(a, h, out x);
  var y : Option (Cell int string);
  call MapHeap.Load(b, h, out y);
  call MapHeap.Store(a, y, inout h);
  call MapHeap.Store(b, x, inout h);
};

#end

open Strata.Logic.Separation (star lift)

/-- `Swap` after the prelude (`Core.Logic.SeparationUsingMapHeapPrelude`), type-checked. -/
private def swapAST : Core.Program :=
  match Core.typeCheck { Core.VerifyOptions.default with verbose := .quiet }
      (eraseProgLocs (SeparationUsingMapHeapPrelude.withPrelude
        (TransM.run Inhabited.default (translateProgram swapPgm)).fst)) with
  | .ok p => p
  | .error _ => default


/-! # Swapping two heap cells through calls, with a frame

The heap is a `Map int (Option (Cell int string))`, where `Cell K T` is a datatype of addresses
(`Addr`)
and data of type `T` (`Data`), and a cell holding `None()` is unallocated. `Swap` keeps the heap in
its `inout` variable `h` and swaps the cells at the addresses `a` and `b` through two procedures:
`MapHeap.Load` reads a cell and `MapHeap.Store` writes one. Both require the cell to be allocated
(`h[a] != None()`), which every call checks as an assertion. The datatypes, the functions
`singleton` and `pointsTo`, and `MapHeap.Load` and `MapHeap.Store` come from the prelude
`Core.Logic.SeparationUsingMapHeapPrelude`, which `withPrelude` puts before `Swap`. The functions
and procedures of the prelude are polymorphic in the data type `T`, and `Swap` uses them at
`string`.

The functions every procedure sees are Core's, those of the datatypes `Cell` and `Option`,
their constructors among them, and `singleton` and `pointsTo`
(`Core.Program.factoryBeforeProcedure`): `dtFactory`. The heap kind
`κ` reads the heap with the model's interpretation of `None` as the unallocated value.

- `preludeProcs` records that the program holds the prelude's `MapHeap.Load` and `MapHeap.Store`
  (`SeparationUsingMapHeapPrelude.PreludeProcs`), which gives
  `load_meets_contract_total` and `store_meets_contract_total`, the contracts of `MapHeap.Load` and
  `MapHeap.Store` under total correctness at every data type `T`, and `load_call_local` and
  `store_call_local`, which show that each call is a local action
  (`Core.Logic.SeparationTotal.LocalTriple`): from a heap fragment that allocates the cell, the
  call runs, its precondition holds, and it reads or writes only that cell
  (`Core.Logic.SeparationUsingMapHeapPreludeProps`).
- `swap_sep` proves, in separation logic, that from a fragment holding exactly `ca` at `a` and
  `cb` at `b`, the body terminates with valid assertions, ending with the fragment holding `cb`
  at `a` and `ca` at `b`.
- `swap_frame` adds, by the frame rule (`SeparationTotal.Triple.frame`), any fragment disjoint
  from the two cells, and `swap_keeps_other_cells` reads that as a Core total-correctness triple
  over
  the whole heap: the body swaps the two cells and leaves a cell at a third address `c` alone.

The proof never says what the body does at `c`: the frame rule gives it.

`Swap`'s own contract states the separating conjunctions with `Map.sepConj(h, P1, P2, d)`, a
function of `Core.Factory` whose axiom defines it as a split of `h` by `Map.split` into maps
satisfying the predicates `P1` and `P2`: `owns` says that the heap is `(a ↦ _ ∗ b ↦ _) ∗ true`,
nesting `Map.sepConj`, which makes `a` and `b` distinct,
and `swapped` that the entry heap `old(h)` is `(a ↦ _ ∗ b ↦ _) ∗ R` and the final heap
`(a ↦ old(h)[b] ∗ b ↦ old(h)[a]) ∗ R` (with `pointsTo`), the rest `R` named by an existential
over both conjunctions.
`swap_meets_contract_total` proves this contract under total correctness, from `swap_frame`
with the rest as the frame; `SeparationUtils.lean` reads the two formulas through
their denotation.

Facts about the translated program (its bodies, signatures and contract clauses) use
`native_decide`: the translation is `partial`, so the kernel cannot reduce it.
-/

private abbrev π : String → Option Core.Procedure := swapAST.findProcByString?

private def h2Id : Core.Expression.Ident := ⟨"h2", ()⟩

/-! ## The heap -/

/-- The heap of the program: maps from integer addresses to `Option (Cell int string)`, a cell
    holding `None()` being unallocated. -/
private noncomputable abbrev κ : HeapKind := strHeap

/-! ## The polymorphic procedures `MapHeap.Load` and `MapHeap.Store`

`MapHeap.Load<K, T>` and `MapHeap.Store<K, T>` are, up to the types `K` of addresses and `T`
of cell data, `loadShape K T` and `storeShape K T` (`Core.Logic.SeparationUsingMapHeapPrelude`). The
metadata of their clauses and
statements is read off the translated program. -/

/-- The first precondition of the procedure `n`. -/
private def preOf (n : String) : Core.Procedure.Check :=
  ((procOf swapAST n).spec.preconditions.toList.head?.map (·.2)).getD default
/-- The first postcondition of the procedure `n`. -/
private def postOf (n : String) : Core.Procedure.Check :=
  ((procOf swapAST n).spec.postconditions.toList.head?.map (·.2)).getD default
/-- The metadata of the first statement of the procedure `n`, when it is an assignment. -/
private def cmdMdOf (n : String) : MetaData Core.Expression :=
  match bodyOf swapAST n with
  | .cmd (.cmd (.set _ _ md)) :: _ => md
  | _ => #[]

/-- The metadata of the procedure `n`. -/
private def shapeMdOf (n : String) : ShapeMd := ⟨preOf n, postOf n, cmdMdOf n⟩

/-- The body of `Swap`. -/
private abbrev swapBody : Core.Statements :=
  [Core.Statement.init xId cellLTy .nondet (loc 3174 3207)] ++
  ([Core.Statement.call "MapHeap.Load" (some [.forAll [] .int, .forAll [] dataTy])
    (loadArgs aId xId)
      (loc 3210 3241)] ++
  ([Core.Statement.init yId cellLTy .nondet (loc 3244 3277)] ++
  ([Core.Statement.call "MapHeap.Load" (some [.forAll [] .int, .forAll [] dataTy])
    (loadArgs bId yId)
      (loc 3280 3311)] ++
  ([Core.Statement.call "MapHeap.Store" (some [.forAll [] .int, .forAll [] dataTy])
    (storeArgs aId yId)
    (loc 3314 3348)] ++
   [Core.Statement.call "MapHeap.Store" (some [.forAll [] .int, .forAll [] dataTy])
     (storeArgs bId xId)
    (loc 3351 3385)]))))

/-- The translated body of `Swap` is `swapBody`. -/
private theorem swap_body_eq : bodyOf swapAST "Swap" = swapBody := by native_decide

/-! ## The functions the procedures see -/

/-- The functions `MapHeap.Load` sees: Core's, and those of `Cell` and `Option`. -/
private abbrev dtFactory : Lambda.Factory Core.CoreLParams :=
  swapAST.factoryBeforeProcedure "MapHeap.Load"

/-- A procedure whose declarations before it are `MapHeap.Load`'s and procedures sees the functions
    `MapHeap.Load` sees: a procedure adds no function. -/
private theorem factory_eq (name : String)
    (h : swapAST.declsBeforeProcedure name =
      swapAST.declsBeforeProcedure "MapHeap.Load" ++ (swapAST.declsBeforeProcedure name).drop 4)
    (hprocs : ((swapAST.declsBeforeProcedure name).drop 4).all (·.kind == .proc)) :
    swapAST.factoryBeforeProcedure name = dtFactory := by
  unfold Core.Program.factoryBeforeProcedure
  rw [h, List.foldl_append, foldl_addToRuntimeFactory_procs _ _ hprocs]
  rfl

/-- `MapHeap.Store` sees `dtFactory`. -/
private theorem factory_store : swapAST.factoryBeforeProcedure "MapHeap.Store" = dtFactory :=
  factory_eq _ (by native_decide) (by native_decide)

/-- `dtFactory` resolves `Bool.Not` to Core's negation. -/
private theorem dt_boolNot :
    dtFactory["Bool.Not"]? = some (Lambda.boolNotFunc (T := Core.CoreLParams)).func :=
  Core.Program.factoryBeforeProcedure_getElem?_of_core _ _ Core.coreFactory_boolNot

/-- `dtFactory` has the functions a heap command needs. -/
private theorem dt_heapFactory : HeapFactory dtFactory :=
  heapFactory_before _ _

/-- `dtFactory` has `Option`'s constructors, so the axioms of the datatype (constructors are
    disjoint and injective) constrain every model of it: `None()` and `Some(c)` differ. -/
example : (dtFactory["None"]?.map (·.isConstr), dtFactory["Some"]?.map (·.isConstr)) =
    (some true, some true) := by native_decide

/-- The runtime factory's functions are `dtFactory`. -/
private abbrev PinnedDt (ρ : Env Core.Expression) : Prop := ρ.factory.factory = dtFactory

/-- `Swap`'s program holds the prelude's `MapHeap.Load` and `MapHeap.Store`, which see
    `dtFactory`. -/
private def preludeProcs : PreludeProcs swapAST testParams dtFactory where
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

/-- **`MapHeap.Load` meets its total-correctness contract**: at every type `T` of cell data,
    `x := h[a]` runs and ends with `x == h[a]`. -/
theorem load_meets_contract_total :
    Core.Logic.Hoare.Procedure.contractTripleTotal swapAST testParams "MapHeap.Load" :=
  preludeProcs.load_meets_contract_total

/-- **`MapHeap.Store` meets its total-correctness contract**: at every type `T` of cell data,
    `h := h[a := v]` runs and ends with `h == old(h)[a := v]`. -/
theorem store_meets_contract_total :
    Core.Logic.Hoare.Procedure.contractTripleTotal swapAST testParams "MapHeap.Store" :=
  preludeProcs.store_meets_contract_total

/-! ## `Swap` in separation logic -/

section Assertions

variable (ia ib : Int) (ca cb : Lambda.SemValue) (ho : Option Core.Expression.Val)
  (fz : Core.Expression.Factory)

/-- `a` and `b` hold the addresses `ia` and `ib`, `old h` holds `ho`, `ca` and `cb` are the
    values of allocated cells, and the runtime factory is `fz`. -/
private abbrev Addrs (ρ : Env Core.Expression) : Prop :=
  (ρ.store aId = some (intOf ρ.factory ia) ∧ ρ.store bId = some (intOf ρ.factory ib) ∧
    ρ.store hOldId = ho) ∧ AllocVal ρ ca ∧ AllocVal ρ cb ∧ ρ.factory = fz

/-- At entry: the fragment holds `ca` at `ia` and `cb` at `ib`. -/
private abbrev S0 : HAssn Int := fun ρ H => Addrs ia ib ca cb ho fz ρ ∧ H = two ia ca ib cb

/-- After `var x`: `x` holds a cell. -/
private abbrev S1 : HAssn Int := fun ρ H => S0 ia ib ca cb ho fz ρ H ∧ ∃ j, XIs
  (cellVal ρ.factory j) ρ

/-- After `call MapHeap.Load(a, h, out x)`: `x` holds `ca`. -/
private abbrev S2 : HAssn Int := fun ρ H => S0 ia ib ca cb ho fz ρ H ∧ XIs ca ρ

/-- After `var y`: `y` holds a cell. -/
private abbrev S3 : HAssn Int := fun ρ H => S2 ia ib ca cb ho fz ρ H ∧ ∃ j, YIs
  (cellVal ρ.factory j) ρ

/-- After `call MapHeap.Load(b, h, out y)`: `y` holds `cb`. -/
private abbrev S4 : HAssn Int := fun ρ H => S2 ia ib ca cb ho fz ρ H ∧ YIs cb ρ

/-- After `call MapHeap.Store(a, y, inout h)`: the fragment holds `cb` at both cells. -/
private abbrev S5 : HAssn Int := fun ρ H =>
  (Addrs ia ib ca cb ho fz ρ ∧ XIs ca ρ) ∧ H = two ia cb ib cb

/-- At exit: the cells are swapped. -/
private abbrev S6 : HAssn Int := fun ρ H => Addrs ia ib ca cb ho fz ρ ∧ H = two ia cb ib ca

end Assertions

/-- **`Swap` in separation logic**: from a fragment holding exactly the allocated cells `ca`
    at `ia` and `cb` at `ib`, two distinct addresses, the body terminates with valid
    assertions, every call's precondition included, ending with the fragment holding `cb` at
    `ia` and `ca` at `ib`. -/
theorem swap_sep {ia ib : Int} {ca cb : Lambda.SemValue} {ho : Option Core.Expression.Val}
    {fz : Core.Expression.Factory} (hab : ia ≠ ib) :
    SeparationTotal.Triple π testParams (HeapAt κ hId) dtFactory (S0 ia ib ca cb ho fz)
      (bodyOf swapAST "Swap")
      (S6 ia ib ca cb ho fz) := by
  rw [swap_body_eq]
  refine SeparationTotal.Triple.seq π (Q := S1 ia ib ca cb ho fz) ?_
    (SeparationTotal.Triple.seq π (Q := S2 ia ib ca cb ho fz) ?_
    (SeparationTotal.Triple.seq π (Q := S3 ia ib ca cb ho fz) ?_
    (SeparationTotal.Triple.seq π (Q := S4 ia ib ca cb ho fz) ?_
    (SeparationTotal.Triple.seq π (Q := S5 ia ib ca cb ho fz) ?_ ?_ (by covered)) (by covered))
      (by covered))
      (by covered)) (by covered)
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
      (keep hrest).trans hO⟩, hc⟩, hH⟩, (keep hrest).trans hx⟩,
      j, hnew⟩
  · -- `call MapHeap.Load(b, h, out y)` reads `cb`.
    refine SeparationTotal.Triple.of_local π (preludeProcs.load_call_local (x := yId) rfl
      (by simp [yId, hId]) rfl
      (fun ρ H ⟨⟨⟨⟨⟨_, hb, _⟩, _⟩, hH⟩, _⟩, _⟩ => ⟨ib, hb, by simp [hH, two, hab.symm]⟩)
      (fun ρ H ⟨_, hy⟩ => hy) ?_)
    rintro ρ H a c σ' ⟨⟨⟨⟨⟨ha, hb, hO⟩, hc⟩, hH⟩, hx⟩, _⟩ hb' hcb ⟨_, hnew, hrest⟩
    obtain rfl := addr_eq hb' hb
    refine ⟨⟨⟨⟨⟨(keep hrest).trans ha, (keep hrest).trans hb,
      (keep hrest).trans hO⟩, hc⟩, hH⟩, (keep hrest).trans hx⟩,
      ?_⟩
    show σ' yId = _
    rw [hnew]
    rw [hH] at hcb
    simp only [two, hab.symm, ↓reduceIte, Option.some.injEq] at hcb
    rw [hcb]
  · -- `call MapHeap.Store(a, y, inout h)` writes `cb` at `ia`.
    refine SeparationTotal.Triple.of_local π (preludeProcs.store_call_local rfl rfl
      (fun ρ H ⟨⟨⟨⟨⟨ha, _⟩, _⟩, hH⟩, _⟩, _⟩ => ⟨ia, ha, by simp [hH, two]⟩)
      (fun ρ H ⟨⟨⟨⟨_, _, hcb, _⟩, _⟩, _⟩, hy⟩ => by
        obtain ⟨y, rfl, -⟩ := hcb
        exact ⟨y, hy⟩) ?_)
    rintro ρ H a b σ' u ⟨⟨⟨⟨⟨ha, hb, hO⟩, hc⟩, hH⟩, hx⟩, hy⟩ ha' hy' ⟨_, _, hrest⟩
    obtain rfl := addr_eq ha' ha
    have hcell := cellOf_alloc hc.2.1 (Option.some.inj (hy'.symm.trans hy))
    exact ⟨⟨⟨⟨(keep hrest).trans ha, (keep hrest).trans hb,
      (keep hrest).trans hO⟩, hc⟩, (keep hrest).trans hx⟩,
      by rw [hcell, hH, two_write_left]⟩
  · -- `call MapHeap.Store(b, x, inout h)` writes `ca` at `ib`.
    refine SeparationTotal.Triple.of_local π (preludeProcs.store_call_local rfl rfl
      (fun ρ H ⟨⟨⟨⟨_, hb, _⟩, _⟩, _⟩, hH⟩ => ⟨ib, hb, by simp [hH, two, hab.symm]⟩)
      (fun ρ H ⟨⟨⟨_, hca, _⟩, hx⟩, _⟩ => by
        obtain ⟨y, rfl, -⟩ := hca
        exact ⟨y, hx⟩) ?_)
    rintro ρ H a b σ' u ⟨⟨⟨⟨ha, hb, hO⟩, hc⟩, hx⟩, hH⟩ hb' hx' ⟨_, _, hrest⟩
    obtain rfl := addr_eq hb' hb
    have hcell := cellOf_alloc hc.1 (Option.some.inj (hx'.symm.trans hx))
    exact ⟨⟨⟨(keep hrest).trans ha, (keep hrest).trans hb,
      (keep hrest).trans hO⟩, hc⟩,
      by rw [hcell, hH, two_write_right hab]⟩

/-! ## The frame -/

/-- **`Swap` with a frame** (`SeparationTotal.Triple.frame`): a fragment the body does not own,
    disjoint from the two cells, satisfies at exit whatever it satisfied at entry. -/
theorem swap_frame {ia ib : Int} {ca cb : Lambda.SemValue} {ho : Option Core.Expression.Val}
    {fz : Core.Expression.Factory} (hab : ia ≠ ib)
    (F : Heap Int Lambda.SemValue → Prop) :
    SeparationTotal.Triple π testParams (HeapAt κ hId) dtFactory
      (star (S0 ia ib ca cb ho fz) (lift F))
      (bodyOf swapAST "Swap") (star (S6 ia ib ca cb ho fz) (lift F)) :=
  SeparationTotal.Triple.frame π F (swap_sep hab)

/-- **`Swap` swaps two cells and leaves a third alone**, as a Core total-correctness triple
    over the whole heap: every run terminates with valid assertions, and the frame holds the
    rest of the heap, so the cell at a third address `ic` keeps its contents `w`. -/
theorem swap_keeps_other_cells {ia ib ic : Int} {ca cb : Lambda.SemValue}
    {ho : Option Core.Expression.Val} {fz : Core.Expression.Factory} {w : Option Lambda.SemValue}
    (hab : ia ≠ ib)
    (hca : ic ≠ ia) (hcb : ic ≠ ib) :
    Core.Logic.HoareTotal.Triple π testParams
      (fun ρ => PinnedDt ρ ∧ ρ.factory = fz ∧
        (ρ.store aId = some (intOf ρ.factory ia) ∧ ρ.store bId = some (intOf ρ.factory ib) ∧
          ρ.store hOldId = ho) ∧
        ∃ H, HeapAt κ hId ρ H ∧ H ia = some ca ∧ H ib = some cb ∧ H ic = w)
      (bodyOf swapAST "Swap")
      (fun ρ => ∃ H, HeapAt κ hId ρ H ∧ H ia = some cb ∧ H ib = some ca ∧ H ic = w)
      (factory := dtFactory) := by
  refine Core.Logic.HoareTotal.consequence π testParams
    (SeparationTotal.Triple.to_hoareTotal π
      (swap_frame (ca := ca) (cb := cb) (ho := ho) (fz := fz) hab fun H => H ic = w)) ?_ ?_
  · -- Split the heap into the two cells and the rest.
    rintro ρ ⟨hp, hfz, haddr, H, hH, h1, h2, h3⟩
    refine ⟨hp, H, hH, two ia ca ib cb, fun k => if k = ia ∨ k = ib then none else H k,
      fun k => ?_, funext fun k => ?_,
      ⟨⟨haddr, allocVal_of_heapAt hH h1, allocVal_of_heapAt hH h2, hfz⟩, rfl⟩, ?_⟩
    · by_cases hk : k = ia ∨ k = ib
      · exact .inr (by simp [hk])
      · exact .inl (by simp only [two]; grind)
    · show (two ia ca ib cb k).or (if k = ia ∨ k = ib then none else H k) = H k
      simp only [two]
      by_cases hka : k = ia
      · subst hka; simp [h1]
      · by_cases hkb : k = ib
        · subst hkb; simp [hka, h2]
        · simp [hka, hkb]
    · show (if ic = ia ∨ ic = ib then none else H ic) = w
      simp [hca, hcb, h3]
  · -- The two cells are swapped, and the frame keeps the cell at `ic`.
    rintro ρ ⟨_, _, hH, H₁, H₂, hd, rfl, ⟨_, rfl⟩, hF⟩
    refine ⟨_, hH, ?_, ?_, ?_⟩ <;> show (two ia cb ib ca _).or (H₂ _) = _
    · simp [two]
    · simp [two, hab.symm]
    · simp only [two, hca, hcb, ite_false, Option.none_or]; exact hF

/-! ## `Swap` meets its separation-logic contract

`Swap`'s contract states separating conjunctions with `Map.sepConj`: its precondition `owns`
says that the heap held at `h` splits into a fragment `hab` and a rest, and `hab` splits in turn
into a fragment allocating exactly `a` and one allocating exactly `b`, so the addresses differ
without a separate precondition; and its postcondition `swapped` says that the final heap splits
into the swapped fragment and the same rest `hr` as the entry heap `old(h)`. The rest is named
once in the postcondition, by an existential over both conjunctions, so no ghost parameter is
needed. Each cell is the prelude's function `singleton(m, x)`, which says that `m` allocates
exactly `x`, or `pointsTo(m, x, v)`, which also says that it holds `v` there; a model interprets
each as its body (`singleton_iff`, `pointsTo_iff`).
`swap_meets_contract_total` proves the contract under total correctness: `swap_frame` with
the rest as the frame, read back and forth through `Map.sepConj` and `Map.split` with
`mapSepConj_iff_split` and `mapSplit_opInterp`. -/

/-- `Swap`'s one precondition is `owns`. -/
private theorem swap_pre_exprs : ((procOf swapAST "Swap").spec.preconditions.toList.map
    (·.2.expr)) = [ownsE] := by native_decide

/-- `Swap` ensures `swapped`. -/
private theorem swap_post_expr :
    ∀ lc ∈ (procOf swapAST "Swap").spec.postconditions.toList, lc.2.expr = swappedE := by
  native_decide

/-- `Swap`'s one postcondition is `swapped`. -/
private theorem swap_post_exprs : ((procOf swapAST "Swap").spec.postconditions.toList.map
    (·.2.expr)) = [swappedE] := by native_decide

/-- The Boolean connectives of a runtime factory over `dtFactory`. -/
private theorem dt_bool_ops {f : Core.Expression.Factory} (hF : f.factory = dtFactory) :
    BoolOps f :=
  boolOps_before hF

/-- `Swap`'s procedure. -/
private abbrev swapProc : Core.Procedure := procOf swapAST "Swap"

/-- `Swap` is found by name. -/
private theorem swap_find : π "Swap" = some swapProc := by native_decide
/-- The translated body of `Swap`, as a procedure body. -/
private theorem swap_proc_body : swapProc.body = .structured swapBody false := by native_decide
/-- `Swap` has no type parameters. -/
private theorem swap_mono : swapProc.header.typeArgs = [] := by native_decide
/-- `Swap` sees `dtFactory`. -/
private theorem factory_swap : swapAST.factoryBeforeProcedure "Swap" = dtFactory :=
  factory_eq _ (by native_decide) (by native_decide)
/-- `Swap`'s body declares `x` and `y`. -/
private theorem swap_defined :
    Block.definedVars (P := Core.Expression) (C := Core.Command) swapBody true = [xId, yId] := by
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

/-- A cell a heap allocates reads off the map holding it. -/
private theorem sel_of_heapOf {f : Core.Expression.Factory}
    {m : Lambda.TyDenote f.model.tcInterp f.tyVarVal heapTy} {k : Int}
    {y : Lambda.TyDenote f.model.tcInterp f.tyVarVal cellTy}
    (h : heapOf f.model (κ.keySort f) (κ.sort f) (κ.key f) (κ.unalloc f) m k = some
      (cellVal f y)) : selI f m k = y := by
  unfold heapOf cellOf at h
  split at h
  · cases h
  · exact (eq_of_heq (Lambda.SemValue.mk.inj (Option.some.inj h)).2.2)

/-- The ghost values of `Swap`'s contract proof: the two addresses, their cells, the rest of
    the heap, the entry heap at `old h`, and the runtime factory. -/
private abbrev Ghost : Type 1 :=
  Int × Int × Lambda.SemValue × Lambda.SemValue × Heap Int Lambda.SemValue ×
    Option Core.Expression.Val × Core.Expression.Factory

/-- What the ghost values say of the entry: the addresses differ, and `old h` holds a map
    that splits into a part `hab` allocating exactly the two addresses, with the two cells, and
    a part `hr` holding the rest. -/
private def GhostOK : Ghost → Prop
  | (ia, ib, ca, cb, Hr, ho, fz) => ia ≠ ib ∧
    ∃ mo hab hr : Lambda.TyDenote fz.model.tcInterp fz.tyVarVal heapTy,
      ho = some (heapVal fz mo) ∧ splitI fz mo hab hr (noneI fz) = true ∧
      selI fz hab ia ≠ noneI fz ∧ selI fz hab ib ≠ noneI fz ∧
      (∀ k, k ≠ ia → k ≠ ib → selI fz hab k = noneI fz) ∧
      ca = cellVal fz (selI fz hab ia) ∧ cb = cellVal fz (selI fz hab ib) ∧
      Hr = heapOf fz.model (κ.keySort fz) (κ.sort fz) (κ.key fz) (κ.unalloc fz) hr

/-- The precondition the ghost values give: the fragment holds the two cells, the rest is
    `Hr`. -/
private def GhostPre : Ghost → Env Core.Expression → Prop
  | (ia, ib, ca, cb, Hr, ho, fz) =>
    Holds (HeapAt κ hId) dtFactory (star (S0 ia ib ca cb ho fz) (lift (· = Hr)))

/-- The postcondition the ghost values give: the cells are swapped, the rest is `Hr`. -/
private def GhostPost : Ghost → Env Core.Expression → Prop
  | (ia, ib, ca, cb, Hr, ho, fz) =>
    Holds (HeapAt κ hId) dtFactory (star (S6 ia ib ca cb ho fz) (lift (· = Hr)))

/-- **`Swap` meets its separation-logic contract**, under total correctness: from a heap that
    allocates the cells at the distinct addresses `a` and `b` (`owns`), every run terminates
    with valid assertions, and ends with a heap made of the swapped cells and the same rest
    of the entry heap (`swapped`). -/
theorem swap_meets_contract_total :
    Core.Logic.Hoare.Procedure.contractTripleTotal swapAST testParams "Swap" := by
  refine Core.Logic.Hoare.Procedure.contractTripleTotal_of_core_typed _ _ _ _ _ swap_find
    swap_proc_body (by native_decide) ?_ (hmono := swap_mono)
  rw [factory_swap]
  refine Core.Logic.HoareTotal.of_storeWF_pre π testParams ?_
  refine Core.Logic.HoareTotal.ghost π testParams (C := GhostOK) (P := GhostPre)
    (Q := GhostPost) ?_ ?_ ?_
  · -- For each ghost value, the frame rule with the rest as the frame.
    rintro ⟨ia, ib, ca, cb, Hr, ho, fz⟩ ⟨hab, -⟩
    refine Core.Logic.HoareTotal.block π testParams ?_ ?_
    · have h := SeparationTotal.Triple.to_hoareTotal π
        (swap_frame (ca := ca) (cb := cb) (ho := ho) (fz := fz) hab (· = Hr))
      rw [swap_body_eq] at h
      exact h
    · -- Leaving the body's block drops `x` and `y`, which the postcondition does not read.
      rintro ρ ⟨hf, H, ⟨mv, hh, hsel⟩, H₁, H₂, hd, hj, ⟨⟨⟨ha, hb, hO⟩, hal⟩, hH1⟩, hr⟩
      have hkeep : ∀ z, z ≠ xId → z ≠ yId →
          dropVars (Block.definedVars (P := Core.Expression) (C := Core.Command) swapBody true)
            ρ.store z = ρ.store z := fun z hx hy => by
        rw [swap_defined]; simp [dropVars, hx, hy]
      refine ⟨hf, H, ⟨mv, (hkeep _ (by decide) (by decide)).trans hh, hsel⟩, H₁, H₂, hd, hj,
        ⟨⟨⟨(hkeep _ (by decide) (by decide)).trans ha, (hkeep _ (by decide) (by decide)).trans hb,
          (hkeep _ (by simp [xId, hOldId, Core.CoreIdent.mkOld, Core.CoreIdent.oldStr])
            (by simp [yId, hOldId, Core.CoreIdent.mkOld, Core.CoreIdent.oldStr])).trans hO⟩, hal⟩,
          hH1⟩, hr⟩
  · -- The entry gives the ghost values: read `owns`.
    rintro ρ ⟨⟨hpre, hfac, hold, hin, -⟩, hwf⟩
    have hops := dt_bool_ops hfac
    obtain ⟨ia, ha⟩ :=
      Core.Logic.Hoare.Procedure.inputAsPredicate_int hwf hin aId (by native_decide)
    obtain ⟨ib, hb⟩ :=
      Core.Logic.Hoare.Procedure.inputAsPredicate_int hwf hin bId (by native_decide)
    obtain ⟨m, hh⟩ := input_val hwf hin hId heapTy (by native_decide) (heapSort ρ.factory)
    -- Each precondition evaluates to `true`.
    have hev : ∀ e, (∃ lc ∈ swapProc.spec.preconditions.toList, lc.2.expr = e) →
        Core.Expression.eval ρ.factory ρ.store e = some (HasBool.ttVal ρ.factory) := by
      rintro e ⟨⟨l, c⟩, hm, rfl⟩
      rcases hpre l c hm (someValuation _) with ⟨_, hex⟩ | ⟨hne, _⟩
      · exact hex
      · exact absurd hfac hne
    obtain ⟨hab, hab', hr, hs, hna, hnb, hown⟩ :=
      owns_of_eval hops (hfac ▸ dt_mapSepConj) (hfac ▸ dt_mapSplit) (dt_singleton hfac) hh ha
        hb (hev ownsE (by native_decide))
    obtain ⟨hd, hj⟩ := (mapSplit_opInterp ρ.factory.model (hfac ▸ dt_mapSplit)
      (κ.keySort ρ.factory) _ (κ.key ρ.factory) (κ.key_surj ρ.factory) m hab' hr
      (κ.unalloc ρ.factory)).mp hs
    have hold' : ρ.store hOldId = some (heapVal ρ.factory m) :=
      (hold hId (by native_decide)).trans hh
    refine ⟨(ia, ib, cellVal ρ.factory (selI ρ.factory hab' ia),
      cellVal ρ.factory (selI ρ.factory hab' ib), heapOf ρ.factory.model _ _ (κ.key ρ.factory)
        (κ.unalloc ρ.factory) hr,
      ρ.store hOldId, ρ.factory), ⟨hab, m, hab', hr, hold', hs, hna, hnb, hown, rfl, rfl, rfl⟩,
      hfac, _, ⟨m, hh, rfl⟩, _, _, hd, hj,
      ⟨⟨⟨ha, hb, rfl⟩, ⟨_, rfl, hna⟩, ⟨_, rfl, hnb⟩, rfl⟩, heapOf_two hna hnb hown⟩, rfl⟩
  · -- The ghost values give `swapped` at exit.
    rintro ⟨ia, ib, ca, cb, Hr, ho, fz⟩ ⟨σ, f⟩
      ⟨hab, mo, hab', hr, rfl, hs₁, hna, hnb, hown, rfl, rfl, rfl⟩
      ⟨hf, H, ⟨m', hh, hsel⟩, H₁, H₂, hd, hj, ⟨⟨⟨ha, hb, hO⟩, -, -, hfz⟩, hH1⟩, rfl⟩
    simp only at hfz hf hh hsel ha hb hO
    subst hfz
    have hops := dt_bool_ops hf
    have hupd : f.factory["update"]? = some Core.mapUpdateFunc.func := hf ▸ dt_heapFactory.update
    -- `mo` holds the two cells of `hab'`.
    obtain ⟨-, hjo⟩ := (mapSplit_opInterp f.model (hf ▸ dt_mapSplit) (κ.keySort f) _ (κ.key f)
      (κ.key_surj f) mo hab' hr
      (κ.unalloc f)).mp hs₁
    have htwo := heapOf_two hna hnb hown
    have hmo : ∀ k, (k = ia ∨ k = ib) → selI f mo k = selI f hab' k := by
      rintro k hk
      apply sel_of_heapOf
      rw [← hjo, htwo]
      rcases hk with rfl | rfl
      · show (two k _ ib _ k).or _ = _
        simp only [two, ↓reduceIte, Option.some_or]
      · show (two ia _ k _ k).or _ = _
        simp only [two, hab.symm, ↓reduceIte, Option.some_or]
    -- The swapped fragment, written over `hab'`.
    let hab2 := Core.updateInterp f.model (intS f) (κ.sort f)
      (Core.updateInterp f.model (intS f) (κ.sort f) hab' ia (selI f mo ib)) ib (selI f mo ia)
    have hsel2 : ∀ k, selI f hab2 k =
        if k = ib then selI f mo ia else if k = ia then selI f mo ib else selI f hab' k := by
      intro k
      show Core.selectInterp f.model (intS f) _ hab2 k = _
      have hin : Core.selectInterp f.model (intS f) (κ.sort f)
          (Core.updateInterp f.model (intS f) (κ.sort f) hab' ia (selI f mo ib)) k =
          if k = ia then selI f mo ib else selI f hab' k :=
        sel_update_int hupd hab' ia (selI f mo ib) k
      erw [sel_update_int hupd, hin]
    have h2a : selI f hab2 ia = selI f mo ib := by rw [hsel2]; simp [hab]
    have h2b : selI f hab2 ib = selI f mo ia := by rw [hsel2]; simp
    have hown2 : ∀ k, k ≠ ia → k ≠ ib → selI f hab2 k = noneI f := fun k hka hkb => by
      rw [hsel2]; simp only [hka, hkb, ↓reduceIte]; exact hown k hka hkb
    have hmoa := hmo ia (.inl rfl)
    have hmob := hmo ib (.inr rfl)
    have htwo2 := heapOf_two (hab := hab2) (by rw [h2a, hmob]; exact hnb)
      (by rw [h2b, hmoa]; exact hna) hown2
    rw [h2a, h2b, hmoa, hmob] at htwo2
    have hs₂ : splitI f m' hab2 hr (noneI f) = true :=
      (mapSplit_opInterp f.model (hf ▸ dt_mapSplit) (κ.keySort f) _ (κ.key f)
        (κ.key_surj f) m' hab2 hr (κ.unalloc f)).mpr
        ⟨by rw [htwo2, ← hH1]; exact hd, by rw [htwo2, ← hH1, hj, hsel]⟩
    intro label check hmem _ _
    refine .inl ⟨hf, ?_⟩
    change Core.Expression.eval f σ check.expr = some (HasBool.ttVal f)
    rw [swap_post_expr _ hmem]
    exact eval_swapped hops (hf ▸ dt_mapSepConj) (hf ▸ dt_mapSplit) hupd (dt_singleton hf)
      (dt_pointsTo hf) hh hO ha hb hab' hab2 hr hab hs₁ hs₂ hna hnb hown (hmoa ▸ hna) (hmob ▸ hnb)
      h2a h2b hown2

end Strata.SeparationTotalUsingHoareTest
