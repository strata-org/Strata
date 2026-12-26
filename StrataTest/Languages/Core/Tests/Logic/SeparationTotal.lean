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

namespace Strata.SeparationTotalTest

open HoareUtils
open Core.Logic
open Core.Logic.Separation hiding Triple LocalTriple
open Core.Logic.SeparationTotal hiding Triple LocalTriple
open Strata.Util (Heap PCM)
open Strata.SeparationUtils
open Core.Logic.SeparationUsingMapHeapPrelude (aId hId hOldId xId tvK tvT cellTyAt heapTyAt
  cellHeap ShapeMd PreludeProcs)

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

// The contract speaks of the fragment of the heap `Swap` owns (a |-> _ * b |-> _); callers
// see it framed over the whole heap.
procedure Swap(a : int, b : int, inout h : Map int (Option (Cell int string)))
spec separation(h) {
  requires [owns]: Map.sepConj(h,
    fun ha : Map int (Option (Cell int string)) => singleton(ha, a),
    fun hb : Map int (Option (Cell int string)) => singleton(hb, b), None());
  ensures [swapped]: Map.sepConj(h,
    fun ha : Map int (Option (Cell int string)) => pointsTo(ha, a, old(h)[b]),
    fun hb : Map int (Option (Cell int string)) => pointsTo(hb, b, old(h)[a]), None());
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

/-- `Swap` after the prelude (`Core.Logic.SeparationUsingMapHeapPrelude`), type-checked. -/
private def swapAST : Core.Program :=
  match Core.typeCheck { Core.VerifyOptions.default with verbose := .quiet }
      (eraseProgLocs (SeparationUsingMapHeapPrelude.withPrelude
        (TransM.run Inhabited.default (translateProgram swapPgm)).fst)) with
  | .ok p => p
  | .error _ => default

/-! # Swapping two heap cells, with a contract about the cells it owns

The heap is a `Map int (Option (Cell int string))`, a cell holding `None()` being unallocated, kept
in
`Swap`'s `inout` variable `h`. `Swap` swaps the cells at the addresses `a` and `b` through the
prelude's procedures `MapHeap.Load` and `MapHeap.Store`, as in `SeparationTotalUsingHoare.lean`, but
its contract, a separation specification (`spec separation(h)`), speaks only of the two cells it
owns: `owns` says that the fragment is `a ↦ _ ∗ b ↦ _`, and `swapped` that it is
`a ↦ old(h)[b] ∗ b ↦ old(h)[a]`. The translation elaborates the contract into one about the
whole heap (`Core.SeparationSpec.separationSpec`), which callers use: the heap splits into such a
fragment and a rest, which the body keeps.

`swap_meets_sep_contract_total` proves that `Swap` meets this contract read on the fragment it
owns, its fragment contract (`Core.SeparationSpec.fragmentSpec`, read by
`Separation.Procedure.contractSepTripleTotal`): from a fragment that `owns` describes,
the body terminates with valid assertions, every call's precondition included, ending with a
fragment that `swapped` describes, whatever disjoint rest of the heap a frame describes.

- `preludeProcs` records that the program holds the prelude's `MapHeap.Load` and `MapHeap.Store`
  (`SeparationUsingMapHeapPrelude.PreludeProcs`), whose calls are local actions
  (`load_call_local`, `store_call_local`).
- `swap_sep` proves, in separation logic, that from a fragment holding exactly `ca` at `a` and
  `cb` at `b`, the body ends with the fragment holding `cb` at `a` and `ca` at `b`.
- `swap_meets_contract_total` derives the whole-heap contract from
  `swap_meets_sep_contract_total`
  (`Separation.Procedure.contractTripleTotal_of_contractSepTripleTotal`).
- `swap_meets_sep_contract_total` reads the fragment of the contract's precondition as such a
  fragment (`ownsFrag_of_eval`), with ghost values for the addresses and the entry fragment
  (`SeparationTotal.Triple.exists`), and the final fragment back as the postcondition
  (`eval_swappedFrag`).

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
  [Core.Statement.init xId cellLTy .nondet (loc 2527 2560)] ++
  ([Core.Statement.call "MapHeap.Load" (some [.forAll [] .int, .forAll [] dataTy])
    (loadArgs aId xId)
      (loc 2563 2594)] ++
  ([Core.Statement.init yId cellLTy .nondet (loc 2597 2630)] ++
  ([Core.Statement.call "MapHeap.Load" (some [.forAll [] .int, .forAll [] dataTy])
    (loadArgs bId yId)
      (loc 2633 2664)] ++
  ([Core.Statement.call "MapHeap.Store" (some [.forAll [] .int, .forAll [] dataTy])
    (storeArgs aId yId)
    (loc 2667 2701)] ++
   [Core.Statement.call "MapHeap.Store" (some [.forAll [] .int, .forAll [] dataTy])
     (storeArgs bId xId)
    (loc 2704 2738)]))))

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


/-! ## `Swap` meets its contract on the fragment it owns -/

/-- The requires clauses of `Swap`'s `spec separation(h)`: `owns`. -/
private abbrev swapReqs : ListMap Core.CoreLabel Core.Procedure.Check :=
  (procOf swapAST "Swap").spec.preconditions.map fun lc =>
    (lc.1, { expr := ownsFragE, md := lc.2.md })
/-- The ensures clauses of `Swap`'s `spec separation(h)`: `swapped`. -/
private abbrev swapEns : ListMap Core.CoreLabel Core.Procedure.Check :=
  (procOf swapAST "Swap").spec.postconditions.map fun lc =>
    (lc.1, { expr := swappedFragE, md := lc.2.md })
/-- `Swap`'s contract about the fragment of the heap it owns. -/
private abbrev swapFrag : Core.Procedure.Spec :=
  Core.SeparationSpec.fragmentSpec Core.valueLoc "Swap" swapReqs swapEns

/-- The fragment contract of `Swap` ensures `swapped`. -/
private theorem swap_post_expr :
    ∀ lc ∈ swapFrag.postconditions.toList, lc.2.expr = swappedFragE := by
  native_decide

/-- The fragment contract of `Swap` requires `owns`. -/
private theorem swap_has_pre :
    ∃ lc ∈ swapFrag.preconditions.toList, lc.2.expr = ownsFragE := by
  native_decide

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

/-- The ghost values of `Swap`'s proof: the two addresses, the runtime factory, the map holding
    exactly the entry fragment, and the value of `old h`. -/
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

/-- **`Swap` meets its contract on the fragment it owns**, under total correctness: from a
    fragment that `owns` describes, a cell at `a` and one at `b`, every run of the body
    terminates with valid assertions, and ends with a fragment that `swapped` describes, the
    two cells swapped (`Separation.Procedure.contractSepTripleTotal`). -/
theorem swap_meets_sep_contract_total :
    Separation.Procedure.contractSepTripleTotal swapAST testParams κ hId "Swap"
      (fun _ => swapFrag) := by
  refine ⟨swapProc, swap_find,
    Core.Procedure.forall_instance_of_typeArgs_nil swap_mono ⟨by native_decide, ?_⟩⟩
  rw [swap_proc_body]
  intro H₀
  rw [factory_swap]
  -- For each ghost value, the triple of `swap_sep`; leaving the body's block drops `x` and `y`.
  refine SeparationTotal.Triple.consequence π
    (SeparationTotal.Triple.block π (P := fun ρ H => ∃ g : {g : Ghost // g.OK H₀},
        S0 g.1.ia g.1.ib g.1.ca g.1.cb g.1.ho g.1.fz ρ H)
      (Q := fun ρ H => ∃ g : {g : Ghost // g.OK H₀},
        S6 g.1.ia g.1.ib g.1.ca g.1.cb g.1.ho g.1.fz ρ H)
      (SeparationTotal.Triple.exists π fun g => by
        have h := swap_sep (ca := g.1.ca) (cb := g.1.cb) (ho := g.1.ho) (fz := g.1.fz) g.2.1
        rw [swap_body_eq] at h
        exact h) ?_) ?_ ?_
  · -- Leaving the block keeps the heap, `a`, `b` and `old h`.
    rintro R ρ ⟨hf, H, ⟨mv, hh, hsel⟩, H₁, H₂, hd, hj, ⟨g, ⟨⟨ha, hb, hO⟩, hal⟩, hH1⟩, hr⟩
    have hkeep : ∀ z, z ≠ xId → z ≠ yId →
        dropVars (Block.definedVars (P := Core.Expression) (C := Core.Command) swapBody true)
          ρ.store z = ρ.store z := fun z hx hy => by
      rw [swap_defined]; simp [dropVars, hx, hy]
    refine ⟨hf, H, ⟨mv, (hkeep _ (by decide) (by decide)).trans hh, hsel⟩, H₁, H₂, hd, hj,
      ⟨g, ⟨⟨(hkeep _ (by decide) (by decide)).trans ha, (hkeep _ (by decide) (by decide)).trans hb,
        (hkeep _ (by simp [xId, hOldId, Core.CoreIdent.mkOld, Core.CoreIdent.oldStr])
          (by simp [yId, hOldId, Core.CoreIdent.mkOld, Core.CoreIdent.oldStr])).trans hO⟩, hal⟩,
        hH1⟩, hr⟩
  · -- The entry gives the ghost values: read `owns` on the fragment.
    rintro ρ H ⟨⟨m, hmH, hpre, hfac, -, hin, -⟩, rfl, -⟩
    have hfac' : ρ.factory.factory = dtFactory := hfac
    have hops := dt_bool_ops hfac'
    obtain ⟨⟨l, c⟩, hmem, hce⟩ := swap_has_pre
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
      ⟨⟨ha, hb, rfl⟩, ⟨_, rfl, hsa⟩, ⟨_, rfl, hsb⟩, rfl⟩,
      hmH.symm.trans (heapOf_two hsa hsb hown)⟩
  · -- The ghost values give `swapped` on the final fragment.
    rintro ⟨σ, f⟩ H ⟨⟨⟨ia, ib, fz, mI, ho⟩, hab, hfz, hmI, hsa, hsb, hown⟩,
      ⟨⟨ha, hb, -⟩, -, -, hf⟩, rfl⟩
    simp only at hf ha hb
    subst hf
    have hops := dt_bool_ops hfz
    have hupd : f.factory["update"]? = some Core.mapUpdateFunc.func := hfz ▸ dt_heapFactory.update
    -- The final fragment, written over the entry one.
    let m2 := Core.updateInterp f.model (intS f) (κ.sort f)
      (Core.updateInterp f.model (intS f) (κ.sort f) mI ia (selI f mI ib)) ib (selI f mI ia)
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
    have htwo2 := heapOf_two (hab := m2) (by rw [h2a]; exact hsb) (by rw [h2b]; exact hsa) hown2
    rw [h2a, h2b] at htwo2
    refine ⟨m2, mI, htwo2, hmI, ?_⟩
    intro label check hmem _ _
    refine .inl ⟨hfz, ?_⟩
    change Core.Expression.eval f (withHeapMaps κ hId ⟨σ, f⟩ m2 mI).store check.expr =
      some (HasBool.ttVal f)
    rw [swap_post_expr _ hmem]
    have hna : aId ≠ hId := by decide
    have hoa : aId ≠ hOldId := by simp [aId, hOldId, Core.CoreIdent.mkOld, Core.CoreIdent.oldStr]
    have hnb : bId ≠ hId := by decide
    have hob : bId ≠ hOldId := by simp [bId, hOldId, Core.CoreIdent.mkOld, Core.CoreIdent.oldStr]
    exact eval_swappedFrag hops (hfz ▸ dt_mapSepConj) (hfz ▸ dt_mapSplit) hupd
      (dt_pointsTo hfz) withHeapMaps_h withHeapMaps_old ((withHeapMaps_other hna hoa).trans ha)
      ((withHeapMaps_other hnb hob).trans hb) hab hsa hsb h2a h2b hown2

/-! ## `Swap` meets its whole-heap contract -/

/-- `Swap`'s contract is the whole-heap contract of its `spec separation(h)`. -/
private theorem swap_spec : swapProc.spec =
    Core.SeparationSpec.separationSpec Core.valueLoc "Swap" hId .int cellTy
      noneE swapReqs swapEns := by
  native_decide

/-- `Swap`'s inputs. -/
private theorem swap_inputs :
    swapProc.header.inputs.toList = [(aId, .int), (bId, .int), (hId, heapTy)] := by
  native_decide
/-- `Swap`'s outputs. -/
private theorem swap_outputs : swapProc.header.outputs.toList = [(hId, heapTy)] := by
  native_decide

/-- `dtFactory` resolves `Bool.And` to Core's conjunction. -/
private theorem dt_boolAnd :
    dtFactory["Bool.And"]? = some (Lambda.boolAndFunc (T := Core.CoreLParams)).func :=
  Core.Program.factoryBeforeProcedure_getElem?_of_core _ _ Core.coreFactory_boolAnd

/-- The clauses of `Swap`'s `spec separation(h)` read `h` and `old h` as heaps. -/
private theorem swap_clauses : SeparationClausesWF κ hId
    (Core.SeparationSpec.joinClauses "Swap_requires_0" Core.valueLoc swapReqs).2.expr
    (Core.SeparationSpec.joinClauses "Swap_ensures_0" Core.valueLoc swapEns).2.expr := by
  have hP : (Core.SeparationSpec.joinClauses "Swap_requires_0" Core.valueLoc swapReqs).2.expr =
      ownsFragE := by native_decide
  have hQ : (Core.SeparationSpec.joinClauses "Swap_ensures_0" Core.valueLoc swapEns).2.expr =
      swappedFragE := by native_decide
  rw [hP, hQ]
  refine ⟨by native_decide, ?_, ?_, ?_, ?_⟩
  · show (ownsFragE.freeVars.all fun p => p.1 != hId ||
      p.2 == some (Core.SeparationSpec.heapTy .int cellTy)) = true
    native_decide
  · show (ownsFragE.freeVars.all fun p => p.1 != Core.CoreIdent.mkOld hId.name) = true
    native_decide
  · show (swappedFragE.freeVars.all fun p => p.1 != hId ||
      p.2 == some (Core.SeparationSpec.heapTy .int cellTy)) = true
    native_decide
  · show (swappedFragE.freeVars.all fun p =>
      p.1 != Core.CoreIdent.mkOld hId.name ||
      p.2 == some (Core.SeparationSpec.heapTy .int cellTy)) = true
    native_decide

/-- `Swap`'s header and body fit its `spec separation(h)`. -/
private theorem swap_header : SeparationHeaderWF κ hId [] swapProc where
  input := by rw [swap_inputs]; simp
  inout := by native_decide
  inputTy ty h := by
    rw [swap_inputs] at h
    simp only [aId, bId, hId, List.mem_cons, Prod.mk.injEq, Lambda.Identifier.mk.injEq,
      String.reduceEq, false_and, true_and, List.not_mem_nil, or_false, false_or] at h
    subst h; rfl
  outputTy ty h := by
    rw [swap_outputs] at h
    simp only [List.mem_cons, Prod.mk.injEq, true_and, List.not_mem_nil, or_false] at h
    subst h; rfl
  oldFresh := by unfold Core.Procedure.Header.oldNamesFresh; native_decide
  keepsOld bss b h := by
    rw [swap_proc_body] at h
    cases h
    native_decide
  keepsOldCFG _ _ h := by
    rw [swap_proc_body] at h
    cases h
  keepsPre bss b h := by
    rw [swap_proc_body] at h
    cases h
    native_decide
  keepsPreCFG _ _ h := by
    rw [swap_proc_body] at h
    cases h
  oldsInout := by simp
  keepsOlds _ _ _ := by simp
  keepsOldsCFG _ _ _ := by simp

/-- **`Swap` meets its whole-heap contract**, under total correctness: from a heap that splits
    into a cell at `a`, a cell at `b` and a rest, every run of the body terminates with valid
    assertions and ends with a heap that splits into the two cells swapped and the same rest
    (`Hoare.Procedure.contractTripleTotal`). This is the contract a caller of `Swap` uses; it
    follows from `swap_meets_sep_contract_total` by
    `Separation.Procedure.contractTripleTotal_of_contractSepTripleTotal`. -/
theorem swap_meets_contract_total :
    Core.Logic.Hoare.Procedure.contractTripleTotal swapAST testParams "Swap" :=
  Separation.Procedure.contractTripleTotal_of_contractSepTripleTotal (m := Core.valueLoc)
    (reqs := swapReqs) (ens := swapEns) (factory_swap ▸ dt_mapSepConj)
    (factory_swap ▸ dt_mapSplit) (factory_swap ▸ dt_boolAnd) swap_clauses
    (fun proc₀ hfind => by
      rw [show swapAST.findProcByString? "Swap" = some swapProc from swap_find] at hfind
      cases hfind
      exact Core.Procedure.forall_instance_of_typeArgs_nil swap_mono ⟨swap_spec, swap_header⟩)
    swap_meets_sep_contract_total

end Strata.SeparationTotalTest
