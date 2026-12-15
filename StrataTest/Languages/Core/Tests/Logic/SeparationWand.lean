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

namespace Strata.SeparationWandTest

open HoareUtils
open Core.Logic
open Core.Logic.Separation hiding Triple LocalTriple
open Core.Logic.SeparationTotal hiding Triple LocalTriple
open Strata.Util (Heap PCM)
open Strata.SeparationUtils
open Core.Logic.SeparationUsingMapHeapPrelude (aId hId hOldId tvK tvT cellTyAt heapTyAt
  cellHeap ShapeMd PreludeProcs val_of_typed)

/-- The program, without the prelude it uses.  It comes first in the file: the translation
    records the byte offsets of its statements in their metadata, which the body below spells
    out with `loc`, so an edit above it moves them. -/
private def putPgm : Program :=
#strata
program Core;

// What `Put` uses from the prelude, declared for the parser; `withPrelude` replaces these by
// the prelude's declarations.
type Cell (K : Type, T : Type);
type Option (a : Type);
function None<a>() : Option a;
function singleton<K, T>(m : Map K (Option (Cell K T)), x : K) : bool;
function pointsTo<K, T>(m : Map K (Option (Cell K T)), x : K, v : Option (Cell K T)) : bool;

// A property of heaps, left uninterpreted: the caller's.
function good(m : Map int (Option (Cell int string))) : bool;

// Put v in the cell at a. The fragment is the cell at a and a rest that, with a |-> v put in,
// is good: the separating implication (a |-> v) -* good, the magic wand, holds of the rest.
procedure Put(a : int, v : Option (Cell int string), inout h : Map int (Option (Cell int string)))
spec separation(h) {
  requires [valid]: v != None();
  requires [ramified]: Map.sepConj(h,
    fun ha : Map int (Option (Cell int string)) => singleton(ha, a),
    fun hr : Map int (Option (Cell int string)) => Map.sepImp(hr,
      fun hb : Map int (Option (Cell int string)) => pointsTo(hb, a, v),
      fun hq : Map int (Option (Cell int string)) => good(hq), None()), None());
  ensures [good]: good(h);
}
{
  call MapHeap.Store(a, v, inout h);
};

#end

open Strata.Logic.Separation (star lift)

/-- `Put` after the prelude (`Core.Logic.SeparationUsingMapHeapPrelude`), type-checked. -/
private def putAST : Core.Program :=
  match Core.typeCheck { Core.VerifyOptions.default with verbose := .quiet }
      (eraseProgLocs (SeparationUsingMapHeapPrelude.withPrelude
        (TransM.run Inhabited.default (translateProgram putPgm)).fst)) with
  | .ok p => p
  | .error _ => default

/-! # Writing a heap cell, with a contract that uses the magic wand

The heap is a `Map int (Option (Cell int string))`, a cell holding `None()` being unallocated, kept
in
`Put`'s `inout` variable `h`. `Put(a, v, h)` writes `v` at `a` through the prelude's
`MapHeap.Store`. Its contract, a separation specification (`spec separation(h)`), is the weakest
precondition of a store in separation logic: the fragment `Put` owns is the cell at `a` and a rest
`hr` of which the separating implication `(a ↦ v) -∗ good` holds, written with `Map.sepImp`
(`ramified`); `good` is a property of heaps the program leaves uninterpreted. Then `good` holds of
the final fragment (`good`).

- `put_sep` proves, in separation logic, that from a fragment holding exactly a cell at `a`,
  the body ends with the fragment holding exactly `v` at `a` (the prelude's `MapHeap.Store` is a
  local action, `store_call_local`).
- `put_meets_sep_contract_total` frames `put_sep` with the rest `hr` and composes the two at the
  end with the wand (`SeparationTotal.Triple.ramify`), reading the contract's fragment
  precondition as such a split (`ramified_of_eval`) with ghost values for the address, the
  cell, the entry fragment and its split (`SeparationTotal.Triple.exists`). The wand, read at
  the maps of the model (`Core.mapSepImp_iff_split`), is a heap-level wand
  (`Strata.Util.PCM.Wand`) on the rest: composing it with `a ↦ v` gives the heap of a map
  satisfying `good`, the rest's map updated at `a`.
- `put_meets_contract_total` derives the whole-heap contract from it
  (`Separation.Procedure.contractTripleTotal_of_contractSepTripleTotal`).

Facts about the translated program (its bodies, signatures and contract clauses) use
`native_decide`: the translation is `partial`, so the kernel cannot reduce it.
-/

/-- `Put`'s procedures, by name. -/
private abbrev π : String → Option Core.Procedure := putAST.findProcByString?

/-! ## The heap -/

/-- The heap of the program: maps from integer addresses to `Option (Cell int string)`, a cell
    holding `None()` being unallocated. -/
private noncomputable abbrev κ : HeapKind := strHeap

/-! ## The procedure `MapHeap.Store` -/

/-- The first precondition of the procedure `n`. -/
private def preOf (n : String) : Core.Procedure.Check :=
  ((procOf putAST n).spec.preconditions.toList.head?.map (·.2)).getD default
/-- The first postcondition of the procedure `n`. -/
private def postOf (n : String) : Core.Procedure.Check :=
  ((procOf putAST n).spec.postconditions.toList.head?.map (·.2)).getD default
/-- The metadata of the first statement of the procedure `n`, when it is an assignment. -/
private def cmdMdOf (n : String) : MetaData Core.Expression :=
  match bodyOf putAST n with
  | .cmd (.cmd (.set _ _ md)) :: _ => md
  | _ => #[]

/-- The metadata of the procedure `n`. -/
private def shapeMdOf (n : String) : ShapeMd := ⟨preOf n, postOf n, cmdMdOf n⟩

/-- The body of `Put`. -/
private abbrev putBody : Core.Statements :=
  [Core.Statement.call "MapHeap.Store" (some [.forAll [] .int, .forAll [] dataTy])
    (storeArgs aId svId)
      (loc 2479 2513)]

/-- The translated body of `Put` is `putBody`. -/
private theorem put_body_eq : bodyOf putAST "Put" = putBody := by native_decide

/-! ## The functions the procedures see -/

/-- The functions `MapHeap.Load` sees: Core's, those of `Cell` and `Option`, and `good`. -/
private abbrev dtFactory : Lambda.Factory Core.CoreLParams :=
  putAST.factoryBeforeProcedure "MapHeap.Load"

/-- A procedure whose declarations before it are `MapHeap.Load`'s and procedures sees the functions
    `MapHeap.Load` sees: a procedure adds no function. -/
private theorem factory_eq (name : String)
    (h : putAST.declsBeforeProcedure name =
      putAST.declsBeforeProcedure "MapHeap.Load" ++
        (putAST.declsBeforeProcedure name).drop (putAST.declsBeforeProcedure "MapHeap.Load").length)
    (hprocs : ((putAST.declsBeforeProcedure name).drop
      (putAST.declsBeforeProcedure "MapHeap.Load").length).all (·.kind == .proc)) :
    putAST.factoryBeforeProcedure name = dtFactory := by
  unfold Core.Program.factoryBeforeProcedure
  rw [h, List.foldl_append, foldl_addToRuntimeFactory_procs _ _ hprocs]
  rfl

/-- `MapHeap.Store` sees `dtFactory`. -/
private theorem factory_store : putAST.factoryBeforeProcedure "MapHeap.Store" = dtFactory :=
  factory_eq _ (by native_decide) (by native_decide)

/-- `Put` sees `dtFactory`. -/
private theorem factory_put : putAST.factoryBeforeProcedure "Put" = dtFactory :=
  factory_eq _ (by native_decide) (by native_decide)

/-- `dtFactory` resolves `Bool.Not` to Core's negation. -/
private theorem dt_boolNot :
    dtFactory["Bool.Not"]? = some (Lambda.boolNotFunc (T := Core.CoreLParams)).func :=
  Core.Program.factoryBeforeProcedure_getElem?_of_core _ _ Core.coreFactory_boolNot

/-- `dtFactory` has the functions a heap command needs. -/
private theorem dt_heapFactory : HeapFactory dtFactory :=
  heapFactory_before _ _

/-- `Put`'s program holds the prelude's `MapHeap.Load` and `MapHeap.Store`, which see
    `dtFactory`. -/
private def preludeProcs : PreludeProcs putAST testParams dtFactory where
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

/-! ## `Put` in separation logic -/

/-- The heap holding `c` at `ia`, and nothing else. -/
private def one (ia : Int) (c : Lambda.SemValue) : Heap Int Lambda.SemValue :=
  fun k => if k = ia then some c else none

/-- Writing the cell of `one`. -/
private theorem one_write (ia : Int) (c c' : Lambda.SemValue) :
    (one ia c).write ia (some c') = one ia c' := by
  funext k
  simp only [Heap.write, one]
  grind

/-- A write to `z` leaves every other variable alone. -/
private theorem keep {σ σ' : Core.CoreStore} {z w : Core.Expression.Ident}
    (hrest : ∀ y, z ≠ y → σ' y = σ y)
    (hne : z ≠ w := by first | decide | simp [aId, svId, hId, hOldId, Core.CoreIdent.mkOld,
      Core.CoreIdent.oldStr]) : σ' w = σ w :=
  hrest w hne

section Assertions

variable (ia : Int) (cv : Lambda.SemValue) (ho : Option Core.Expression.Val)
  (fz : Core.Expression.Factory)

/-- `a` holds the address `ia`, `v` the value `cv` of an allocated cell, `old h` holds `ho`,
    and the runtime factory is `fz`. -/
private abbrev Addrs (ρ : Env Core.Expression) : Prop :=
  (ρ.store aId = some (intOf ρ.factory ia) ∧ ρ.store svId = some cv ∧
    ρ.store hOldId = ho) ∧ AllocVal ρ cv ∧ ρ.factory = fz

/-- At entry: the fragment holds exactly a cell at `ia`. -/
private abbrev S0 : HAssn Int := fun ρ H => Addrs ia cv ho fz ρ ∧ ∃ c, H = one ia c

/-- At exit: the fragment holds exactly `cv` at `ia`. -/
private abbrev S1 : HAssn Int := fun ρ H => Addrs ia cv ho fz ρ ∧ H = one ia cv

end Assertions

/-- **`Put` in separation logic**: from a fragment holding exactly a cell at `ia`, the body
    terminates with valid assertions, the call's precondition included, ending with the
    fragment holding exactly `cv` at `ia`. -/
theorem put_sep {ia : Int} {cv : Lambda.SemValue} {ho : Option Core.Expression.Val}
    {fz : Core.Expression.Factory} :
    SeparationTotal.Triple π testParams (HeapAt κ hId) dtFactory (S0 ia cv ho fz)
      (bodyOf putAST "Put") (S1 ia cv ho fz) := by
  rw [put_body_eq]
  refine SeparationTotal.Triple.of_local π (preludeProcs.store_call_local rfl rfl
    (fun ρ H ⟨⟨⟨ha, _⟩, _⟩, _, hH⟩ => ⟨ia, ha, by simp [hH, one]⟩)
    (fun ρ H ⟨⟨⟨_, hv, _⟩, hcv, _⟩, _⟩ => by
      obtain ⟨y, rfl, -⟩ := hcv
      exact ⟨y, hv⟩) ?_)
  rintro ρ H a b σ' u ⟨⟨⟨ha, hv, hO⟩, hc⟩, c, hH⟩ ha' hv' ⟨_, _, hrest⟩
  obtain rfl := addr_eq ha' ha
  have hcell := cellOf_alloc hc.1 (Option.some.inj (hv'.symm.trans hv))
  exact ⟨⟨⟨(keep hrest).trans ha, (keep hrest).trans hv, (keep hrest).trans hO⟩, hc⟩,
    by rw [hcell, hH, one_write]⟩

/-! ## `Put` meets its contract on the fragment it owns -/

/-- The requires clauses of `Put`'s `spec separation(h)`: `valid` and `ramified`. The
    elaborated contract keeps the label and metadata of the first only. -/
private abbrev putReqs : ListMap Core.CoreLabel Core.Procedure.Check :=
  (procOf putAST "Put").spec.preconditions.flatMap fun lc =>
    [(lc.1, { expr := someVE, md := lc.2.md }), ("ramified", { expr := ramifiedE })]
/-- The ensures clause of `Put`'s `spec separation(h)`: `good`. -/
private abbrev putEns : ListMap Core.CoreLabel Core.Procedure.Check :=
  match (procOf putAST "Put").spec.postconditions with
  | [(l, c)] => [(l, { expr := goodHE, md := c.md })]
  | _ => []
/-- `Put`'s contract about the fragment of the heap it owns. -/
private abbrev putFrag : Core.Procedure.Spec :=
  Core.SeparationSpec.fragmentSpec Core.valueLoc "Put" putReqs putEns

/-- The fragment contract of `Put` ensures `good`. -/
private theorem put_post_expr : ∀ lc ∈ putFrag.postconditions.toList, lc.2.expr = goodHE := by
  native_decide

/-- The fragment contract of `Put` requires `valid` and `ramified`. -/
private theorem put_has_pre :
    ∃ lc ∈ putFrag.preconditions.toList, lc.2.expr = andE someVE ramifiedE := by
  native_decide

/-- The Boolean connectives of a runtime factory over `dtFactory`. -/
private theorem dt_bool_ops {f : Core.Expression.Factory} (hF : f.factory = dtFactory) :
    BoolOps f :=
  boolOps_before hF

/-- `Put`'s procedure. -/
private abbrev putProc : Core.Procedure := procOf putAST "Put"

/-- `Put` is found by name. -/
private theorem put_find : π "Put" = some putProc := by native_decide
/-- The translated body of `Put`, as a procedure body. -/
private theorem put_proc_body : putProc.body = .structured putBody false := by native_decide
/-- `Put` has no type parameters. -/
private theorem put_mono : putProc.header.typeArgs = [] := by native_decide
/-- `Put`'s body declares no variable. -/
private theorem put_defined :
    Block.definedVars (P := Core.Expression) (C := Core.Command) putBody true = [] := by
  native_decide

/-- `dtFactory` resolves `Map.split` to Core's function. -/
private theorem dt_mapSplit : dtFactory["Map.split"]? = some Core.mapSplitFunc.func :=
  Core.Program.factoryBeforeProcedure_getElem?_of_core _ _ Core.coreFactory_mapSplit

/-- `dtFactory` resolves `Map.sepConj` to Core's function. -/
private theorem dt_mapSepConj : dtFactory["Map.sepConj"]? = some Core.mapSepConjFunc.func :=
  Core.Program.factoryBeforeProcedure_getElem?_of_core _ _ Core.coreFactory_mapSepConj

/-- `dtFactory` resolves `Map.sepImp` to Core's function. -/
private theorem dt_mapSepImp : dtFactory["Map.sepImp"]? = some Core.mapSepImpFunc.func :=
  Core.Program.factoryBeforeProcedure_getElem?_of_core _ _ Core.coreFactory_mapSepImp

/-- `dtFactory` resolves `mapConst` to Core's function. -/
private theorem dt_mapConst : dtFactory["mapConst"]? = some Core.mapConstFunc.func :=
  Core.Program.factoryBeforeProcedure_getElem?_of_core _ _ Core.coreFactory_mapConst

/-- `dtFactory` has the prelude's `singleton`. -/
private theorem dt_singleton {f : Core.Expression.Factory} (hF : f.factory = dtFactory) :
    UserFn f "singleton" [(smId, heapTyAt tvK tvT), (sxId, tvK)] singletonBodyE :=
  UserFn.of_shape hF (by native_decide)

/-- `dtFactory` has the prelude's `pointsTo`. -/
private theorem dt_pointsTo {f : Core.Expression.Factory} (hF : f.factory = dtFactory) :
    UserFn f "pointsTo" [(smId, heapTyAt tvK tvT), (sxId, tvK), (svId, cellTyAt tvK tvT)]
      pointsToBodyE :=
  UserFn.of_shape hF (by native_decide)

/-- The unallocated value makes an unallocated cell. -/
private theorem cellOf_self {tc : Lambda.TyConstrInterp} {S : Lambda.LSort}
    (d : Lambda.SortDenote tc S) : cellOf d d = none := by
  unfold cellOf
  simp

/-- A map's cell is unallocated in its heap exactly when it holds the unallocated value. -/
private theorem cellOf_eq_none {tc : Lambda.TyConstrInterp} {S : Lambda.LSort}
    {d x : Lambda.SortDenote tc S} : cellOf d x = none ↔ x = d := by
  unfold cellOf
  by_cases hx : x = d <;> simp [hx]

/-- The heap of a map allocating exactly `ia` is `one` of its cell. -/
private theorem heapOf_one {f : Core.Expression.Factory} {ia : Int}
    {m : Lambda.TyDenote f.model.tcInterp f.tyVarVal heapTy}
    (hna : selI f m ia ≠ noneI f) (hown : ∀ k, k ≠ ia → selI f m k = noneI f) :
    heapOf f.model (κ.keySort f) (κ.sort f) (κ.key f) (κ.unalloc f) m = one ia (cellVal f
      (selI f m ia)) := by
  funext k
  unfold heapOf one
  by_cases hka : k = ia
  · subst hka; simp only [↓reduceIte]; exact cellOf_of_ne hna
  · simp only [hka, ↓reduceIte]
    show cellOf _ (selI f m k) = none
    rw [hown k hka]
    exact cellOf_self _

/-- A cell-typed variable that evaluation of a formula reads holds a cell of the runtime
    factory, when the procedure types it so. -/
private theorem cell_of_eval {f : Core.Expression.Factory} {σ : Core.CoreStore}
    {e : Core.Expression.Expr} {w : Core.Expression.Val} {x : Core.Expression.Ident}
    (hev : Core.Expression.eval f σ e = some w) (hx : x ∈ Lambda.LExpr.LExpr.getVars e)
    {u : Core.Expression.Val} (hu : σ x = some u)
    (hty : Core.Logic.Hoare.Procedure.valueHasType cellTy u) :
    ∃ y : Lambda.TyDenote f.model.tcInterp f.tyVarVal cellTy,
      σ x = some ⟨f.model.tcInterp, cellTy.substTyVars f.tyVarVal, y⟩ := by
  obtain ⟨u', hu', htc⟩ := Lambda.LExpr.denoteEval_defines hev x hx
  cases hu.symm.trans hu'
  exact val_of_typed hu htc
    (hty.trans (show (cellTy.substTyVars f.tyVarVal).toMonoTy = cellTy from rfl).symm)

/-- The ghost values of `Put`'s proof: the address, the runtime factory, the map holding
    exactly the entry fragment, the maps it splits into, the cell `v` holds, and the value of
    `old h`. -/
private structure Ghost : Type 1 where
  /-- The address `a` holds. -/
  ia : Int
  /-- The runtime factory. -/
  fz : Core.Expression.Factory
  /-- A map holding exactly the entry fragment. -/
  mI : Lambda.TyDenote fz.model.tcInterp fz.tyVarVal heapTy
  /-- The part of the entry fragment at `a`. -/
  m₁ : Lambda.TyDenote fz.model.tcInterp fz.tyVarVal heapTy
  /-- The rest of the entry fragment. -/
  m₂ : Lambda.TyDenote fz.model.tcInterp fz.tyVarVal heapTy
  /-- The cell `v` holds. -/
  w : Lambda.TyDenote fz.model.tcInterp fz.tyVarVal cellTy
  /-- The value of `old h`. -/
  ho : Option Core.Expression.Val

/-- The value of the cell `v` holds. -/
private noncomputable abbrev Ghost.cv (g : Ghost) : Lambda.SemValue := cellVal g.fz g.w

/-- The heap of a map of the ghost values' runtime factory. -/
private noncomputable abbrev Ghost.heap (g : Ghost)
    (m : Lambda.TyDenote g.fz.model.tcInterp g.fz.tyVarVal heapTy) : Heap Int Lambda.SemValue :=
  heapOf g.fz.model (κ.keySort g.fz) (κ.sort g.fz) (κ.key g.fz) (κ.unalloc g.fz) m

/-- What the ghost values say of the entry fragment `H₀`: the runtime factory is over
    `dtFactory`, `mI` holds exactly `H₀` and splits into `m₁`, allocating exactly `a`, and
    `m₂`; `v` holds an allocated cell, and the wand `ramified` states holds of `m₂`. -/
private def Ghost.OK (H₀ : Heap Int Lambda.SemValue) (g : Ghost) : Prop :=
  g.fz.factory = dtFactory ∧ g.heap g.mI = H₀ ∧ splitI g.fz g.mI g.m₁ g.m₂ (noneI g.fz) = true ∧
    selI g.fz g.m₁ g.ia ≠ noneI g.fz ∧ (∀ k, k ≠ g.ia → selI g.fz g.m₁ k = noneI g.fz) ∧
    g.w ≠ noneI g.fz ∧
    ∀ mA mB, splitI g.fz mB g.m₂ mA (noneI g.fz) = true → g.w ≠ noneI g.fz →
      selI g.fz mA g.ia = g.w → (∀ k, k ≠ g.ia → selI g.fz mA k = noneI g.fz) →
      goodI g.fz mB = true

/-- A heap is the cell at `a` holding `v`. -/
private abbrev Ghost.Put (g : Ghost) (H : Heap Int Lambda.SemValue) : Prop := H = one g.ia g.cv

/-- A heap is that of a map of which `good` holds. -/
private abbrev Ghost.Good (g : Ghost) (H : Heap Int Lambda.SemValue) : Prop :=
  ∃ mB, g.heap mB = H ∧ goodI g.fz mB = true

/-- **The wand of `ramified`, on heaps.**  The rest `m₂` of the entry fragment satisfies the
    heap-level wand `(a ↦ v) -∗ good`: composed with the cell at `a` holding `v`, it is the
    heap of a map of which `good` holds, `m₂` updated at `a`. -/
private theorem rest_wand {H₀ : Heap Int Lambda.SemValue} {g : Ghost} (hg : g.OK H₀) :
    PCM.Wand g.Put g.Good (g.heap g.m₂) := by
  obtain ⟨hfz, -, -, -, -, hw, hwand⟩ := hg
  intro H' hd hH'
  subst hH'
  have hupd : g.fz.factory["update"]? = some Core.mapUpdateFunc.func :=
    hfz ▸ dt_heapFactory.update
  have hconst : g.fz.factory["mapConst"]? = some Core.mapConstFunc.func := hfz ▸ dt_mapConst
  have hsplit : g.fz.factory["Map.split"]? = some Core.mapSplitFunc.func := hfz ▸ dt_mapSplit
  -- The cell at `a` is unallocated in the rest.
  have h2a : selI g.fz g.m₂ g.ia = noneI g.fz := by
    rcases hd g.ia with h | h
    · exact cellOf_eq_none.mp h
    · simp [one] at h
  -- The rest updated at `a`, and the cell at `a` alone.
  let mB := Core.updateInterp g.fz.model (intS g.fz) (κ.sort g.fz) g.m₂ g.ia g.w
  let mA := Core.updateInterp g.fz.model (intS g.fz) (κ.sort g.fz)
    (Core.mapConstInterp g.fz.model (intS g.fz) (κ.sort g.fz) (noneI g.fz)) g.ia g.w
  have hselB : ∀ k, selI g.fz mB k = if k = g.ia then g.w else selI g.fz g.m₂ k :=
    fun k => sel_update_int hupd g.m₂ g.ia g.w k
  have hselA : ∀ k, selI g.fz mA k = if k = g.ia then g.w else noneI g.fz := fun k => by
    show Core.selectInterp g.fz.model (intS g.fz) _ mA k = _
    by_cases hk : k = g.ia
    · subst hk
      rw [ite_eq_left rfl]
      exact Core.select_update_same _ hupd _ _ _
    · rw [ite_eq_right hk]
      erw [Core.select_update_ne _ hupd _ _ hk]
      exact Core.select_mapConst (K := intS g.fz) _ hconst _ k
  have hsAB : splitI g.fz mB g.m₂ mA (noneI g.fz) = true := by
    refine (Core.mapSplit_iff_cells g.fz.model hsplit _ _ _ _ _ _).mpr fun (k : Int) => ?_
    refine Core.mapSplitCell_eq_true.mpr ?_
    show (selI g.fz g.m₂ k = noneI g.fz ∧ selI g.fz mB k = selI g.fz mA k) ∨
      (selI g.fz g.m₂ k ≠ noneI g.fz ∧ selI g.fz mA k = noneI g.fz ∧
        selI g.fz mB k = selI g.fz g.m₂ k)
    rw [hselA, hselB]
    by_cases hk : k = g.ia
    · subst hk; simp [h2a]
    · simp only [hk, ↓reduceIte]
      by_cases h2k : selI g.fz g.m₂ k = noneI g.fz
      · exact .inl ⟨h2k, h2k⟩
      · exact .inr ⟨h2k, by trivial, by trivial⟩
  refine ⟨mB, funext fun k => ?_, hwand mA mB hsAB hw (by rw [hselA]; simp)
    (fun k hk => by rw [hselA]; simp [hk])⟩
  show cellOf _ (selI g.fz mB k) = (cellOf _ (selI g.fz g.m₂ k)).or (one g.ia g.cv k)
  rw [hselB]
  by_cases hk : k = g.ia
  · subst hk
    simp only [↓reduceIte, one, h2a]
    rw [cellOf_of_ne hw, cellOf_self]
    rfl
  · simp only [hk, ↓reduceIte, one, Option.or_none]

/-- `withHeapMaps` puts the map `m` at `h`. -/
private theorem withHeapMaps_h {ρ : Env Core.Expression}
    {m m₀ : Lambda.SortDenote ρ.factory.model.tcInterp (κ.keySort ρ.factory) →
      Lambda.SortDenote ρ.factory.model.tcInterp (κ.sort ρ.factory)} :
    (withHeapMaps κ hId ρ m m₀).store hId =
      some (Core.keyMapVal ρ.factory (intS ρ.factory) (κ.sort ρ.factory) m) :=
  withHeapMaps_store_self

/-- **`Put` meets its contract on the fragment it owns**, under total correctness: from a
    fragment that `ramified` describes, the cell at `a` and a rest of which
    `(a ↦ v) -∗ good` holds, every run of the body terminates with valid assertions, and ends
    with a fragment of which `good` holds (`Separation.Procedure.contractSepTripleTotal`). The
    body is framed with the rest, and the wand composes the two at the end
    (`SeparationTotal.Triple.ramify`). -/
theorem put_meets_sep_contract_total :
    Separation.Procedure.contractSepTripleTotal putAST testParams κ hId "Put"
      (fun _ => putFrag) := by
  refine ⟨putProc, put_find,
    Core.Procedure.forall_instance_of_typeArgs_nil put_mono ⟨by native_decide, ?_⟩⟩
  rw [put_proc_body]
  intro H₀
  rw [factory_put]
  -- For each ghost value, `put_sep` framed with the rest, which the wand composes at the end;
  -- leaving the body's block drops no variable.
  refine SeparationTotal.Triple.consequence π
    (SeparationTotal.Triple.block π (P := fun ρ H => ∃ g : {g : Ghost // g.OK H₀},
        star (S0 g.1.ia g.1.cv g.1.ho g.1.fz) (lift (PCM.Wand g.1.Put g.1.Good)) ρ H)
      (Q := fun ρ H => ∃ g : {g : Ghost // g.OK H₀},
        Addrs g.1.ia g.1.cv g.1.ho g.1.fz ρ ∧ g.1.Good H)
      (SeparationTotal.Triple.exists π fun g => by
        have h := SeparationTotal.Triple.ramify π (Q₀ := g.1.Put) (D := g.1.Good)
          (C := star (S0 g.1.ia g.1.cv g.1.ho g.1.fz) (lift (PCM.Wand g.1.Put g.1.Good)))
          (put_sep (ia := g.1.ia) (cv := g.1.cv) (ho := g.1.ho) (fz := g.1.fz))
          (fun _ _ hq => hq) (fun _ _ hc => hc)
        rw [put_body_eq] at h
        exact h) ?_) ?_ ?_
  · -- Leaving the block keeps the store: the body declares no variable.
    rintro R ρ ⟨hf, H, ⟨mv, hh, hsel⟩, H₁, H₂, hd, hj, ⟨g, ⟨⟨ha, hv, hO⟩, hal⟩, hgood⟩, hr⟩
    have hkeep : ∀ z, dropVars (Block.definedVars (P := Core.Expression) (C := Core.Command)
        putBody true) ρ.store z = ρ.store z := fun z => by
      rw [put_defined]; simp [dropVars]
    exact ⟨hf, H, ⟨mv, (hkeep _).trans hh, hsel⟩, H₁, H₂, hd, hj,
      ⟨g, ⟨⟨(hkeep _).trans ha, (hkeep _).trans hv, (hkeep _).trans hO⟩, hal⟩, hgood⟩, hr⟩
  · -- The entry gives the ghost values: read `valid` and `ramified` on the fragment.
    rintro ρ H ⟨⟨m, hmH, hpre, hfac, -, hin, -⟩, rfl, -⟩
    have hfac' : ρ.factory.factory = dtFactory := hfac
    have hops := dt_bool_ops hfac'
    obtain ⟨⟨l, c⟩, hmem, hce⟩ := put_has_pre
    have hev : Core.Expression.eval ρ.factory (withHeapMaps κ hId ρ m m).store
        (andE someVE ramifiedE) = some (HasBool.ttVal ρ.factory) := by
      rcases hpre l c hmem (someValuation _) with ⟨_, hex⟩ | ⟨hne, _⟩
      · rw [← hce]; exact hex
      · exact absurd hfac hne
    obtain ⟨hsome, hram⟩ := and_of_eval hops hev
    obtain ⟨ua, hua, htya⟩ := hin aId .int (by native_decide)
    obtain ⟨uv, huv, htyv⟩ := hin svId cellTy (by native_decide)
    obtain ⟨ia, ha⟩ := int_of_eval hram (by decide +kernel) hua htya
    obtain ⟨w, hv⟩ := cell_of_eval hsome (by decide +kernel) huv htyv
    have hw := ne_none_of_eval hops hv hsome
    obtain ⟨m₁, m₂, hs, hsa, hown, hwand⟩ := ramified_of_eval hops (hfac' ▸ dt_mapSepConj)
      (hfac' ▸ dt_mapSepImp) (dt_singleton hfac') (dt_pointsTo hfac') withHeapMaps_h ha hv hram
    have hna : aId ≠ hId := by decide
    have hoa : aId ≠ hOldId := by simp [aId, hOldId, Core.CoreIdent.mkOld, Core.CoreIdent.oldStr]
    have hnv : svId ≠ hId := by decide
    have hov : svId ≠ hOldId := by
      simp [svId, hOldId, Core.CoreIdent.mkOld, Core.CoreIdent.oldStr]
    rw [withHeapMaps_other hna hoa] at ha
    rw [withHeapMaps_other hnv hov] at hv
    let g : Ghost := ⟨ia, ρ.factory, m, m₁, m₂, w, ρ.store hOldId⟩
    have hg : g.OK (heapOf ρ.factory.model (κ.keySort ρ.factory) (κ.sort ρ.factory)
      (κ.key ρ.factory) (κ.unalloc ρ.factory) m) :=
      ⟨hfac', rfl, hs, hsa, hown, hw, hwand⟩
    obtain ⟨hd, hj⟩ := (mapSplit_opInterp ρ.factory.model (hfac' ▸ dt_mapSplit)
      (κ.keySort ρ.factory) _ (κ.key ρ.factory) (κ.key_surj ρ.factory) _ _ _ _).mp hs
    refine ⟨⟨g, hmH ▸ hg⟩, g.heap m₁, g.heap m₂, hd, hmH ▸ hj,
      ⟨⟨⟨ha, hv, rfl⟩, ⟨_, rfl, hw⟩, rfl⟩, _, heapOf_one hsa hown⟩, rest_wand hg⟩
  · -- The ghost values give `good` of the final fragment.
    rintro ⟨σ, f⟩ H ⟨⟨⟨ia, fz, mI, m₁, m₂, w, ho⟩, hfz, hmI, _⟩, ⟨_, _, hf⟩, mB, hmB, hgood⟩
    simp only at hf
    subst hf
    refine ⟨mB, mI, hmB, hmI, ?_⟩
    intro label check hmem _ _
    refine .inl ⟨hfz, ?_⟩
    change Core.Expression.eval f (withHeapMaps κ hId ⟨σ, f⟩ mB mI).store check.expr =
      some (HasBool.ttVal f)
    rw [put_post_expr _ hmem]
    exact eval_good withHeapMaps_h hgood

/-! ## `Put` meets its whole-heap contract -/

/-- `Put`'s contract is the whole-heap contract of its `spec separation(h)`. -/
private theorem put_spec : putProc.spec =
    Core.SeparationSpec.separationSpec Core.valueLoc "Put" hId .int cellTy noneE putReqs putEns :=
      by
  native_decide

/-- `Put`'s inputs. -/
private theorem put_inputs :
    putProc.header.inputs.toList = [(aId, .int), (svId, cellTy), (hId, heapTy)] := by
  native_decide
/-- `Put`'s outputs. -/
private theorem put_outputs : putProc.header.outputs.toList = [(hId, heapTy)] := by
  native_decide

/-- `dtFactory` resolves `Bool.And` to Core's conjunction. -/
private theorem dt_boolAnd :
    dtFactory["Bool.And"]? = some (Lambda.boolAndFunc (T := Core.CoreLParams)).func :=
  Core.Program.factoryBeforeProcedure_getElem?_of_core _ _ Core.coreFactory_boolAnd

/-- The clauses of `Put`'s `spec separation(h)` read `h` as a heap, and not `old h`. -/
private theorem put_clauses : SeparationClausesWF κ hId
    (Core.SeparationSpec.joinClauses "Put_requires_0" Core.valueLoc putReqs).2.expr
    (Core.SeparationSpec.joinClauses "Put_ensures_0" Core.valueLoc putEns).2.expr := by
  have hP : (Core.SeparationSpec.joinClauses "Put_requires_0" Core.valueLoc putReqs).2.expr =
      andE someVE ramifiedE := by native_decide
  have hQ : (Core.SeparationSpec.joinClauses "Put_ensures_0" Core.valueLoc putEns).2.expr =
      goodHE := by native_decide
  rw [hP, hQ]
  refine ⟨by native_decide, ?_, ?_, ?_, ?_⟩
  · show ((andE someVE ramifiedE).freeVars.all fun p => p.1 != hId ||
      p.2 == some (Core.SeparationSpec.heapTy .int cellTy)) = true
    native_decide
  · show ((andE someVE ramifiedE).freeVars.all fun p =>
      p.1 != Core.CoreIdent.mkOld hId.name) = true
    native_decide
  · show (goodHE.freeVars.all fun p => p.1 != hId ||
      p.2 == some (Core.SeparationSpec.heapTy .int cellTy)) = true
    native_decide
  · show (goodHE.freeVars.all fun p => p.1 != Core.CoreIdent.mkOld hId.name ||
      p.2 == some (Core.SeparationSpec.heapTy .int cellTy)) = true
    native_decide

/-- `Put`'s header and body fit its `spec separation(h)`. -/
private theorem put_header : SeparationHeaderWF κ hId [] putProc where
  input := by rw [put_inputs]; simp
  inout := by native_decide
  inputTy ty h := by
    rw [put_inputs] at h
    simp only [aId, svId, hId, List.mem_cons, Prod.mk.injEq, Lambda.Identifier.mk.injEq,
      String.reduceEq, false_and, true_and, List.not_mem_nil, or_false, false_or] at h
    subst h; rfl
  outputTy ty h := by
    rw [put_outputs] at h
    simp only [List.mem_cons, Prod.mk.injEq, true_and, List.not_mem_nil, or_false] at h
    subst h; rfl
  oldFresh := by unfold Core.Procedure.Header.oldNamesFresh; native_decide
  keepsOld bss b h := by
    rw [put_proc_body] at h
    cases h
    native_decide
  keepsOldCFG _ _ h := by
    rw [put_proc_body] at h
    cases h
  keepsPre bss b h := by
    rw [put_proc_body] at h
    cases h
    native_decide
  keepsPreCFG _ _ h := by
    rw [put_proc_body] at h
    cases h
  oldsInout := by simp
  keepsOlds _ _ _ := by simp
  keepsOldsCFG _ _ _ := by simp

/-- **`Put` meets its whole-heap contract**, under total correctness: from a heap that splits
    into the cell at `a`, a part of which `(a ↦ v) -∗ good` holds, and a rest, every run of the
    body terminates with valid assertions and ends with a heap that splits into a part of which
    `good` holds and the same rest (`Hoare.Procedure.contractTripleTotal`). It follows from
    `put_meets_sep_contract_total` by
    `Separation.Procedure.contractTripleTotal_of_contractSepTripleTotal`. -/
theorem put_meets_contract_total :
    Core.Logic.Hoare.Procedure.contractTripleTotal putAST testParams "Put" :=
  Separation.Procedure.contractTripleTotal_of_contractSepTripleTotal (m := Core.valueLoc)
    (reqs := putReqs) (ens := putEns) (factory_put ▸ dt_mapSepConj)
    (factory_put ▸ dt_mapSplit) (factory_put ▸ dt_boolAnd) put_clauses
    (fun proc₀ hfind => by
      rw [show putAST.findProcByString? "Put" = some putProc from put_find] at hfind
      cases hfind
      exact Core.Procedure.forall_instance_of_typeArgs_nil put_mono ⟨put_spec, put_header⟩)
    put_meets_sep_contract_total

end Strata.SeparationWandTest
