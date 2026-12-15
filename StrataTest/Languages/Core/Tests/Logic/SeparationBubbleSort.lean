/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import StrataTest.Languages.Core.Tests.Logic.HoareUtils
import Strata.Languages.Core.Logic.SeparationUsingMapHeapLogic
import Strata.Languages.Core.Logic.SeparationUsingMapHeapPrelude
import Strata.Languages.Core.Logic.SeparationUsingMapHeapPreludeProps
import Strata.Languages.Core.Logic.HoareCall
import Strata.Languages.Core.Logic.ContractToSeparationTriple
import Strata.Languages.Core.Logic.ContractToSeparationTripleProps
import Strata.Languages.Core.Analysis.ProcedureCorrectnessProps
import Strata.Languages.Core.ProgramProps
import StrataTest.Languages.Core.Tests.Logic.SeparationUtils

open Imperative
open StrataDDM (Program)

namespace Strata.SeparationBubbleSortTest

open HoareUtils
open Core.Logic
open Core.Logic.Separation hiding Triple LocalTriple
open Core.Logic.SeparationTotal hiding Triple LocalTriple
open Strata.Util (Heap PCM)
open Strata.SeparationUtils
open Core.Logic.SeparationUsingMapHeapPrelude (aId hId hOldId tvK tvT cellTyAt heapTyAt cellHeap
  rdAt mvAt storeFrame_at val_of_typed)

/-- The program, without the prelude it uses.  It comes first in the file: the translation
    records the byte offsets of its statements in their metadata, which the body below spells
    out with `loc`, so an edit above it moves them. -/
private def sortPgm : Program :=
#strata
program Core;

// What the program uses from the prelude, declared for the parser; `withPrelude` replaces
// these by the prelude's declarations, which are the same.
datatype Cell (K : Type, T : Type) { Addr(addr: K), Data(data: T) };
datatype Option (a : Type) { None(), Some(val: a) };
function singleton<K, T>(m : Map K (Option (Cell K T)), x : K) : bool;
function pointsTo<K, T>(m : Map K (Option (Cell K T)), x : K, v : Option (Cell K T)) : bool;

// The order on the data of two cells.
function cellLt(x : Option (Cell int string), y : Option (Cell int string)) : bool {
  str.lt(Cell..data(Option..val(x)), Cell..data(Option..val(y)))
}

// Swap the cells at a and b. No body: callers know Swap only by its contract, about the
// fragment of the heap it owns, which the translation frames over the whole heap.
procedure Swap(a : int, b : int, inout h : Map int (Option (Cell int string)))
spec separation(h) {
  requires [owns]: Map.sepConj(h,
    fun ha : Map int (Option (Cell int string)) => singleton(ha, a),
    fun hb : Map int (Option (Cell int string)) => singleton(hb, b), None());
  ensures [swapped]: Map.sepConj(h,
    fun ha : Map int (Option (Cell int string)) => pointsTo(ha, a, old(h)[b]),
    fun hb : Map int (Option (Cell int string)) => pointsTo(hb, b, old(h)[a]), None());
};

// Bubble sort of the n cells from lo. Its contract speaks of the fragment of the heap it owns:
// h allocates the n cells from lo, sorted at the end.
procedure Sort(lo : int, n : int, inout h : Map int (Option (Cell int string)))
spec separation(h) {
  requires [cells]: forall k : int ::
    (int.le(lo, k) && int.lt(k, int.add(lo, n))) ==> h[k] != None();
  ensures [cells]: forall k : int ::
    (int.le(lo, k) && int.lt(k, int.add(lo, n))) ==> h[k] != None();
  ensures [sorted]: forall k : int ::
    (int.le(lo, k) && int.lt(int.add(k, 1), int.add(lo, n))) ==>
      !cellLt(h[int.add(k, 1)], h[k]);
}
{
  var i : int;
  i := n;
  while (int.gt(i, 1)) {
    var j : int;
    j := lo;
    while (int.lt(int.add(j, 1), int.add(lo, i))) {
      if (cellLt(h[int.add(j, 1)], h[j])) {
        call Swap(j, int.add(j, 1), inout h);
      }
      j := int.add(j, 1);
    }
    i := int.sub(i, 1);
  }
};

#end

open Strata.Logic.Separation (star lift)

/-- The program after the prelude (`Core.Logic.SeparationUsingMapHeapPrelude`), type-checked. -/
private def sortAST : Core.Program :=
  match Core.typeCheck { Core.VerifyOptions.default with verbose := .quiet }
      (eraseProgLocs (Core.Logic.SeparationUsingMapHeapPrelude.withPrelude
        (TransM.run Inhabited.default (translateProgram sortPgm)).fst)) with
  | .ok p => p
  | .error _ => default

/-! # Bubble sort calling `Swap`, with the frame rule

The heap is a `Map int (Option (Cell int string))`, a cell holding `None()` being unallocated.
`Sort(lo, n, h)` bubble-sorts the `n` cells from `lo` by calling `Swap(j, j + 1, h)` on
neighbours out of order (`cellLt`). `Swap` has no body here: `Sort` knows it only through its
contract. Both contracts are separation specifications (`spec separation(h)`) about the
fragment of the heap the procedure owns: `Swap`'s `owns` says the fragment is a cell at `a`
and one at `b`, and `swapped` that they are swapped. The translation elaborates each into a
contract about the whole heap (`Core.SeparationSpec.separationSpec`): the heap splits into such
a fragment and a rest, which is the same at the exit. Under Core's semantics a call asserts the
callee's precondition, and assumes its postcondition, on the caller's whole heap, so this
framing is what lets a caller with more cells use the contract. The elaborated postcondition
also restates `owns` of the entry fragment, so a caller knows that fragment was the two cells
and the rest covers every other cell.

- `swap_call_local` reads `Swap`'s whole-heap contract at a call as a local action
  (`SeparationTotal.LocalTriple`): from a fragment allocating the cells at `j` and `j + 1`, the
  call runs, its precondition holds, and it swaps these two cells and changes no other
  (`HoareTotal.Procedure.call_of_contract`). The precondition is established by splitting off
  the two cells (`split_owned`, `Core.SeparationSpec.eval_preWrap_of_frag`), and the
  postcondition read back through the frame (`Core.SeparationSpec.frag_of_eval_postWrap`,
  `swappedFrag_of_eval`, `ownsFrag_of_eval`, `swap_cells_of_splits`).
- `sort_sep` proves, in separation logic, that from a fragment allocating the cells
  `lo, …, lo + n - 1`, the body of `Sort` terminates with valid assertions, every call's
  precondition included, ending with a fragment allocating the same cells, unchanged
  elsewhere, whose data at these cells are sorted. Both loops use
  `SeparationTotal.Triple.while_rule` with invariants about that fragment only: the outer one
  says the cells from `lo + i` are in place, the inner one that the cell at `j` holds the
  largest data so far. Comparing data uses the denotations of `cellLt` (`cellLt_iff`) and of
  the datatype destructors, which every model of the factory agrees on.
- `sort_meets_sep_contract_total` proves `Sort`'s fragment contract
  (`Core.SeparationSpec.fragmentSpec`: `cells`, and `cells` and `sorted`) on the fragment it
  owns (`Separation.Procedure.contractSepTripleTotal`), and `sort_meets_contract_total` the
  whole-heap contract callers would use
  (`Separation.Procedure.contractTripleTotal_of_contractSepTripleTotal`).
- The same, under partial correctness, with the partial rules rather than from the total
  proofs: `swap_call_local_partial` (`Hoare.Procedure.call_of_contract`), `sort_sep_partial`
  (`Separation.Triple.while_rule`, which needs no measure), `sort_meets_sep_contract`
  (`Separation.Procedure.contractSepTriple`) and `sort_meets_contract`
  (`Separation.Procedure.contractTriple_of_contractSepTriple`).
- `sort_keeps_other_cells` adds, by the frame rule, every cell outside the segment, and reads
  that as a Core total-correctness triple over the whole heap: the cells outside the segment
  keep their contents, though no invariant mentions them. A loop rule that havocs the heap,
  as a Boogie-style verifier's does, would need the invariants to state that. In Core's
  semantics a loop's `invariant` clauses are not evaluated, and the Lean invariants of the proof
  carry it.

The proofs do not show that the result is a permutation of the input. That holds, since each
step only swaps two cells, but stating it would need a permutation invariant.

Facts about the translated program (its bodies, signatures and contract clauses) use
`native_decide`: the translation is `partial`, so the kernel cannot reduce it.
-/

private abbrev π : String → Option Core.Procedure := sortAST.findProcByString?

/-- `Swap`'s second address. -/
private def bId : Core.Expression.Ident := ⟨"b", ()⟩
/-- The outer loop's counter. -/
private def iId : Core.Expression.Ident := ⟨"i", ()⟩
/-- The inner loop's counter. -/
private def jId : Core.Expression.Ident := ⟨"j", ()⟩

/-- The heap of the program: maps from integer addresses to `Option (Cell int string)`, a cell
    holding `None()` being unallocated. -/
private noncomputable abbrev κ : HeapKind := strHeap

/-- The map `m` from addresses to cells under the runtime factory `f`. -/
private noncomputable abbrev heapVal (f : Core.Expression.Factory)
    (m : Int → Lambda.SortDenote f.model.tcInterp (κ.sort f)) : Core.Expression.Val :=
  Core.keyMapVal f (intS f) (κ.sort f) m

/-! ## The body of `Sort` -/

/-- The integer `k`. -/
private abbrev intE (k : Int) : Core.Expression.Expr := .intConst Core.valueLoc k

/-- `int.gt(i, 1)`. -/
private abbrev outerGuard : Core.Expression.Expr :=
  .app Core.valueLoc (.app Core.valueLoc Core.intGtOp (v iId)) (intE 1)
/-- `int.lt(int.add(j, 1), int.add(lo, i))`. -/
private abbrev innerGuard : Core.Expression.Expr :=
  .app Core.valueLoc (.app Core.valueLoc Core.intLtOp (addE (v jId) (intE 1)))
    (addE (v loId) (v iId))
/-- `cellLt(h[int.add(j, 1)], h[j])`. -/
private abbrev cmpE : Core.Expression.Expr :=
  .app Core.valueLoc (.app Core.valueLoc
    (.op Core.valueLoc ⟨"cellLt", ()⟩ (some (.arrow cellTy (.arrow cellTy .bool))))
      (rdAt .int dataTy hId (addE (v jId) (intE 1)))) (rdAt .int dataTy hId (v jId))

/-- The arguments of `call Swap(j, int.add(j, 1), inout h)`. -/
private abbrev swapArgs : List (CallArg Core.Expression) :=
  [.inArg (v jId), .inArg (addE (v jId) (intE 1)), .inoutArg hId]

/-- The call to `Swap`. -/
private abbrev swapCall : Core.Statement :=
  Core.Statement.call "Swap" (some []) swapArgs (loc 3484 3521)

/-- The body of the inner loop. -/
private abbrev innerBody : Core.Statements :=
  [.ite (.det cmpE) [swapCall] [] (loc 3438 3529)] ++
  [Core.Statement.set jId (addE (v jId) (intE 1)) (loc 3536 3555)]

/-- The inner loop. -/
private abbrev innerLoop : Core.Statement :=
  .loop (.det innerGuard) none [] innerBody (loc 3384 3561)

/-- The body of the outer loop. -/
private abbrev outerBody : Core.Statements :=
  [Core.Statement.init jId intLTy .nondet (loc 3354 3366)] ++
  ([Core.Statement.set jId (v loId) (loc 3371 3379)] ++
  ([innerLoop] ++
   [Core.Statement.set iId (.app Core.valueLoc (.app Core.valueLoc Core.intSubOp (v iId))
      (intE 1)) (loc 3566 3585)]))

/-- The outer loop. -/
private abbrev outerLoop : Core.Statement :=
  .loop (.det outerGuard) none [] outerBody (loc 3327 3589)

/-- The body of `Sort`. -/
private abbrev sortBody : Core.Statements :=
  [Core.Statement.init iId intLTy .nondet (loc 3302 3314)] ++
  ([Core.Statement.set iId (v nId) (loc 3317 3324)] ++
  [outerLoop])

/-- The translated body of `Sort` is `sortBody`. -/
private theorem sort_body_eq : bodyOf sortAST "Sort" = sortBody := by native_decide


/-! ## The functions the procedures see -/

/-- The functions `Swap` sees: Core's, those of `Cell` and `Option`, `singleton`, `pointsTo`
    and `cellLt`. -/
private abbrev dtFactory : Lambda.Factory Core.CoreLParams :=
  sortAST.factoryBeforeProcedure "Swap"

/-- `dtFactory` resolves `Bool.Not` to Core's negation. -/
private theorem dt_boolNot :
    dtFactory["Bool.Not"]? = some (Lambda.boolNotFunc (T := Core.CoreLParams)).func :=
  Core.Program.factoryBeforeProcedure_getElem?_of_core _ _ Core.coreFactory_boolNot

/-- `dtFactory` has the functions a heap command needs. -/
private theorem dt_heapFactory : HeapFactory dtFactory :=
  heapFactory_before _ _

/-- `dtFactory` resolves `mapConst` to Core's function. -/
private theorem dt_mapConst : dtFactory["mapConst"]? = some Core.mapConstFunc.func :=
  Core.Program.factoryBeforeProcedure_getElem?_of_core _ _ Core.coreFactory_mapConst

/-- `dtFactory` resolves `Map.split` to Core's function. -/
private theorem dt_mapSplit : dtFactory["Map.split"]? = some Core.mapSplitFunc.func :=
  Core.Program.factoryBeforeProcedure_getElem?_of_core _ _ Core.coreFactory_mapSplit

/-- `dtFactory` resolves `Map.sepConj` to Core's function. -/
private theorem dt_mapSepConj : dtFactory["Map.sepConj"]? = some Core.mapSepConjFunc.func :=
  Core.Program.factoryBeforeProcedure_getElem?_of_core _ _ Core.coreFactory_mapSepConj

/-- `dtFactory` resolves `Int.Add` to Core's addition. -/
private theorem dt_intAdd :
    dtFactory["Int.Add"]? = some (Lambda.intAddFunc (T := Core.CoreLParams)).func :=
  Core.Program.factoryBeforeProcedure_getElem?_of_core _ _ Core.coreFactory_intAdd

/-- `dtFactory` resolves `Int.Sub` to Core's subtraction. -/
private theorem dt_intSub :
    dtFactory["Int.Sub"]? = some (Lambda.intSubFunc (T := Core.CoreLParams)).func :=
  Core.Program.factoryBeforeProcedure_getElem?_of_core _ _ Core.coreFactory_intSub

/-- `dtFactory` resolves `Int.Lt` to Core's order. -/
private theorem dt_intLt :
    dtFactory["Int.Lt"]? = some (Lambda.intLtFunc (T := Core.CoreLParams)).func :=
  Core.Program.factoryBeforeProcedure_getElem?_of_core _ _ Core.coreFactory_intLt

/-- `dtFactory` resolves `Int.Gt` to Core's order. -/
private theorem dt_intGt :
    dtFactory["Int.Gt"]? = some (Lambda.intGtFunc (T := Core.CoreLParams)).func :=
  Core.Program.factoryBeforeProcedure_getElem?_of_core _ _ Core.coreFactory_intGt

/-- The Boolean connectives of a runtime factory over `dtFactory`. -/
private theorem dt_bool_ops {f : Core.Expression.Factory} (hF : f.factory = dtFactory) :
    BoolOps f :=
  boolOps_before hF

/-- `dtFactory` has the prelude's `singleton`. -/
private theorem dt_singleton {f : Core.Expression.Factory} (hF : f.factory = dtFactory) :
    UserFn f "singleton" [(smId, heapTyAt tvK tvT), (sxId, tvK)] singletonBodyE :=
  UserFn.of_shape hF (by native_decide)

/-- `dtFactory` has the prelude's `pointsTo`. -/
private theorem dt_pointsTo {f : Core.Expression.Factory} (hF : f.factory = dtFactory) :
    UserFn f "pointsTo" [(smId, heapTyAt tvK tvT), (sxId, tvK), (svId, cellTyAt tvK tvT)]
      pointsToBodyE :=
  UserFn.of_shape hF (by native_decide)

/-- `dtFactory` has `cellLt`. -/
private theorem dt_cellLt {f : Core.Expression.Factory} (hF : f.factory = dtFactory) :
    UserFn f "cellLt" [(sxId, cellTy), (cyId, cellTy)] cellLtBodyE :=
  UserFn.of_shape hF (by native_decide)

/-- `dtFactory` resolves `Str.Lt` to Core's order on strings. -/
private theorem dt_strLt : dtFactory["Str.Lt"]? = some Core.strLtFunc.func :=
  Core.Program.factoryBeforeProcedure_getElem?_of_core _ _ Core.coreFactory_strLt

/-! ## `Swap`'s contract -/

/-- `Swap`'s procedure. -/
private abbrev swapProc : Core.Procedure := procOf sortAST "Swap"

/-- `Swap` is found by name. -/
private theorem swap_find : π "Swap" = some swapProc := by native_decide
/-- `Swap` has no body. -/
private theorem swap_abstract : swapProc.body = .abstract := by native_decide
/-- `Swap` has no type parameters. -/
private theorem swap_mono : swapProc.header.typeArgs = [] := by native_decide

/-- A call to `Swap` without type arguments runs `swapProc`. -/
private theorem swap_callee :
    Calls.typeInstantiatedCallee π "Swap" (some []) = some swapProc :=
  (Core.Procedure.typeInstantiatedCallee_of_typeArgs_nil swap_find swap_mono).2 ⟨rfl, rfl⟩

/-- `Swap` requires, of the whole heap, that it splits into a fragment that `owns` describes
    and a rest. -/
private theorem swap_pre_expr :
    ∀ lc ∈ swapProc.spec.preconditions.toList,
      lc.2.expr = Core.SeparationSpec.preWrap Core.valueLoc hId .int cellTy noneE ownsFragE := by
  native_decide

/-- `Swap` ensures, of the whole heap, that it splits into a fragment that `swapped` describes
    and the same rest; a checked postcondition. -/
private theorem swap_post_mem :
    ∃ lc ∈ swapProc.spec.postconditions.toList,
      lc.2.attr = Core.Procedure.CheckAttr.Default ∧
      lc.2.expr = Core.SeparationSpec.postWrap Core.valueLoc hId .int cellTy noneE ownsFragE
        swappedFragE := by
  native_decide

/-- `Swap`'s input formals are `a`, `b` and `h`. -/
private theorem swap_inputParams :
    ProcedureHeader.inputParams (P := Core.Expression) swapProc.header = [aId, bId, hId] := by
  native_decide
/-- `Swap` has no output-only formals. -/
private theorem swap_outOnly :
    Calls.outputOnlyParams (P := Core.Expression) swapProc.header = [] := by native_decide
/-- `Swap`'s inout formal is `h`. -/
private theorem swap_inout :
    Calls.inoutParams (P := Core.Expression) swapProc.header = [hId] := by native_decide
/-- `Swap`'s output formals, as a call reads them back, are `[h]`. -/
private theorem swap_outputParams :
    ProcedureHeader.outputParams (P := Core.Expression) swapProc.header = [hId] := by
  native_decide
/-- `Swap`'s inputs. -/
private theorem swap_inputs :
    swapProc.header.inputs.toList = [(aId, .int), (bId, .int), (hId, heapTy)] := by
  native_decide
/-- `Swap`'s only output is its inout `h`, a heap. -/
private theorem swap_outputs : swapProc.header.outputs.toList = [(hId, heapTy)] := by
  native_decide

/-- The callee entry store of a call to `Swap` with argument values `va`, `vb` and `vh`. -/
private abbrev swapEntry (va vb vh : Core.Expression.Val) : Core.CoreStore :=
  Calls.callEntryStore swapProc [va, vb, vh] []

/-- `swapEntry` binds `a`, `b`, `h` and `old h` to the argument values, and nothing else. -/
private theorem swapEntry_eq (va vb vh : Core.Expression.Val) (k : Core.Expression.Ident) :
    swapEntry va vb vh k =
      if k = hOldId then some vh else if k = hId then some vh else if k = bId then some vb
      else if k = aId then some va else none := by
  simp only [swapEntry, Calls.callEntryStore, swap_inputParams, swap_outOnly, swap_inout,
    Calls.bindPositional, Calls.withOldSnapshotsV, List.find?_cons, List.find?_nil,
    Calls.storeUpdate]
  by_cases ho : k = hOldId
  · subst ho; rfl
  · have : (HasOldIdent.mkOld hId == k) = false := by
      simp only [beq_eq_false_iff_ne]; exact Ne.symm ho
    simp only [this, ho, ite_false]

/-- `swapEntry` binds `a`. -/
private theorem swapEntry_a (va vb vh : Core.Expression.Val) :
    swapEntry va vb vh aId = some va := by
  rw [swapEntry_eq]; simp [aId, bId, hId, hOldId, Core.CoreIdent.mkOld, Core.CoreIdent.oldStr]
/-- `swapEntry` binds `b`. -/
private theorem swapEntry_b (va vb vh : Core.Expression.Val) :
    swapEntry va vb vh bId = some vb := by
  rw [swapEntry_eq]; simp [bId, hId, hOldId, Core.CoreIdent.mkOld, Core.CoreIdent.oldStr]
/-- `swapEntry` binds `h`. -/
private theorem swapEntry_h (va vb vh : Core.Expression.Val) :
    swapEntry va vb vh hId = some vh := by
  rw [swapEntry_eq]; simp [hId, hOldId]
/-- `swapEntry` binds `old h`. -/
private theorem swapEntry_old (va vb vh : Core.Expression.Val) :
    swapEntry va vb vh hOldId = some vh := by rw [swapEntry_eq]; simp

/-- `j + 1` evaluates to `jv + 1` where `j` holds `jv`. -/
private theorem eval_succ {f : Core.Expression.Factory} (hF : f.factory = dtFactory)
    {σ : Core.CoreStore} {x : Core.Expression.Ident} {k : Int}
    (hx : σ x = some (intOf f k)) :
    Core.Expression.eval f σ (addE (v x) (intE 1)) = some (intOf f (k + 1)) :=
  Core.eval_intAdd (hF ▸ dt_intAdd) (Core.eval_fvar_int _ hx) (Core.eval_intConst _ _ _)

/-- A call to `Swap` from a store holding `jv` at `j` and the map `m` at `h` enters `swapEntry`
    of them. -/
private theorem swap_entry_vals {ρ₀ : Env Core.Expression} {σAO : Core.CoreStore}
    (hF : ρ₀.factory.factory = dtFactory)
    {m : Int → Lambda.SortDenote ρ₀.factory.model.tcInterp (κ.sort ρ₀.factory)} {jv : Int}
    (hh : ρ₀.store hId = some (heapVal ρ₀.factory m))
    (hj : ρ₀.store jId = some (intOf ρ₀.factory jv))
    (hce : Core.CallEntry ρ₀.factory ρ₀.store swapProc swapArgs σAO) :
    σAO = swapEntry (intOf ρ₀.factory jv) (intOf ρ₀.factory (jv + 1)) (heapVal ρ₀.factory m) := by
  obtain ⟨ivs, ovs, hev, hrd, hinit⟩ := hce
  obtain ⟨-, -, rfl⟩ := Calls.callEntryStore_of_initCallFrame _ _ _ _ hinit
  cases hrd
  cases hev with
  | eval_some _ hva hev =>
    cases hev with
    | eval_some _ hvb hev =>
      cases hev with
      | eval_some _ hvh hev =>
        cases hev
        obtain rfl := Option.some.inj (hva.symm.trans (Core.eval_fvar_int _ hj))
        obtain rfl := Option.some.inj (hvb.symm.trans (eval_succ hF hj))
        obtain rfl := Option.some.inj (hvh.symm.trans (Core.eval_fvar _ hh rfl))
        rfl

/-- A call to `Swap` enters `swapEntry` of the values of its arguments. -/
private theorem swap_callEntry {ρ₀ : Env Core.Expression} (hF : ρ₀.factory.factory = dtFactory)
    {m : Int → Lambda.SortDenote ρ₀.factory.model.tcInterp (κ.sort ρ₀.factory)} {jv : Int}
    (hh : ρ₀.store hId = some (heapVal ρ₀.factory m))
    (hj : ρ₀.store jId = some (intOf ρ₀.factory jv)) :
    Core.CallEntry ρ₀.factory ρ₀.store swapProc swapArgs
      (swapEntry (intOf ρ₀.factory jv) (intOf ρ₀.factory (jv + 1)) (heapVal ρ₀.factory m)) := by
  refine ⟨[_, _, _], [], .eval_some ?_ (Core.eval_fvar_int _ hj)
    (.eval_some ?_ (eval_succ hF hj) (.eval_some ?_ (Core.eval_fvar _ hh rfl)
      .eval_none)), .read_none, ?_⟩
  · intro y hy
    simp only [HasFvars.getFvars, Lambda.LExpr.LExpr.getVars.eq_4, Lambda.LocShape.vars_identifier,
        Lambda.LocShape.children_identifier, List.attach_nil, List.flatMap_nil, List.append_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hy
    subst hy; simp [hj]
  · intro y hy
    have hy' : y = jId := by
      rw [show HasFvars.getFvars (P := Core.Expression) (addE (v jId) (intE 1)) = [jId] from
        by native_decide] at hy
      simpa using hy
    subst hy'; simp [hj]
  · intro y hy
    simp only [HasFvars.getFvars, HasFvar.mkFvar, Lambda.LExpr.LExpr.getVars.eq_4,
        Lambda.LocShape.vars_identifier, Lambda.LocShape.children_identifier, List.attach_nil,
        List.flatMap_nil, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hy
    subst hy; simp [hh]
  · exact Calls.initCallFrame_callEntryStore _ _ _ (by rw [swap_inputParams]; rfl)
      (by rw [swap_outOnly]; rfl) (by rw [swap_inputParams, swap_outOnly]; decide)


/-! ## Calls to `Swap` -/

/-- The heap `H` with the cells at `a` and `b` swapped. -/
private def swapH (H : Heap Int Lambda.SemValue) (a b : Int) : Heap Int Lambda.SemValue :=
  fun k => if k = a then H b else if k = b then H a else H k

/-- A cell an owned fragment allocates is allocated in the map holding the heap. -/
private theorem sel_ne_of_owned {f : Core.Expression.Factory}
    {m : Int → Lambda.SortDenote f.model.tcInterp (κ.sort f)} {Hf H : Heap Int Lambda.SemValue}
    (hsel : heapOf f.model (κ.keySort f) (κ.sort f) (κ.key f) (κ.unalloc f) m = Hf)
      (hext : Hf.Extends H) {k : Int}
    (hk : H k ≠ none) : selI f m k ≠ noneI f := by
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hk
  have h := hext k x hx
  rw [← hsel] at h
  intro hn
  have hnone : heapOf f.model (κ.keySort f) (κ.sort f) (κ.key f) (κ.unalloc f) m k = none := by
    have hn' : Core.selectInterp f.model (intS f) (κ.sort f) m k = κ.unalloc f := hn
    unfold heapOf cellOf; simp [hn']
  rw [hnone] at h; cases h

/-- The heap of a map holding the cells of `m` with those at `a` and `b` swapped is the heap of
    `m` with the cells a fragment owns, among them `a` and `b`, swapped there. -/
private theorem heapOf_swap {f : Core.Expression.Factory}
    {m m' : Int → Lambda.SortDenote f.model.tcInterp (κ.sort f)} {Hf H : Heap Int Lambda.SemValue}
    (hsel : heapOf f.model (κ.keySort f) (κ.sort f) (κ.key f) (κ.unalloc f) m = Hf)
      (hext : Hf.Extends H) {a b : Int}
    (ha : H a ≠ none) (hb : H b ≠ none)
    (h2a : selI f m' a = selI f m b) (h2b : selI f m' b = selI f m a)
    (hrest : ∀ k, k ≠ a → k ≠ b → selI f m' k = selI f m k) :
    heapOf f.model (κ.keySort f) (κ.sort f) (κ.key f) (κ.unalloc f) m' = Hf.overwrite H
      (swapH H a b) := by
  have hHf : ∀ k, H k ≠ none → heapOf f.model (κ.keySort f) (κ.sort f) (κ.key f)
    (κ.unalloc f) m k = H k := fun k hk => by
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hk
    rw [hsel, hext k x hx, hx]
  funext k
  unfold Heap.overwrite swapH
  by_cases hka : k = a
  · subst hka
    simp only [ha, ↓reduceIte]
    rw [← hHf b hb]
    show cellOf _ (selI f m' k) = cellOf _ (selI f m b)
    rw [h2a]
  · by_cases hkb : k = b
    · subst hkb
      simp only [hb, hka, ↓reduceIte]
      rw [← hHf a ha]
      show cellOf _ (selI f m' k) = cellOf _ (selI f m a)
      rw [h2b]
    · simp only [hka, hkb, ↓reduceIte]
      have hk : heapOf f.model (κ.keySort f) (κ.sort f) (κ.key f) (κ.unalloc f) m' k =
          heapOf f.model (κ.keySort f) (κ.sort f) (κ.key f) (κ.unalloc f) m k := by
        show cellOf _ (selI f m' k) = cellOf _ (selI f m k)
        rw [hrest k hka hkb]
      rw [hk]
      split
      · rw [hsel]
      · next hn => exact hHf k hn

/-- `dtFactory` resolves `Bool.And` to Core's conjunction. -/
private theorem dt_boolAnd :
    dtFactory["Bool.And"]? = some (Lambda.boolAndFunc (T := Core.CoreLParams)).func :=
  Core.Program.factoryBeforeProcedure_getElem?_of_core _ _ Core.coreFactory_boolAnd

/-- The store `σ` with `h` holding `vh`. -/
private def withH (σ : Core.CoreStore) (vh : Core.Expression.Val) : Core.CoreStore :=
  fun k => if k = hId then some vh else σ k

/-- The store `σ` with `h` holding `vh` and `old h` holding `vo`. -/
private def withHO (σ : Core.CoreStore) (vh vo : Core.Expression.Val) : Core.CoreStore :=
  fun k => if k = hId then some vh else if k = hOldId then some vo else σ k

/-- `old h` is not `h`. -/
private theorem hOld_ne : hOldId ≠ hId := by
  simp [hOldId, hId, Core.CoreIdent.mkOld, Core.CoreIdent.oldStr]

/-- `withH` puts `vh` at `h`. -/
private theorem withH_h (σ : Core.CoreStore) (vh : Core.Expression.Val) :
    withH σ vh hId = some vh := by simp [withH]

/-- `withH` reads a variable other than `h` off `σ`. -/
private theorem withH_other (σ : Core.CoreStore) (vh : Core.Expression.Val)
    {k : Core.Expression.Ident} (hk : k ≠ hId) : withH σ vh k = σ k := by simp [withH, hk]

/-- `withHO` puts `vh` at `h`. -/
private theorem withHO_h (σ : Core.CoreStore) (vh vo : Core.Expression.Val) :
    withHO σ vh vo hId = some vh := by simp [withHO]

/-- `withHO` puts `vo` at `old h`. -/
private theorem withHO_old (σ : Core.CoreStore) (vh vo : Core.Expression.Val) :
    withHO σ vh vo hOldId = some vo := by
  unfold withHO
  rw [ite_eq_right_of_eq_false _ _ (eq_false hOld_ne)]
  simp

/-- Maps holding the same heap hold the same cells. -/
private theorem selI_eq_of_heapOf_eq {f : Core.Expression.Factory}
    {m m' : Int → Lambda.SortDenote f.model.tcInterp (κ.sort f)}
    (h : heapOf f.model (κ.keySort f) (κ.sort f) (κ.key f) (κ.unalloc f) m =
      heapOf f.model (κ.keySort f) (κ.sort f) (κ.key f) (κ.unalloc f) m') (k : Int) :
    selI f m k = selI f m' k := by
  have hk := congrFun h k
  unfold heapOf at hk
  exact cellOf_inj.mp hk

/-- `owns` reads `h` as a heap. -/
private theorem ownsFrag_h (ty : Option Lambda.LMonoTy) (hy : (hId, ty) ∈ ownsFragE.freeVars) :
    ty = some (Core.SeparationSpec.heapTy .int κ.V) := by
  have h := List.all_eq_true.mp (show (ownsFragE.freeVars.all fun p =>
    p.1 != hId || p.2 == some heapTy) = true by native_decide) _ hy
  simp only [bne_self_eq_false, Bool.false_or, beq_iff_eq] at h
  exact h

/-- `swapped` reads `h` as a heap. -/
private theorem swapped_h (ty : Option Lambda.LMonoTy) (hy : (hId, ty) ∈ swappedFragE.freeVars) :
    ty = some (Core.SeparationSpec.heapTy .int κ.V) := by
  have h := List.all_eq_true.mp (show (swappedFragE.freeVars.all fun p =>
    p.1 != hId || p.2 == some heapTy) = true by native_decide) _ hy
  simp only [bne_self_eq_false, Bool.false_or, beq_iff_eq] at h
  exact h

/-- `swapped` reads `old h` as a heap. -/
private theorem swapped_old (ty : Option Lambda.LMonoTy)
    (hy : (Core.CoreIdent.mkOld hId.name, ty) ∈ swappedFragE.freeVars) :
    ty = some (Core.SeparationSpec.heapTy .int κ.V) := by
  have h := List.all_eq_true.mp (show (swappedFragE.freeVars.all fun p =>
    p.1 != Core.CoreIdent.mkOld hId.name || p.2 == some heapTy) = true by native_decide) _ hy
  simp only [bne_self_eq_false, Bool.false_or, beq_iff_eq] at h
  exact h

unseal Lambda.LExpr.lcAt in
/-- **A call to `Swap` is a local action**: from a fragment that allocates the cells at the
    address `jv` that `j` holds and at `jv + 1`, `call Swap(j, int.add(j, 1), inout h)` runs,
    `Swap`'s precondition holds on the whole heap, and the call swaps these two cells of the
    heap and changes no other: the rest of the heap is in the `hr` of `Swap`'s contract. -/
private theorem swap_call_local {P Q : HAssn Int}
    (hpre : ∀ ρ H, P ρ H →
      ∃ jv, ρ.store jId = some (intOf ρ.factory jv) ∧ H jv ≠ none ∧ H (jv + 1) ≠ none)
    (hpost : ∀ (ρ : Env Core.Expression) H jv σ'
      (m₀ m : Int → Lambda.SortDenote ρ.factory.model.tcInterp (κ.sort ρ.factory)),
      P ρ H → ρ.store jId = some (intOf ρ.factory jv) →
      ρ.store hId = some (heapVal ρ.factory m₀) →
      selI ρ.factory m jv = selI ρ.factory m₀ (jv + 1) →
      selI ρ.factory m (jv + 1) = selI ρ.factory m₀ jv →
      (∀ k, k ≠ jv → k ≠ jv + 1 → selI ρ.factory m k = selI ρ.factory m₀ k) →
      UpdateState Core.Expression ρ.store hId (heapVal ρ.factory m) σ' →
      Q { ρ with store := σ' } (swapH H jv (jv + 1))) :
    SeparationTotal.LocalTriple π testParams (HeapAt κ hId) dtFactory P [swapCall] Q := by
  intro H Hf
  refine Core.Logic.HoareTotal.Procedure.call_of_contract sortAST testParams "Swap" swapArgs _ _ _
    ⟨swapProc, swap_find, fun tys proc hinst => ?_⟩ ⟨_, swap_callee⟩
    (fun proc hlk _ _ _ _ _ hb => by
      obtain rfl := Option.some.inj (hlk.symm.trans swap_callee)
      rw [swap_abstract] at hb; cases hb)
    (fun proc hlk _ _ _ _ _ _ hb => by
      obtain rfl := Option.some.inj (hlk.symm.trans swap_callee)
      rw [swap_abstract] at hb; cases hb)
    ?_
    (fun _ _ _ _ _ _ _ =>
      _root_.Core.Specification.axiomsBeforeProcedureDecl_of_noAxioms (by native_decide) _)
    ?_ ?_
    (fun _ proc _ _ _ hlk ho _ => by
      obtain rfl := Option.some.inj (hlk.symm.trans swap_callee)
      rw [swap_abstract] at ho; cases ho)
    (fun _ proc _ _ _ _ _ hlk _ hb => by
      obtain rfl := Option.some.inj (hlk.symm.trans swap_callee)
      rw [swap_abstract] at hb; cases hb)
    ?_
  · -- `Swap` has no type parameters, its contract type-checks, and an abstract body asks for
    -- nothing.
    obtain ⟨rfl, rfl⟩ := (Core.Procedure.instantiateTypes_of_typeArgs_nil swap_mono).1 hinst
    refine ⟨by native_decide, ?_⟩
    rw [swap_abstract]; trivial
  · -- At the callee entry, `owns` holds on the whole heap, and the formals are typed.
    intro ρ₀ proc σAO ⟨hfac, ⟨m, hh, hsel⟩, hext, hp⟩ _ hlk hce
    obtain rfl := Option.some.inj (hlk.symm.trans swap_callee)
    obtain ⟨jv, hj, hHa, hHb⟩ := hpre ρ₀ H hp
    obtain rfl := swap_entry_vals hfac hh hj hce
    have hops := dt_bool_ops hfac
    refine ⟨⟨fun l c hmem world => .inl ⟨hfac, ?_⟩, hfac,
      fun id hid => ?_, fun id ty hmem => ?_, fun id ty hmem => ?_,
      Core.CallEntry.domIn_entryScope hce⟩, ?_⟩
    · change Core.Expression.eval ρ₀.factory (swapEntry _ _ _) c.expr = some (HasBool.ttVal _)
      rw [swap_pre_expr _ hmem]
      -- The heap splits into the two cells, which `owns` describes, and a rest.
      have hna := sel_ne_of_owned hsel hext hHa
      have hnb := sel_ne_of_owned hsel hext hHb
      obtain ⟨m₁, m₂, hsp, h1a, h1b, h1o⟩ := split_owned (hfac ▸ dt_mapSplit)
        (hfac ▸ dt_heapFactory.update) (hfac ▸ dt_mapConst) (by omega : jv ≠ jv + 1) hna hnb
      refine Core.SeparationSpec.eval_preWrap_of_frag (κ := κ) (hfac ▸ dt_mapSepConj)
        (hfac ▸ dt_mapSplit)
        (hfac ▸ dt_boolAnd) ownsFrag_h
        (swapEntry_h (intOf ρ₀.factory jv) (intOf ρ₀.factory (jv + 1)) (heapVal ρ₀.factory m))
        ((mapSplit_opInterp ρ₀.factory.model (hfac ▸ dt_mapSplit) (κ.keySort ρ₀.factory) _
          (κ.key ρ₀.factory) (κ.key_surj ρ₀.factory) m m₁ m₂ _).mp hsp)
        (σ' := withH (swapEntry (intOf ρ₀.factory jv) (intOf ρ₀.factory (jv + 1))
          (heapVal ρ₀.factory m)) (heapVal ρ₀.factory m₁)) (withH_h _ _)
        (fun y _ _ hy => withH_other _ _ hy) ?_
      exact eval_ownsAt hops (hfac ▸ dt_mapSepConj) (hfac ▸ dt_mapSplit)
        (hfac ▸ dt_heapFactory.update) (dt_singleton hfac) (x := hId) (withH_h _ _)
        ((withH_other _ _ (by decide)).trans (swapEntry_a _ _ _))
        ((withH_other _ _ (by decide)).trans (swapEntry_b _ _ _))
        (by omega) (h1a ▸ hna) (h1b ▸ hnb) h1o
    · rw [show ListMap.keys swapProc.header.getInoutParams = [hId] from by native_decide] at hid
      rw [List.mem_singleton] at hid
      subst hid
      exact (swapEntry_old _ _ _).trans (swapEntry_h _ _ _).symm
    · rw [swap_inputs] at hmem
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨_, swapEntry_a _ _ _, rfl⟩
      · exact ⟨_, swapEntry_b _ _ _, rfl⟩
      · exact ⟨_, swapEntry_h _ _ _, rfl⟩
    · rw [swap_outputs, List.mem_singleton, Prod.mk.injEq] at hmem
      obtain ⟨rfl, rfl⟩ := hmem
      exact ⟨_, swapEntry_h _ _ _, rfl⟩
    · simp [swap_abstract, Imperative.Body.isOpaque]
  · -- The assumed `swapped` says the two cells are swapped and the rest kept; the write-back
    -- puts the new map into the caller's `h`.
    intro ρ₀ proc ρ' σ' σAO ⟨hfac, ⟨m, hh, hsel⟩, hext, hp⟩ _ hlk hpostC hout hρ' hce hfr hcx
    obtain ⟨σρ, fρ⟩ := ρ'
    simp only at hρ'
    subst hρ'
    obtain rfl := Option.some.inj (hlk.symm.trans swap_callee)
    obtain ⟨jv, hj, hHa, hHb⟩ := hpre ρ₀ H hp
    obtain rfl := swap_entry_vals hfac hh hj hce
    have hops := dt_bool_ops hfac
    have hkeys : ListMap.keys swapProc.header.outputs = [hId] := by native_decide
    have ha' : σρ aId = some (intOf ρ₀.factory jv) :=
      (storeFrame_at hfr (k := aId) (by rw [hkeys]; decide)).trans (swapEntry_a _ _ _)
    have hb' : σρ bId = some (intOf ρ₀.factory (jv + 1)) :=
      (storeFrame_at hfr (k := bId) (by rw [hkeys]; decide)).trans (swapEntry_b _ _ _)
    have hold' : σρ hOldId = some (heapVal ρ₀.factory m) :=
      (storeFrame_at hfr (k := hOldId) (by rw [hkeys]; simp [hOldId, hId, Core.CoreIdent.mkOld,
        Core.CoreIdent.oldStr])).trans (swapEntry_old _ _ _)
    obtain ⟨u, hu, huty⟩ := hout hId heapTy (by rw [swap_outputs]; simp)
    obtain ⟨⟨label, check⟩, hmem, hattr, hce'⟩ := swap_post_mem
    rcases hpostC label check hmem hattr (someValuation _) with ⟨_, hex⟩ | ⟨hne, _⟩
    · change Core.Expression.eval ρ₀.factory σρ check.expr =
        some (HasBool.ttVal ρ₀.factory) at hex
      simp only at hce'
      rw [hce'] at hex
      obtain ⟨u', hu', hutc⟩ := Lambda.LExpr.denoteEval_defines hex hId (by native_decide)
      cases hu.symm.trans hu'
      obtain ⟨m₂, hm₂⟩ := val_of_typed (s := heapSort ρ₀.factory) hu hutc huty
      -- The final heap splits into a fragment and a rest, and the entry heap into the entry
      -- fragment and the same rest; `swapped` holds of the fragments, and `owns` of a map with
      -- the cells of the entry fragment.
      obtain ⟨mF, f0, r, hsF, hs0, hQ, p0, hc0, hP⟩ :=
        Core.SeparationSpec.frag_of_eval_postWrap (κ := κ) (hfac ▸ dt_mapSepConj)
          (hfac ▸ dt_mapSplit) (hfac ▸ dt_boolAnd) (P := ownsFragE) (Q := swappedFragE) rfl
          ownsFrag_h rfl swapped_h swapped_old hm₂ hold' hex
      have hqs := hQ (withHO σρ (heapVal ρ₀.factory mF) (heapVal ρ₀.factory f0))
        (withHO_h _ _ _) (withHO_old _ _ _)
        (fun y _ _ hyh hyo => by simp [withHO, hyh, show y ≠ hOldId from hyo])
      have hqo := hP (withHO σρ (heapVal ρ₀.factory p0) (heapVal ρ₀.factory m)) (withHO_h _ _ _)
        (fun y _ _ hyh => by
          by_cases hyo : y = hOldId
          · subst hyo; rw [withHO_old]; exact hold'.symm
          · simp [withHO, hyh, hyo])
      have hwa : withHO σρ (heapVal ρ₀.factory mF) (heapVal ρ₀.factory f0) aId =
          some (intOf ρ₀.factory jv) := by
        simp only [withHO, show aId ≠ hId by decide, ↓reduceIte,
          show aId ≠ hOldId by simp [aId, hOldId, Core.CoreIdent.mkOld, Core.CoreIdent.oldStr]]
        exact ha'
      have hwb : withHO σρ (heapVal ρ₀.factory mF) (heapVal ρ₀.factory f0) bId =
          some (intOf ρ₀.factory (jv + 1)) := by
        simp only [withHO, show bId ≠ hId by decide, ↓reduceIte,
          show bId ≠ hOldId by simp [bId, hOldId, Core.CoreIdent.mkOld, Core.CoreIdent.oldStr]]
        exact hb'
      obtain ⟨hFa, hFb, hFo⟩ := swappedFrag_of_eval hops (hfac ▸ dt_mapSepConj)
        (hfac ▸ dt_mapSplit) (dt_pointsTo hfac) (m := mF) (mo := f0) (withHO_h _ _ _)
        (withHO_old _ _ _) hwa hwb hqs
      have hpa : withHO σρ (heapVal ρ₀.factory p0) (heapVal ρ₀.factory m) aId =
          some (intOf ρ₀.factory jv) := by
        simp only [withHO, show aId ≠ hId by decide, ↓reduceIte,
          show aId ≠ hOldId by simp [aId, hOldId, Core.CoreIdent.mkOld, Core.CoreIdent.oldStr]]
        exact ha'
      have hpb : withHO σρ (heapVal ρ₀.factory p0) (heapVal ρ₀.factory m) bId =
          some (intOf ρ₀.factory (jv + 1)) := by
        simp only [withHO, show bId ≠ hId by decide, ↓reduceIte,
          show bId ≠ hOldId by simp [bId, hOldId, Core.CoreIdent.mkOld, Core.CoreIdent.oldStr]]
        exact hb'
      obtain ⟨-, h0a, h0b, h0o⟩ := ownsFrag_of_eval hops (hfac ▸ dt_mapSepConj)
        (hfac ▸ dt_mapSplit) (dt_singleton hfac) (x := hId) (m := p0)
        (withHO_h _ _ _) hpa hpb hqo
      rw [selI_eq_of_heapOf_eq hc0] at h0a h0b
      replace h0o := fun k hka hkb => (selI_eq_of_heapOf_eq hc0 k).symm.trans (h0o k hka hkb)
      obtain ⟨h2a, h2b, hrest⟩ := swap_cells_of_splits (hfac ▸ dt_mapSplit)
        ((mapSplit_opInterp ρ₀.factory.model (hfac ▸ dt_mapSplit) (κ.keySort ρ₀.factory) _
          (κ.key ρ₀.factory) (κ.key_surj ρ₀.factory) m₂ mF r _).mpr hsF)
        ((mapSplit_opInterp ρ₀.factory.model (hfac ▸ dt_mapSplit) (κ.keySort ρ₀.factory) _
          (κ.key ρ₀.factory) (κ.key_surj ρ₀.factory) m f0 r _).mpr hs0)
        h0a h0b h0o hFa hFb hFo
      obtain ⟨_, vals, hRV, hUpd, -⟩ := hcx
      rw [swap_outputParams] at hRV
      cases hRV with
      | read_some hy' _ hRV2 =>
        cases hRV2
        cases hy'.symm.trans hm₂
        cases hUpd with
        | update_some hupd hUpd2 =>
          cases hUpd2
          have hupd' := hupd
          obtain ⟨_, hnew, _⟩ := hupd
          refine ⟨hfac, swapH H jv (jv + 1), fun k hk => ?_, ⟨m₂, hnew, ?_⟩,
            hpost ρ₀ H jv σ' m m₂ hp hj hh h2a h2b hrest hupd'⟩
          · have hka : k ≠ jv := fun h => hHa (by rw [← h]; exact hk)
            have hkb : k ≠ jv + 1 := fun h => hHb (by rw [← h]; exact hk)
            unfold swapH
            simp only [hka, hkb, ↓reduceIte]
            exact hk
          · exact heapOf_swap hsel hext hHa hHb h2a h2b hrest
    · exact absurd hfac hne
  · -- The call has a callee entry store.
    intro ρ₀ proc ⟨hfac, ⟨m, hh, _⟩, _, hp⟩ _ hlk
    obtain rfl := Option.some.inj (hlk.symm.trans swap_callee)
    obtain ⟨jv, hj, -⟩ := hpre ρ₀ H hp
    exact ⟨_, swap_callEntry hfac hh hj⟩
  · -- The entry store, where `h` holds the caller's map, writes back into `h`.
    intro ρ₀ proc σAO ⟨hfac, ⟨m, hh, _⟩, _, hp⟩ _ hlk _ hce
    obtain rfl := Option.some.inj (hlk.symm.trans swap_callee)
    obtain ⟨jv, hj, -⟩ := hpre ρ₀ H hp
    obtain rfl := swap_entry_vals hfac hh hj hce
    refine ⟨SemanticStore.update ρ₀.store hId (heapVal ρ₀.factory m),
      by simp [CallArg.getLhs], [heapVal ρ₀.factory m], ?_, ?_, ?_⟩
    · rw [swap_outputParams]; exact .read_some (swapEntry_h _ _ _) rfl .read_none
    · exact .update_some (UpdateState.of_update hh) .update_none
    · exact .cons (Core.valueOfStoredTy_ground (V := heapTy) rfl hh _) .nil


unseal Lambda.LExpr.lcAt in
/-- **A call to `Swap` is a local action**, under partial correctness: from a fragment that
    allocates the cells at the address `jv` that `j` holds and at `jv + 1`, `Swap`'s
    precondition holds on the whole heap at `call Swap(j, int.add(j, 1), inout h)`, and a call
    that finishes swaps these two cells of the heap and changes no other. -/
private theorem swap_call_local_partial {P Q : HAssn Int}
    (hpre : ∀ ρ H, P ρ H →
      ∃ jv, ρ.store jId = some (intOf ρ.factory jv) ∧ H jv ≠ none ∧ H (jv + 1) ≠ none)
    (hpost : ∀ (ρ : Env Core.Expression) H jv σ'
      (m₀ m : Int → Lambda.SortDenote ρ.factory.model.tcInterp (κ.sort ρ.factory)),
      P ρ H → ρ.store jId = some (intOf ρ.factory jv) →
      ρ.store hId = some (heapVal ρ.factory m₀) →
      selI ρ.factory m jv = selI ρ.factory m₀ (jv + 1) →
      selI ρ.factory m (jv + 1) = selI ρ.factory m₀ jv →
      (∀ k, k ≠ jv → k ≠ jv + 1 → selI ρ.factory m k = selI ρ.factory m₀ k) →
      UpdateState Core.Expression ρ.store hId (heapVal ρ.factory m) σ' →
      Q { ρ with store := σ' } (swapH H jv (jv + 1))) :
    Separation.LocalTriple π testParams (HeapAt κ hId) dtFactory P [swapCall] Q := by
  intro H Hf
  refine Core.Logic.Hoare.Procedure.call_of_contract sortAST testParams "Swap" swapArgs _ _ _
    ⟨swapProc, swap_find, fun tys proc hinst => ?_⟩
    (fun proc hlk _ _ _ _ _ hb => by
      obtain rfl := Option.some.inj (hlk.symm.trans swap_callee)
      rw [swap_abstract] at hb; cases hb)
    (fun proc hlk _ _ _ _ _ _ hb => by
      obtain rfl := Option.some.inj (hlk.symm.trans swap_callee)
      rw [swap_abstract] at hb; cases hb)
    ?_
    (fun _ _ _ _ _ _ _ =>
      _root_.Core.Specification.axiomsBeforeProcedureDecl_of_noAxioms (by native_decide) _)
    ?_
  · -- `Swap` has no type parameters, its contract type-checks, and an abstract body asks for
    -- nothing.
    obtain ⟨rfl, rfl⟩ := (Core.Procedure.instantiateTypes_of_typeArgs_nil swap_mono).1 hinst
    refine ⟨by native_decide, ?_⟩
    rw [swap_abstract]; trivial
  · -- At the callee entry, `owns` holds on the whole heap, and the formals are typed.
    intro ρ₀ proc σAO ⟨hfac, ⟨m, hh, hsel⟩, hext, hp⟩ _ hlk hce
    obtain rfl := Option.some.inj (hlk.symm.trans swap_callee)
    obtain ⟨jv, hj, hHa, hHb⟩ := hpre ρ₀ H hp
    obtain rfl := swap_entry_vals hfac hh hj hce
    have hops := dt_bool_ops hfac
    refine ⟨⟨fun l c hmem world => .inl ⟨hfac, ?_⟩, hfac,
      fun id hid => ?_, fun id ty hmem => ?_, fun id ty hmem => ?_,
      Core.CallEntry.domIn_entryScope hce⟩, ?_⟩
    · change Core.Expression.eval ρ₀.factory (swapEntry _ _ _) c.expr = some (HasBool.ttVal _)
      rw [swap_pre_expr _ hmem]
      -- The heap splits into the two cells, which `owns` describes, and a rest.
      have hna := sel_ne_of_owned hsel hext hHa
      have hnb := sel_ne_of_owned hsel hext hHb
      obtain ⟨m₁, m₂, hsp, h1a, h1b, h1o⟩ := split_owned (hfac ▸ dt_mapSplit)
        (hfac ▸ dt_heapFactory.update) (hfac ▸ dt_mapConst) (by omega : jv ≠ jv + 1) hna hnb
      refine Core.SeparationSpec.eval_preWrap_of_frag (κ := κ) (hfac ▸ dt_mapSepConj)
        (hfac ▸ dt_mapSplit)
        (hfac ▸ dt_boolAnd) ownsFrag_h
        (swapEntry_h (intOf ρ₀.factory jv) (intOf ρ₀.factory (jv + 1)) (heapVal ρ₀.factory m))
        ((mapSplit_opInterp ρ₀.factory.model (hfac ▸ dt_mapSplit) (κ.keySort ρ₀.factory) _
          (κ.key ρ₀.factory) (κ.key_surj ρ₀.factory) m m₁ m₂ _).mp hsp)
        (σ' := withH (swapEntry (intOf ρ₀.factory jv) (intOf ρ₀.factory (jv + 1))
          (heapVal ρ₀.factory m)) (heapVal ρ₀.factory m₁)) (withH_h _ _)
        (fun y _ _ hy => withH_other _ _ hy) ?_
      exact eval_ownsAt hops (hfac ▸ dt_mapSepConj) (hfac ▸ dt_mapSplit)
        (hfac ▸ dt_heapFactory.update) (dt_singleton hfac) (x := hId) (withH_h _ _)
        ((withH_other _ _ (by decide)).trans (swapEntry_a _ _ _))
        ((withH_other _ _ (by decide)).trans (swapEntry_b _ _ _))
        (by omega) (h1a ▸ hna) (h1b ▸ hnb) h1o
    · rw [show ListMap.keys swapProc.header.getInoutParams = [hId] from by native_decide] at hid
      rw [List.mem_singleton] at hid
      subst hid
      exact (swapEntry_old _ _ _).trans (swapEntry_h _ _ _).symm
    · rw [swap_inputs] at hmem
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨_, swapEntry_a _ _ _, rfl⟩
      · exact ⟨_, swapEntry_b _ _ _, rfl⟩
      · exact ⟨_, swapEntry_h _ _ _, rfl⟩
    · rw [swap_outputs, List.mem_singleton, Prod.mk.injEq] at hmem
      obtain ⟨rfl, rfl⟩ := hmem
      exact ⟨_, swapEntry_h _ _ _, rfl⟩
    · simp [swap_abstract, Imperative.Body.isOpaque]
  · -- The assumed `swapped` says the two cells are swapped and the rest kept; the write-back
    -- puts the new map into the caller's `h`.
    intro ρ₀ proc ρ' σ' σAO ⟨hfac, ⟨m, hh, hsel⟩, hext, hp⟩ _ hlk hpostC hout hρ' hce hfr hcx
    obtain ⟨σρ, fρ⟩ := ρ'
    simp only at hρ'
    subst hρ'
    obtain rfl := Option.some.inj (hlk.symm.trans swap_callee)
    obtain ⟨jv, hj, hHa, hHb⟩ := hpre ρ₀ H hp
    obtain rfl := swap_entry_vals hfac hh hj hce
    have hops := dt_bool_ops hfac
    have hkeys : ListMap.keys swapProc.header.outputs = [hId] := by native_decide
    have ha' : σρ aId = some (intOf ρ₀.factory jv) :=
      (storeFrame_at hfr (k := aId) (by rw [hkeys]; decide)).trans (swapEntry_a _ _ _)
    have hb' : σρ bId = some (intOf ρ₀.factory (jv + 1)) :=
      (storeFrame_at hfr (k := bId) (by rw [hkeys]; decide)).trans (swapEntry_b _ _ _)
    have hold' : σρ hOldId = some (heapVal ρ₀.factory m) :=
      (storeFrame_at hfr (k := hOldId) (by rw [hkeys]; simp [hOldId, hId, Core.CoreIdent.mkOld,
        Core.CoreIdent.oldStr])).trans (swapEntry_old _ _ _)
    obtain ⟨u, hu, huty⟩ := hout hId heapTy (by rw [swap_outputs]; simp)
    obtain ⟨⟨label, check⟩, hmem, hattr, hce'⟩ := swap_post_mem
    rcases hpostC label check hmem hattr (someValuation _) with ⟨_, hex⟩ | ⟨hne, _⟩
    · change Core.Expression.eval ρ₀.factory σρ check.expr =
        some (HasBool.ttVal ρ₀.factory) at hex
      simp only at hce'
      rw [hce'] at hex
      obtain ⟨u', hu', hutc⟩ := Lambda.LExpr.denoteEval_defines hex hId (by native_decide)
      cases hu.symm.trans hu'
      obtain ⟨m₂, hm₂⟩ := val_of_typed (s := heapSort ρ₀.factory) hu hutc huty
      -- The final heap splits into a fragment and a rest, and the entry heap into the entry
      -- fragment and the same rest; `swapped` holds of the fragments, and `owns` of a map with
      -- the cells of the entry fragment.
      obtain ⟨mF, f0, r, hsF, hs0, hQ, p0, hc0, hP⟩ :=
        Core.SeparationSpec.frag_of_eval_postWrap (κ := κ) (hfac ▸ dt_mapSepConj)
          (hfac ▸ dt_mapSplit) (hfac ▸ dt_boolAnd) (P := ownsFragE) (Q := swappedFragE) rfl
          ownsFrag_h rfl swapped_h swapped_old hm₂ hold' hex
      have hqs := hQ (withHO σρ (heapVal ρ₀.factory mF) (heapVal ρ₀.factory f0))
        (withHO_h _ _ _) (withHO_old _ _ _)
        (fun y _ _ hyh hyo => by simp [withHO, hyh, show y ≠ hOldId from hyo])
      have hqo := hP (withHO σρ (heapVal ρ₀.factory p0) (heapVal ρ₀.factory m)) (withHO_h _ _ _)
        (fun y _ _ hyh => by
          by_cases hyo : y = hOldId
          · subst hyo; rw [withHO_old]; exact hold'.symm
          · simp [withHO, hyh, hyo])
      have hwa : withHO σρ (heapVal ρ₀.factory mF) (heapVal ρ₀.factory f0) aId =
          some (intOf ρ₀.factory jv) := by
        simp only [withHO, show aId ≠ hId by decide, ↓reduceIte,
          show aId ≠ hOldId by simp [aId, hOldId, Core.CoreIdent.mkOld, Core.CoreIdent.oldStr]]
        exact ha'
      have hwb : withHO σρ (heapVal ρ₀.factory mF) (heapVal ρ₀.factory f0) bId =
          some (intOf ρ₀.factory (jv + 1)) := by
        simp only [withHO, show bId ≠ hId by decide, ↓reduceIte,
          show bId ≠ hOldId by simp [bId, hOldId, Core.CoreIdent.mkOld, Core.CoreIdent.oldStr]]
        exact hb'
      obtain ⟨hFa, hFb, hFo⟩ := swappedFrag_of_eval hops (hfac ▸ dt_mapSepConj)
        (hfac ▸ dt_mapSplit) (dt_pointsTo hfac) (m := mF) (mo := f0) (withHO_h _ _ _)
        (withHO_old _ _ _) hwa hwb hqs
      have hpa : withHO σρ (heapVal ρ₀.factory p0) (heapVal ρ₀.factory m) aId =
          some (intOf ρ₀.factory jv) := by
        simp only [withHO, show aId ≠ hId by decide, ↓reduceIte,
          show aId ≠ hOldId by simp [aId, hOldId, Core.CoreIdent.mkOld, Core.CoreIdent.oldStr]]
        exact ha'
      have hpb : withHO σρ (heapVal ρ₀.factory p0) (heapVal ρ₀.factory m) bId =
          some (intOf ρ₀.factory (jv + 1)) := by
        simp only [withHO, show bId ≠ hId by decide, ↓reduceIte,
          show bId ≠ hOldId by simp [bId, hOldId, Core.CoreIdent.mkOld, Core.CoreIdent.oldStr]]
        exact hb'
      obtain ⟨-, h0a, h0b, h0o⟩ := ownsFrag_of_eval hops (hfac ▸ dt_mapSepConj)
        (hfac ▸ dt_mapSplit) (dt_singleton hfac) (x := hId) (m := p0)
        (withHO_h _ _ _) hpa hpb hqo
      rw [selI_eq_of_heapOf_eq hc0] at h0a h0b
      replace h0o := fun k hka hkb => (selI_eq_of_heapOf_eq hc0 k).symm.trans (h0o k hka hkb)
      obtain ⟨h2a, h2b, hrest⟩ := swap_cells_of_splits (hfac ▸ dt_mapSplit)
        ((mapSplit_opInterp ρ₀.factory.model (hfac ▸ dt_mapSplit) (κ.keySort ρ₀.factory) _
          (κ.key ρ₀.factory) (κ.key_surj ρ₀.factory) m₂ mF r _).mpr hsF)
        ((mapSplit_opInterp ρ₀.factory.model (hfac ▸ dt_mapSplit) (κ.keySort ρ₀.factory) _
          (κ.key ρ₀.factory) (κ.key_surj ρ₀.factory) m f0 r _).mpr hs0)
        h0a h0b h0o hFa hFb hFo
      obtain ⟨_, vals, hRV, hUpd, -⟩ := hcx
      rw [swap_outputParams] at hRV
      cases hRV with
      | read_some hy' _ hRV2 =>
        cases hRV2
        cases hy'.symm.trans hm₂
        cases hUpd with
        | update_some hupd hUpd2 =>
          cases hUpd2
          have hupd' := hupd
          obtain ⟨_, hnew, _⟩ := hupd
          refine ⟨hfac, swapH H jv (jv + 1), fun k hk => ?_, ⟨m₂, hnew, ?_⟩,
            hpost ρ₀ H jv σ' m m₂ hp hj hh h2a h2b hrest hupd'⟩
          · have hka : k ≠ jv := fun h => hHa (by rw [← h]; exact hk)
            have hkb : k ≠ jv + 1 := fun h => hHb (by rw [← h]; exact hk)
            unfold swapH
            simp only [hka, hkb, ↓reduceIte]
            exact hk
          · exact heapOf_swap hsel hext hHa hHb h2a h2b hrest
    · exact absurd hfac hne

/-! ## `Sort` in separation logic -/

/-- An update of `z` leaves every other variable alone. -/
private theorem keep {σ σ' : Core.CoreStore} {z w : Core.Expression.Ident}
    (hrest : ∀ y, z ≠ y → σ' y = σ y)
    (hne : z ≠ w := by first | decide | simp [hId, iId, jId, loId, nId]) : σ' w = σ w :=
  hrest w hne

/-- The data of the cell at each address of the map `m`, read with the model's `Option..val`
    and `Cell..data`. -/
private noncomputable abbrev dataOf (f : Core.Expression.Factory)
    (m : Int → Lambda.SortDenote f.model.tcInterp (κ.sort f)) (k : Int) : Strata.SmtStr :=
  dataI f (selI f m k)

/-- The data `d` at `lo + iv, …, lo + n - 1` is sorted, and every cell from `lo` before one of
    these holds data at most that cell's. -/
private def Done (lo n iv : Int) (d : Int → Strata.SmtStr) : Prop :=
  ∀ p q, lo ≤ p → p < q → q < lo + n → lo + iv ≤ q → ¬ d q < d p

/-- The cell at `jv` holds data at least that of every cell from `lo` before it. -/
private def MaxAt (lo jv : Int) (d : Int → Strata.SmtStr) : Prop :=
  ∀ p, lo ≤ p → p < jv → ¬ d jv < d p

/-- The data `d` at `lo, …, lo + n - 1` is sorted. -/
private def Sorted (lo n : Int) (d : Int → Strata.SmtStr) : Prop :=
  ∀ k, lo ≤ k → k + 1 < lo + n → ¬ d (k + 1) < d k

/-- What the inner loop keeps, with `i` holding `iv` and `j` holding `jv`. -/
private abbrev DM (lo n iv jv : Int) (d : Int → Strata.SmtStr) : Prop :=
  Done lo n iv d ∧ MaxAt lo jv d

section Assertions

variable (lo n : Int) (fz : Core.Expression.Factory) (H₀ : Heap Int Lambda.SemValue)

/-- The fragment agrees with the entry fragment `H₀` outside the cells `lo, …, lo + n - 1`,
    and allocates these. -/
private def Frm (H : Heap Int Lambda.SemValue) : Prop :=
  (∀ k, ¬(lo ≤ k ∧ k < lo + n) → H k = H₀ k) ∧ ∀ k, lo ≤ k ∧ k < lo + n → H k ≠ none

/-- The runtime factory is `fz`, `lo` and `n` hold their values, `h` holds a map whose data
    satisfy `S`, and the fragment is `Frm`. -/
private abbrev Base (S : (Int → Strata.SmtStr) → Prop) : HAssn Int := fun ρ H =>
  (ρ.factory = fz ∧ ρ.store loId = some (intOf ρ.factory lo) ∧
    ρ.store nId = some (intOf ρ.factory n) ∧
    ∃ m, ρ.store hId = some (heapVal ρ.factory m) ∧ S (dataOf ρ.factory m)) ∧
    Frm lo n H₀ H

/-- The outer loop's invariant: `i` holds some `iv` at most `n`, and the cells from `lo + iv`
    are in place. -/
private abbrev InvO : HAssn Int := fun ρ H =>
  ∃ iv, Base lo n fz H₀ (Done lo n iv) ρ H ∧ ρ.store iId = some (intOf ρ.factory iv) ∧ iv ≤ n

/-- In the outer loop's body, `i` holds `iv`, between `2` and `n`, and the data satisfy `S`. -/
private abbrev Loop (iv : Int) (S : (Int → Strata.SmtStr) → Prop) : HAssn Int := fun ρ H =>
  Base lo n fz H₀ S ρ H ∧ ρ.store iId = some (intOf ρ.factory iv) ∧ 1 < iv ∧ iv ≤ n

/-- The outer loop's body starts with the cells from `lo + iv` in place. -/
private abbrev Fix (iv : Int) : HAssn Int := Loop lo n fz H₀ iv (Done lo n iv)

/-- The inner loop's invariant: `j` holds some `jv` from `lo` to `lo + iv - 1`, the cell at
    `jv` holding the largest data so far. -/
private abbrev InvI (iv : Int) : HAssn Int := fun ρ H =>
  ∃ jv, Loop lo n fz H₀ iv (DM lo n iv jv) ρ H ∧ ρ.store jId = some (intOf ρ.factory jv) ∧
    lo ≤ jv ∧ jv + 1 ≤ lo + iv

/-- In the inner loop's body, `j` holds `jv`, with `jv + 1 < lo + iv`. -/
private abbrev FixJ (iv jv : Int) : HAssn Int := fun ρ H =>
  Loop lo n fz H₀ iv (DM lo n iv jv) ρ H ∧ ρ.store jId = some (intOf ρ.factory jv) ∧
    lo ≤ jv ∧ jv + 1 < lo + iv

/-- In the inner loop's body, after the comparison: the cell at `jv + 1` holds the largest data
    so far. -/
private abbrev Mid (iv jv : Int) : HAssn Int := fun ρ H =>
  Loop lo n fz H₀ iv (DM lo n iv (jv + 1)) ρ H ∧ ρ.store jId = some (intOf ρ.factory jv) ∧
    lo ≤ jv ∧ jv + 1 < lo + iv

end Assertions

/-- The outer loop's measure: `i`. -/
private noncomputable abbrev Mo (ρ : Env Core.Expression) : Nat :=
  (intIn ρ.factory (ρ.store iId)).toNat

/-- The inner loop's measure: `lo + i - j`. -/
private noncomputable abbrev Mi (ρ : Env Core.Expression) : Nat :=
  (intIn ρ.factory (ρ.store loId) + intIn ρ.factory (ρ.store iId) -
    intIn ρ.factory (ρ.store jId)).toNat

/-- An update of a variable other than `lo`, `n` and `h` keeps `Base`. -/
private theorem base_keep {lo n : Int} {fz : Core.Expression.Factory}
    {H₀ H : Heap Int Lambda.SemValue} {S : (Int → Strata.SmtStr) → Prop} {ρ : Env Core.Expression}
    {σ' : Core.CoreStore} {z : Core.Expression.Ident} (hrest : ∀ y, z ≠ y → σ' y = ρ.store y)
    (hb : Base lo n fz H₀ S ρ H)
    (hzl : z ≠ loId := by decide) (hzn : z ≠ nId := by decide) (hzh : z ≠ hId := by decide) :
    Base lo n fz H₀ S { ρ with store := σ' } H := by
  obtain ⟨⟨hf, hl, hnn, m, hm, hS⟩, hs⟩ := hb
  exact ⟨⟨hf, (hrest _ hzl).trans hl, (hrest _ hzn).trans hnn, m, (hrest _ hzh).trans hm, hS⟩,
    hs⟩

/-- A map is determined by its value. -/
private theorem heapVal_inj {f : Core.Expression.Factory}
    {m m' : Int → Lambda.SortDenote f.model.tcInterp (κ.sort f)}
    (h : heapVal f m = heapVal f m') : m = m' := by
  injection h

/-- Swapping two cells of the segment keeps `Frm`. -/
private theorem frm_swap {lo n : Int} {H₀ H : Heap Int Lambda.SemValue} (hs : Frm lo n H₀ H)
    {a b : Int} (ha : lo ≤ a ∧ a < lo + n) (hb : lo ≤ b ∧ b < lo + n) :
    Frm lo n H₀ (swapH H a b) := by
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · have hka : k ≠ a := fun h => hk (h ▸ ha)
    have hkb : k ≠ b := fun h => hk (h ▸ hb)
    unfold swapH
    simp only [hka, hkb, ↓reduceIte]
    exact hs.1 k hk
  · unfold swapH
    by_cases hka : k = a
    · subst hka; simp only [↓reduceIte]; exact hs.2 b hb
    · by_cases hkb : k = b
      · subst hkb; simp only [hka, ↓reduceIte]; exact hs.2 a ha
      · simp only [hka, hkb, ↓reduceIte]; exact hs.2 k hk

/-- A swap of the cells at `jv` and `jv + 1`, out of order, moves the largest data so far to
    `jv + 1`. -/
private theorem dm_swap {lo n iv jv : Int} {d d' : Int → Strata.SmtStr} (h : DM lo n iv jv d)
    (hlo : lo ≤ jv) (hlt : jv + 1 < lo + iv) (hgt : d (jv + 1) < d jv)
    (ha : d' jv = d (jv + 1)) (hb : d' (jv + 1) = d jv)
    (hr : ∀ k, k ≠ jv → k ≠ jv + 1 → d' k = d k) : DM lo n iv (jv + 1) d' := by
  refine ⟨fun p q hp hpq hq hiq => ?_, fun p hp hpj => ?_⟩
  · rw [hr q (by omega) (by omega)]
    by_cases hpa : p = jv
    · subst hpa; rw [ha]; exact h.1 _ q (by omega) (by omega) hq hiq
    · by_cases hpb : p = jv + 1
      · subst hpb; rw [hb]; exact h.1 _ q (by omega) (by omega) hq hiq
      · rw [hr p hpa hpb]; exact h.1 p q hp hpq hq hiq
  · rw [hb]
    by_cases hpa : p = jv
    · subst hpa; rw [ha]; exact List.lt_asymm hgt
    · rw [hr p hpa (by omega)]; exact h.2 p hp (by omega)

/-- Cells at `jv` and `jv + 1` in order leave the largest data so far at `jv + 1`. -/
private theorem dm_keep {lo n iv jv : Int} {d : Int → Strata.SmtStr} (h : DM lo n iv jv d)
    (hle : ¬ d (jv + 1) < d jv) : DM lo n iv (jv + 1) d := by
  refine ⟨h.1, fun p hp hpj => ?_⟩
  by_cases hpa : p = jv
  · subst hpa; exact hle
  · exact List.le_trans (h.2 p hp (by omega)) hle

/-- At the end of a pass, the cell at `lo + iv - 1` is in place too. -/
private theorem done_step {lo n iv jv : Int} {d : Int → Strata.SmtStr} (h : DM lo n iv jv d)
    (hj : jv + 1 = lo + iv) : Done lo n (iv - 1) d := by
  intro p q hp hpq hq hiq
  by_cases hq' : lo + iv ≤ q
  · exact h.1 p q hp hpq hq hq'
  · obtain rfl : q = jv := by omega
    exact h.2 p hp hpq

/-- The comparison `cellLt(h[j + 1], h[j])` evaluates to whether the data at `j + 1` comes
    before that at `j`, where `h` holds a heap and `j` an integer. -/
private theorem eval_cmp {ρ : Env Core.Expression} (hF : ρ.factory.factory = dtFactory)
    {m : Int → Lambda.SortDenote ρ.factory.model.tcInterp (κ.sort ρ.factory)} {jv : Int}
    (hh : ρ.store hId = some (heapVal ρ.factory m))
    (hj : ρ.store jId = some (intOf ρ.factory jv)) :
    Core.Expression.eval ρ.factory ρ.store cmpE =
      some (Lambda.SemValue.ofBool ρ.factory.model.tcInterp
        (decide (dataOf ρ.factory m (jv + 1) < dataOf ρ.factory m jv))) :=
  Core.eval_app2_op "cellLt" (c := .bool) rfl rfl rfl
    (Core.eval_select (V := cellTy) rfl rfl (Core.eval_fvar _ hh rfl) (eval_succ hF hj))
    (Core.eval_select (V := cellTy) rfl rfl (Core.eval_fvar _ hh rfl) (Core.eval_fvar_int _ hj))
    (cellLt_iff (dt_cellLt hF) (hF ▸ dt_strLt) _ _)

/-- **The inner loop's body**, from `j` holding `jv`: the comparison, a swap of the cells at
    `jv` and `jv + 1` when they are out of order, and `j := j + 1`. -/
private theorem inner_body {lo n iv jv : Int} {fz : Core.Expression.Factory}
    {H₀ : Heap Int Lambda.SemValue} (hfz : fz.factory = dtFactory) :
    SeparationTotal.Triple π testParams (HeapAt κ hId) dtFactory (FixJ lo n fz H₀ iv jv)
      innerBody (fun ρ H => InvI lo n fz H₀ iv ρ H ∧ Mi ρ < (lo + iv - jv).toNat) := by
  refine SeparationTotal.Triple.seq π (Q := Mid lo n fz H₀ iv jv) ?_ ?_ (by covered)
  · refine SeparationTotal.Triple.ite π
      (fun ρ H hf ⟨⟨⟨⟨_, _, _, _, hh, _⟩, _⟩, _⟩, hj, _⟩ =>
        Core.eval_tt_or_ff_of_ofBool (eval_cmp hf hh hj))
      (SeparationTotal.Triple.of_local π (swap_call_local ?_ ?_))
      (SeparationTotal.Triple.consequence π (SeparationTotal.Triple.nil π _)
        ?_ (fun _ _ h => h)) (by native_decide) (by native_decide)
    · rintro ρ H ⟨⟨⟨⟨_, hs⟩, _, _, hin⟩, hj, hlo, hlt⟩, _⟩
      exact ⟨jv, hj, hs.2 jv ⟨hlo, by omega⟩, hs.2 (jv + 1) ⟨by omega, by omega⟩⟩
    · rintro ρ H jv' σ' m₀ m' ⟨⟨⟨⟨⟨hb0, hl, hnn, m, hm, hS⟩, hs⟩, hi, h1, hin⟩, hj, hlo, hlt⟩, hg⟩
        hj' hh0 h2a h2b hrest' hup
      obtain rfl := Lambda.SemValue.ofInt_injective (Option.some.inj (hj.symm.trans hj'))
      obtain rfl := heapVal_inj (Option.some.inj (hm.symm.trans hh0))
      have hf : ρ.factory.factory = dtFactory := hb0 ▸ hfz
      have hgt := of_decide_eq_true (of_eval_tt (eval_cmp hf hm hj) hg)
      obtain ⟨_, hnew, hrest⟩ := hup
      refine ⟨⟨⟨⟨hb0, (keep hrest).trans hl, (keep hrest).trans hnn, m', hnew,
        dm_swap hS hlo hlt hgt (congrArg (dataI _) h2a) (congrArg (dataI _) h2b)
          fun k ha hb => congrArg (dataI _) (hrest' k ha hb)⟩,
        frm_swap hs ⟨hlo, by omega⟩ ⟨by omega, by omega⟩⟩, (keep hrest).trans hi, h1, hin⟩,
        (keep hrest).trans hj, hlo, hlt⟩
    · rintro ρ H ⟨⟨⟨⟨⟨hb0, hl, hnn, m, hm, hS⟩, hs⟩, hi, h1, hin⟩, hj, hlo, hlt⟩, hg⟩
      have hf : ρ.factory.factory = dtFactory := hb0 ▸ hfz
      have hle := of_decide_eq_false (of_eval_ff (eval_cmp hf hm hj) hg)
      exact ⟨⟨⟨⟨hb0, hl, hnn, m, hm, dm_keep hS hle⟩, hs⟩, hi, h1, hin⟩, hj, hlo, hlt⟩
  · refine Triple.set π (by decide) (fun ρ H hf ⟨_, hj, _⟩ => ⟨_, eval_succ hf hj,
      Core.valueOfStoredTy_int hj _⟩) ?_
    rintro ρ H σ' w hf ⟨⟨hb, hi, h1, hin⟩, hj, hlo, hlt⟩ hev hup
    obtain rfl := Option.some.inj (hev.symm.trans (eval_succ hf hj))
    obtain ⟨_, hnew, hrest⟩ := hup
    have hl' := (keep hrest).trans hb.1.2.1
    have hi' := (keep hrest).trans hi
    refine ⟨⟨jv + 1, ⟨base_keep hrest hb, hi', h1, hin⟩, hnew, by omega, by omega⟩, ?_⟩
    show (intIn ρ.factory (σ' loId) + intIn ρ.factory (σ' iId) -
      intIn ρ.factory (σ' jId)).toNat < _
    rw [intIn_eq hl', intIn_eq hi', intIn_eq hnew]
    omega


/-- The inner loop's guard evaluates to whether `j + 1 < lo + i`. -/
private theorem eval_innerGuard {ρ : Env Core.Expression} (hF : ρ.factory.factory = dtFactory)
    {lo iv jv : Int} (hl : ρ.store loId = some (intOf ρ.factory lo))
    (hi : ρ.store iId = some (intOf ρ.factory iv)) (hj : ρ.store jId = some (intOf ρ.factory jv)) :
    Core.Expression.eval ρ.factory ρ.store innerGuard =
      some (Lambda.SemValue.ofBool ρ.factory.model.tcInterp (decide (jv + 1 < lo + iv))) :=
  Core.eval_intLt (hF ▸ dt_intLt) (eval_succ hF hj)
    (Core.eval_intAdd (hF ▸ dt_intAdd) (Core.eval_fvar_int _ hl) (Core.eval_fvar_int _ hi))

/-- The outer loop's guard evaluates to whether `i > 1`. -/
private theorem eval_outerGuard {ρ : Env Core.Expression} (hF : ρ.factory.factory = dtFactory)
    {iv : Int} (hi : ρ.store iId = some (intOf ρ.factory iv)) :
    Core.Expression.eval ρ.factory ρ.store outerGuard =
      some (Lambda.SemValue.ofBool ρ.factory.model.tcInterp (decide (iv > 1))) :=
  Core.eval_intGt (hF ▸ dt_intGt) (Core.eval_fvar_int _ hi) (Core.eval_intConst _ _ _)

/-- **The inner loop**, with `i` holding `iv`: it moves the largest data of the cells
    `lo, …, lo + iv - 1` to the last of them, `j` ending there. -/
private theorem inner_loop {lo n iv : Int} {fz : Core.Expression.Factory}
    {H₀ : Heap Int Lambda.SemValue} (hfz : fz.factory = dtFactory) :
    SeparationTotal.Triple π testParams (HeapAt κ hId) dtFactory (InvI lo n fz H₀ iv)
      [innerLoop]
      (fun ρ H => InvI lo n fz H₀ iv ρ H ∧ Core.Expression.eval ρ.factory ρ.store innerGuard =
        some (HasBool.ffVal ρ.factory)) := by
  refine SeparationTotal.Triple.while_rule π Mi
    (fun ρ H hf ⟨_, ⟨⟨⟨_, hl, _⟩, _⟩, hi, _⟩, hj, _⟩ =>
      Core.eval_tt_or_ff_of_ofBool (eval_innerGuard hf hl hi hj))
    (fun K => ?_) (by covered)
    (fun _ _ => Imperative.Logic.Hoare.postWF_of_definedVars_nil _ (by native_decide))
  refine SeparationTotal.Triple.consequence π
    (SeparationTotal.Triple.exists π (α := {x : ULift.{1} Int // (lo + iv - x.down).toNat = K})
      (P := fun x => FixJ lo n fz H₀ iv x.1.down)
      (Q := fun x ρ H => InvI lo n fz H₀ iv ρ H ∧ Mi ρ < (lo + iv - x.1.down).toNat)
      fun x => inner_body hfz) ?_ ?_
  · rintro ρ H ⟨⟨⟨jv, ⟨⟨⟨hb0, hl, hr0⟩, hs⟩, hi, h1, hin⟩, hj, hlo, _⟩, hg⟩, hK⟩
    have hf : ρ.factory.factory = dtFactory := hb0 ▸ hfz
    have hlt := of_decide_eq_true (of_eval_tt (eval_innerGuard hf hl hi hj) hg)
    have hK' : (lo + iv - jv).toNat = K := by
      rw [← hK]
      show _ = (intIn ρ.factory (ρ.store loId) + intIn ρ.factory (ρ.store iId) -
        intIn ρ.factory (ρ.store jId)).toNat
      rw [intIn_eq hl, intIn_eq hi, intIn_eq hj]
    exact ⟨⟨⟨jv⟩, hK'⟩, ⟨⟨⟨hb0, hl, hr0⟩, hs⟩, hi, h1, hin⟩, hj, hlo, hlt⟩
  · rintro ρ H ⟨⟨x, hx⟩, hinv, hlt⟩
    exact ⟨hinv, hx ▸ hlt⟩


/-- **The outer loop's body**, with `i` holding `iv`: one pass of the inner loop, which puts
    the cell at `lo + iv - 1` in place, then `i := i - 1`. -/
private theorem outer_body {lo n iv : Int} {fz : Core.Expression.Factory}
    {H₀ : Heap Int Lambda.SemValue} (hfz : fz.factory = dtFactory) :
    SeparationTotal.Triple π testParams (HeapAt κ hId) dtFactory (Fix lo n fz H₀ iv) outerBody
      (fun ρ H => InvO lo n fz H₀ ρ H ∧ Mo ρ < iv.toNat) := by
  refine SeparationTotal.Triple.seq π
    (Q := fun ρ H => Fix lo n fz H₀ iv ρ H ∧ Typed jId ρ) ?_
    (SeparationTotal.Triple.seq π (Q := InvI lo n fz H₀ iv) ?_
      (SeparationTotal.Triple.seq π (inner_loop hfz) ?_ (by covered)) (by covered)) (by covered)
  · -- `var j : int`.
    refine Triple.init_nondet π (by decide)
      (fun ρ _ _ => Core.exists_valueOfTy_of_ground ρ.factory rfl) ?_
    rintro ρ H σ' u ⟨hb, hi, h1, hin⟩ ⟨_, hnew, hrest⟩ hty
    exact ⟨⟨base_keep hrest hb, (keep hrest).trans hi, h1, hin⟩, u, hnew, hty⟩
  · -- `j := lo`.
    refine Triple.set π (by decide) (fun ρ H hf ⟨⟨⟨⟨_, hl, _⟩, _⟩, _⟩, u, hu, hty⟩ =>
      ⟨_, Core.eval_fvar_int _ hl, ⟨u, intLTy, hu, hty, ⟨rfl, rfl⟩⟩⟩) ?_
    rintro ρ H σ' w hf ⟨⟨hb, hi, h1, hin⟩, _⟩ hev hup
    obtain rfl := Option.some.inj (hev.symm.trans (Core.eval_fvar_int _ hb.1.2.1))
    obtain ⟨_, hnew, hrest⟩ := hup
    obtain ⟨⟨hb0, hl, hnn, m, hm, hS⟩, hs⟩ := base_keep hrest hb
    exact ⟨lo, ⟨⟨⟨hb0, hl, hnn, m, hm, hS, fun _ hp hpj => absurd hpj (by omega)⟩, hs⟩,
      (keep hrest).trans hi, h1, hin⟩, hnew, Int.le_refl _, by omega⟩
  · -- `i := i - 1`.
    refine Triple.set π (by decide) (fun ρ H hf ⟨⟨_, ⟨_, hi, _⟩, _⟩, _⟩ =>
      ⟨_, Core.eval_intSub (hf ▸ dt_intSub) (Core.eval_fvar_int _ hi) (Core.eval_intConst _ _ _),
        Core.valueOfStoredTy_int hi _⟩) ?_
    rintro ρ H σ' w hf
      ⟨⟨jv, ⟨⟨⟨hb0, hl, hnn, m, hm, hS⟩, hs⟩, hi, h1, hin⟩, hj, hlo, hle⟩, hg⟩ hev hup
    obtain rfl := Option.some.inj (hev.symm.trans
      (Core.eval_intSub (hf ▸ dt_intSub) (Core.eval_fvar_int _ hi) (Core.eval_intConst _ _ _)))
    have hge := of_decide_eq_false (of_eval_ff (eval_innerGuard hf hl hi hj) hg)
    obtain ⟨_, hnew, hrest⟩ := hup
    refine ⟨⟨iv - 1, ⟨⟨hb0, (keep hrest).trans hl, (keep hrest).trans hnn, m,
      (keep hrest).trans hm, done_step hS (by omega)⟩, hs⟩, hnew, by omega⟩, ?_⟩
    show (intIn ρ.factory (σ' iId)).toNat < _
    rw [intIn_eq hnew]
    omega

/-- **The outer loop**: it puts the cells in place from the last one down. -/
private theorem outer_loop {lo n : Int} {fz : Core.Expression.Factory}
    {H₀ : Heap Int Lambda.SemValue} (hfz : fz.factory = dtFactory) :
    SeparationTotal.Triple π testParams (HeapAt κ hId) dtFactory (InvO lo n fz H₀)
      [outerLoop]
      (fun ρ H => InvO lo n fz H₀ ρ H ∧ Core.Expression.eval ρ.factory ρ.store outerGuard =
        some (HasBool.ffVal ρ.factory)) := by
  have hdef : Block.definedVars (P := Core.Expression) (C := Core.Command) outerBody true =
      [jId] := by native_decide
  refine SeparationTotal.Triple.while_rule π Mo
    (fun ρ H hf ⟨_, _, hi, _⟩ => Core.eval_tt_or_ff_of_ofBool (eval_outerGuard hf hi))
    (fun N => ?_) (by covered) ?_
  · refine SeparationTotal.Triple.consequence π
      (SeparationTotal.Triple.exists π (α := {x : ULift.{1} Int // x.down.toNat = N})
        (P := fun x => Fix lo n fz H₀ x.1.down)
        (Q := fun x ρ H => InvO lo n fz H₀ ρ H ∧ Mo ρ < x.1.down.toNat)
        fun x => outer_body hfz) ?_ ?_
    · rintro ρ H ⟨⟨⟨iv, ⟨⟨hb0, hr0⟩, hs⟩, hi, hin⟩, hg⟩, hN⟩
      have hf : ρ.factory.factory = dtFactory := hb0 ▸ hfz
      have h1 := of_decide_eq_true (of_eval_tt (eval_outerGuard hf hi) hg)
      have hN' : iv.toNat = N := by
        rw [← hN]
        show _ = (intIn ρ.factory (ρ.store iId)).toNat
        rw [intIn_eq hi]
      exact ⟨⟨⟨iv⟩, hN'⟩, ⟨⟨hb0, hr0⟩, hs⟩, hi, h1, hin⟩
    · rintro ρ H ⟨⟨x, hx⟩, hinv, hlt⟩
      exact ⟨hinv, hx ▸ hlt⟩
  · -- Leaving the body drops `j`, which neither the invariant nor the measure reads.
    rintro R N ρ ⟨⟨hf, H, ⟨mv, hh, hsel⟩, H₁, H₂, hd, hj, ⟨iv, ⟨⟨hfac, hl, hnn, m, hm, hS⟩, hs⟩,
      hi, hin⟩, hr⟩, hlt⟩
    have hkeep : ∀ z, z ≠ jId → dropVars (Block.definedVars (P := Core.Expression)
        (C := Core.Command) outerBody true) ρ.store z = ρ.store z := fun z hz => by
      rw [hdef]; simp [dropVars, hz]
    refine ⟨⟨hf, H, ⟨mv, (hkeep _ (by decide)).trans hh, hsel⟩, H₁, H₂, hd, hj,
      ⟨iv, ⟨⟨hfac, (hkeep _ (by decide)).trans hl, (hkeep _ (by decide)).trans hnn, m,
        (hkeep _ (by decide)).trans hm, hS⟩, hs⟩, (hkeep _ (by decide)).trans hi, hin⟩, hr⟩, ?_⟩
    show (intIn ρ.factory (dropVars (Block.definedVars (P := Core.Expression)
      (C := Core.Command) outerBody true) ρ.store iId)).toNat < N
    rw [hkeep _ (by decide)]
    exact hlt

/-- **`Sort` in separation logic**: from a fragment `H₀` allocating the cells
    `lo, …, lo + n - 1`, with `lo` and `n` holding these integers, the body of `Sort`
    terminates with valid assertions, every call's precondition included, ending with a
    fragment that still allocates these cells, agrees with `H₀` elsewhere, and whose data at
    these cells, read off the map `h` holds, is sorted. -/
theorem sort_sep {lo n : Int} {fz : Core.Expression.Factory} {H₀ : Heap Int Lambda.SemValue}
    (hfz : fz.factory = dtFactory) :
    SeparationTotal.Triple π testParams (HeapAt κ hId) dtFactory (Base lo n fz H₀ fun _ => True)
      (bodyOf sortAST "Sort") (Base lo n fz H₀ (Sorted lo n)) := by
  rw [sort_body_eq]
  refine SeparationTotal.Triple.seq π
    (Q := fun ρ H => Base lo n fz H₀ (fun _ => True) ρ H ∧ Typed iId ρ) ?_
    (SeparationTotal.Triple.seq π (Q := InvO lo n fz H₀) ?_
      (SeparationTotal.Triple.consequence π (outer_loop hfz) (fun _ _ h => h) ?_)
      (by covered)) (by covered)
  · -- `var i : int`.
    refine Triple.init_nondet π (by decide)
      (fun ρ _ _ => Core.exists_valueOfTy_of_ground ρ.factory rfl) ?_
    rintro ρ H σ' u hb ⟨_, hnew, hrest⟩ hty
    exact ⟨base_keep hrest hb, u, hnew, hty⟩
  · -- `i := n`.
    refine Triple.set π (by decide) (fun ρ H hf ⟨⟨⟨_, _, hnn, _⟩, _⟩, u, hu, hty⟩ =>
      ⟨_, Core.eval_fvar_int _ hnn, ⟨u, intLTy, hu, hty, ⟨rfl, rfl⟩⟩⟩) ?_
    rintro ρ H σ' w hf ⟨⟨⟨hb0, hl, hnn, m, hm, -⟩, hs⟩, _⟩ hev hup
    obtain rfl := Option.some.inj (hev.symm.trans (Core.eval_fvar_int _ hnn))
    obtain ⟨_, hnew, hrest⟩ := hup
    exact ⟨n, ⟨⟨hb0, (keep hrest).trans hl, (keep hrest).trans hnn, m, (keep hrest).trans hm,
      fun _ _ _ _ hq hnq => absurd hq (by omega)⟩, hs⟩, hnew, Int.le_refl _⟩
  · -- When the outer loop ends, `i` is at most `1`: every cell is in place.
    rintro ρ H ⟨⟨iv, ⟨⟨hb0, hl, hnn, m, hm, hS⟩, hs⟩, hi, _⟩, hg⟩
    have hf : ρ.factory.factory = dtFactory := hb0 ▸ hfz
    have h1 := of_decide_eq_false (of_eval_ff (eval_outerGuard hf hi) hg)
    exact ⟨⟨hb0, hl, hnn, m, hm, fun k hk hk1 => hS k (k + 1) hk (by omega) hk1 (by omega)⟩, hs⟩



/-! ## `Sort` under partial correctness, with the partial rules -/

/-- **The inner loop's body**, under partial correctness, from `j` holding `jv`: the comparison,
    a swap of the cells at `jv` and `jv + 1` when they are out of order, and `j := j + 1`. -/
private theorem inner_body_partial {lo n iv jv : Int} {fz : Core.Expression.Factory}
    {H₀ : Heap Int Lambda.SemValue} (hfz : fz.factory = dtFactory) :
    Separation.Triple π testParams (HeapAt κ hId) dtFactory (FixJ lo n fz H₀ iv jv)
      innerBody (fun ρ H => InvI lo n fz H₀ iv ρ H ∧ Mi ρ < (lo + iv - jv).toNat) := by
  refine Separation.Triple.seq π (Q := Mid lo n fz H₀ iv jv) ?_ ?_ (by covered)
  · refine Separation.Triple.ite π
      (Separation.Triple.of_local π (swap_call_local_partial ?_ ?_))
      (Separation.Triple.consequence π (Separation.Triple.nil π _)
        ?_ (fun _ _ h => h)) (by native_decide) (by native_decide)
    · rintro ρ H ⟨⟨⟨⟨_, hs⟩, _, _, hin⟩, hj, hlo, hlt⟩, _⟩
      exact ⟨jv, hj, hs.2 jv ⟨hlo, by omega⟩, hs.2 (jv + 1) ⟨by omega, by omega⟩⟩
    · rintro ρ H jv' σ' m₀ m' ⟨⟨⟨⟨⟨hb0, hl, hnn, m, hm, hS⟩, hs⟩, hi, h1, hin⟩, hj, hlo, hlt⟩, hg⟩
        hj' hh0 h2a h2b hrest' hup
      obtain rfl := Lambda.SemValue.ofInt_injective (Option.some.inj (hj.symm.trans hj'))
      obtain rfl := heapVal_inj (Option.some.inj (hm.symm.trans hh0))
      have hf : ρ.factory.factory = dtFactory := hb0 ▸ hfz
      have hgt := of_decide_eq_true (of_eval_tt (eval_cmp hf hm hj) hg)
      obtain ⟨_, hnew, hrest⟩ := hup
      refine ⟨⟨⟨⟨hb0, (keep hrest).trans hl, (keep hrest).trans hnn, m', hnew,
        dm_swap hS hlo hlt hgt (congrArg (dataI _) h2a) (congrArg (dataI _) h2b)
          fun k ha hb => congrArg (dataI _) (hrest' k ha hb)⟩,
        frm_swap hs ⟨hlo, by omega⟩ ⟨by omega, by omega⟩⟩, (keep hrest).trans hi, h1, hin⟩,
        (keep hrest).trans hj, hlo, hlt⟩
    · rintro ρ H ⟨⟨⟨⟨⟨hb0, hl, hnn, m, hm, hS⟩, hs⟩, hi, h1, hin⟩, hj, hlo, hlt⟩, hg⟩
      have hf : ρ.factory.factory = dtFactory := hb0 ▸ hfz
      have hle := of_decide_eq_false (of_eval_ff (eval_cmp hf hm hj) hg)
      exact ⟨⟨⟨⟨hb0, hl, hnn, m, hm, dm_keep hS hle⟩, hs⟩, hi, h1, hin⟩, hj, hlo, hlt⟩
  · refine Separation.Triple.set π (by decide) ?_
    rintro ρ H σ' w hf ⟨⟨hb, hi, h1, hin⟩, hj, hlo, hlt⟩ hev hup
    obtain rfl := Option.some.inj (hev.symm.trans (eval_succ hf hj))
    obtain ⟨_, hnew, hrest⟩ := hup
    have hl' := (keep hrest).trans hb.1.2.1
    have hi' := (keep hrest).trans hi
    refine ⟨⟨jv + 1, ⟨base_keep hrest hb, hi', h1, hin⟩, hnew, by omega, by omega⟩, ?_⟩
    show (intIn ρ.factory (σ' loId) + intIn ρ.factory (σ' iId) -
      intIn ρ.factory (σ' jId)).toNat < _
    rw [intIn_eq hl', intIn_eq hi', intIn_eq hnew]
    omega

/-- **The inner loop**, under partial correctness, with `i` holding `iv`: when it finishes, it
    has moved the largest data of the cells `lo, …, lo + iv - 1` to the last of them. -/
private theorem inner_loop_partial {lo n iv : Int} {fz : Core.Expression.Factory}
    {H₀ : Heap Int Lambda.SemValue} (hfz : fz.factory = dtFactory) :
    Separation.Triple π testParams (HeapAt κ hId) dtFactory (InvI lo n fz H₀ iv)
      [innerLoop]
      (fun ρ H => InvI lo n fz H₀ iv ρ H ∧ Core.Expression.eval ρ.factory ρ.store innerGuard =
        some (HasBool.ffVal ρ.factory)) := by
  refine Separation.Triple.while_rule π ?_ (by covered)
    (fun _ => Imperative.Logic.Hoare.postWF_of_definedVars_nil _ (by native_decide))
  refine Separation.Triple.consequence π
    (Separation.Triple.exists π (α := ULift.{1} Int)
      (P := fun x => FixJ lo n fz H₀ iv x.down)
      (Q := fun x ρ H => InvI lo n fz H₀ iv ρ H ∧ Mi ρ < (lo + iv - x.down).toNat)
      fun _ => inner_body_partial hfz) ?_ ?_
  · rintro ρ H ⟨⟨jv, ⟨⟨⟨hb0, hl, hr0⟩, hs⟩, hi, h1, hin⟩, hj, hlo, _⟩, hg⟩
    have hf : ρ.factory.factory = dtFactory := hb0 ▸ hfz
    have hlt := of_decide_eq_true (of_eval_tt (eval_innerGuard hf hl hi hj) hg)
    exact ⟨⟨jv⟩, ⟨⟨⟨hb0, hl, hr0⟩, hs⟩, hi, h1, hin⟩, hj, hlo, hlt⟩
  · rintro ρ H ⟨_, hinv, _⟩
    exact hinv

/-- **The outer loop's body**, under partial correctness, with `i` holding `iv`: one pass of the
    inner loop, which puts the cell at `lo + iv - 1` in place, then `i := i - 1`. -/
private theorem outer_body_partial {lo n iv : Int} {fz : Core.Expression.Factory}
    {H₀ : Heap Int Lambda.SemValue} (hfz : fz.factory = dtFactory) :
    Separation.Triple π testParams (HeapAt κ hId) dtFactory (Fix lo n fz H₀ iv) outerBody
      (fun ρ H => InvO lo n fz H₀ ρ H ∧ Mo ρ < iv.toNat) := by
  refine Separation.Triple.seq π
    (Q := fun ρ H => Fix lo n fz H₀ iv ρ H ∧ Typed jId ρ) ?_
    (Separation.Triple.seq π (Q := InvI lo n fz H₀ iv) ?_
      (Separation.Triple.seq π (inner_loop_partial hfz) ?_ (by covered)) (by covered)) (by covered)
  · -- `var j : int`.
    refine Separation.Triple.init_nondet π (by decide) ?_
    rintro ρ H σ' u ⟨hb, hi, h1, hin⟩ ⟨_, hnew, hrest⟩ hty
    exact ⟨⟨base_keep hrest hb, (keep hrest).trans hi, h1, hin⟩, u, hnew, hty⟩
  · -- `j := lo`.
    refine Separation.Triple.set π (by decide) ?_
    rintro ρ H σ' w hf ⟨⟨hb, hi, h1, hin⟩, _⟩ hev hup
    obtain rfl := Option.some.inj (hev.symm.trans (Core.eval_fvar_int _ hb.1.2.1))
    obtain ⟨_, hnew, hrest⟩ := hup
    obtain ⟨⟨hb0, hl, hnn, m, hm, hS⟩, hs⟩ := base_keep hrest hb
    exact ⟨lo, ⟨⟨⟨hb0, hl, hnn, m, hm, hS, fun _ hp hpj => absurd hpj (by omega)⟩, hs⟩,
      (keep hrest).trans hi, h1, hin⟩, hnew, Int.le_refl _, by omega⟩
  · -- `i := i - 1`.
    refine Separation.Triple.set π (by decide) ?_
    rintro ρ H σ' w hf
      ⟨⟨jv, ⟨⟨⟨hb0, hl, hnn, m, hm, hS⟩, hs⟩, hi, h1, hin⟩, hj, hlo, hle⟩, hg⟩ hev hup
    obtain rfl := Option.some.inj (hev.symm.trans
      (Core.eval_intSub (hf ▸ dt_intSub) (Core.eval_fvar_int _ hi) (Core.eval_intConst _ _ _)))
    have hge := of_decide_eq_false (of_eval_ff (eval_innerGuard hf hl hi hj) hg)
    obtain ⟨_, hnew, hrest⟩ := hup
    refine ⟨⟨iv - 1, ⟨⟨hb0, (keep hrest).trans hl, (keep hrest).trans hnn, m,
      (keep hrest).trans hm, done_step hS (by omega)⟩, hs⟩, hnew, by omega⟩, ?_⟩
    show (intIn ρ.factory (σ' iId)).toNat < _
    rw [intIn_eq hnew]
    omega

/-- **The outer loop**, under partial correctness: when it finishes, it has put the cells in
    place from the last one down. -/
private theorem outer_loop_partial {lo n : Int} {fz : Core.Expression.Factory}
    {H₀ : Heap Int Lambda.SemValue} (hfz : fz.factory = dtFactory) :
    Separation.Triple π testParams (HeapAt κ hId) dtFactory (InvO lo n fz H₀)
      [outerLoop]
      (fun ρ H => InvO lo n fz H₀ ρ H ∧ Core.Expression.eval ρ.factory ρ.store outerGuard =
        some (HasBool.ffVal ρ.factory)) := by
  have hdef : Block.definedVars (P := Core.Expression) (C := Core.Command) outerBody true =
      [jId] := by native_decide
  refine Separation.Triple.while_rule π ?_ (by covered) ?_
  · refine Separation.Triple.consequence π
      (Separation.Triple.exists π (α := ULift.{1} Int)
        (P := fun x => Fix lo n fz H₀ x.down)
        (Q := fun x ρ H => InvO lo n fz H₀ ρ H ∧ Mo ρ < x.down.toNat)
        fun _ => outer_body_partial hfz) ?_ ?_
    · rintro ρ H ⟨⟨iv, ⟨⟨hb0, hr0⟩, hs⟩, hi, hin⟩, hg⟩
      have hf : ρ.factory.factory = dtFactory := hb0 ▸ hfz
      have h1 := of_decide_eq_true (of_eval_tt (eval_outerGuard hf hi) hg)
      exact ⟨⟨iv⟩, ⟨⟨hb0, hr0⟩, hs⟩, hi, h1, hin⟩
    · rintro ρ H ⟨_, hinv, _⟩
      exact hinv
  · -- Leaving the body drops `j`, which the invariant does not read.
    rintro R ρ ⟨hf, H, ⟨mv, hh, hsel⟩, H₁, H₂, hd, hj, ⟨iv, ⟨⟨hfac, hl, hnn, m, hm, hS⟩, hs⟩,
      hi, hin⟩, hr⟩
    have hkeep : ∀ z, z ≠ jId → dropVars (Block.definedVars (P := Core.Expression)
        (C := Core.Command) outerBody true) ρ.store z = ρ.store z := fun z hz => by
      rw [hdef]; simp [dropVars, hz]
    exact ⟨hf, H, ⟨mv, (hkeep _ (by decide)).trans hh, hsel⟩, H₁, H₂, hd, hj,
      ⟨iv, ⟨⟨hfac, (hkeep _ (by decide)).trans hl, (hkeep _ (by decide)).trans hnn, m,
        (hkeep _ (by decide)).trans hm, hS⟩, hs⟩, (hkeep _ (by decide)).trans hi, hin⟩, hr⟩

/-- **`Sort` in separation logic, under partial correctness**, proved with the partial rules
    (`Separation.Triple`), not from `sort_sep`: from a fragment `H₀` allocating the cells
    `lo, …, lo + n - 1`, with `lo` and `n` holding these integers, every run of the body of `Sort`
    has valid assertions, every call's precondition included, ending with a
    fragment that still allocates these cells, agrees with `H₀` elsewhere, and whose data at
    these cells, read off the map `h` holds, is sorted. -/
theorem sort_sep_partial {lo n : Int} {fz : Core.Expression.Factory} {H₀ : Heap Int Lambda.SemValue}
    (hfz : fz.factory = dtFactory) :
    Separation.Triple π testParams (HeapAt κ hId) dtFactory (Base lo n fz H₀ fun _ => True)
      (bodyOf sortAST "Sort") (Base lo n fz H₀ (Sorted lo n)) := by
  rw [sort_body_eq]
  refine Separation.Triple.seq π
    (Q := fun ρ H => Base lo n fz H₀ (fun _ => True) ρ H ∧ Typed iId ρ) ?_
    (Separation.Triple.seq π (Q := InvO lo n fz H₀) ?_
      (Separation.Triple.consequence π (outer_loop_partial hfz) (fun _ _ h => h) ?_)
      (by covered)) (by covered)
  · -- `var i : int`.
    refine Separation.Triple.init_nondet π (by decide) ?_
    rintro ρ H σ' u hb ⟨_, hnew, hrest⟩ hty
    exact ⟨base_keep hrest hb, u, hnew, hty⟩
  · -- `i := n`.
    refine Separation.Triple.set π (by decide) ?_
    rintro ρ H σ' w hf ⟨⟨⟨hb0, hl, hnn, m, hm, -⟩, hs⟩, _⟩ hev hup
    obtain rfl := Option.some.inj (hev.symm.trans (Core.eval_fvar_int _ hnn))
    obtain ⟨_, hnew, hrest⟩ := hup
    exact ⟨n, ⟨⟨hb0, (keep hrest).trans hl, (keep hrest).trans hnn, m, (keep hrest).trans hm,
      fun _ _ _ _ hq hnq => absurd hq (by omega)⟩, hs⟩, hnew, Int.le_refl _⟩
  · -- When the outer loop ends, `i` is at most `1`: every cell is in place.
    rintro ρ H ⟨⟨iv, ⟨⟨hb0, hl, hnn, m, hm, hS⟩, hs⟩, hi, _⟩, hg⟩
    have hf : ρ.factory.factory = dtFactory := hb0 ▸ hfz
    have h1 := of_decide_eq_false (of_eval_ff (eval_outerGuard hf hi) hg)
    exact ⟨⟨hb0, hl, hnn, m, hm, fun k hk hk1 => hS k (k + 1) hk (by omega) hk1 (by omega)⟩, hs⟩

/-! ## The frame -/

/-- **`Sort` leaves the cells outside the segment alone**, as a Core total-correctness triple
    over the whole heap: from a heap allocating the cells `lo, …, lo + n - 1`, every run of the
    body terminates with valid assertions and ends with a heap allocating the same cells and
    agreeing with the entry heap at every other address. The frame rule
    (`SeparationTotal.Triple.frame`) keeps the rest of the heap: no loop invariant of `sort_sep`
    mentions it. -/
theorem sort_keeps_other_cells {lo n : Int} {fz : Core.Expression.Factory}
    (hfz : fz.factory = dtFactory) {Hf : Heap Int Lambda.SemValue} :
    Core.Logic.HoareTotal.Triple π testParams
      (fun ρ => (ρ.factory = fz ∧ ρ.store loId = some (intOf ρ.factory lo) ∧
        ρ.store nId = some (intOf ρ.factory n)) ∧ HeapAt κ hId ρ Hf ∧
        ∀ k, lo ≤ k ∧ k < lo + n → Hf k ≠ none)
      (bodyOf sortAST "Sort")
      (fun ρ => ∃ Hf', HeapAt κ hId ρ Hf' ∧ (∀ k, ¬(lo ≤ k ∧ k < lo + n) → Hf' k = Hf k) ∧
        ∀ k, lo ≤ k ∧ k < lo + n → Hf' k ≠ none)
      (factory := dtFactory) := by
  -- The heap splits into the segment and the rest.
  let seg : Heap Int Lambda.SemValue := fun k => if lo ≤ k ∧ k < lo + n then Hf k else none
  let rest : Heap Int Lambda.SemValue := fun k => if lo ≤ k ∧ k < lo + n then none else Hf k
  refine Core.Logic.HoareTotal.consequence π testParams
    (SeparationTotal.Triple.to_hoareTotal π
      (SeparationTotal.Triple.frame π (· = rest)
        (sort_sep (lo := lo) (n := n) (H₀ := seg) hfz))) ?_ ?_
  · rintro ρ ⟨⟨hb0, hl, hnn⟩, hH, hseg⟩
    obtain ⟨m, hm, hsel⟩ := id hH
    refine ⟨show ρ.factory.factory = dtFactory from hb0 ▸ hfz, Hf, hH, seg, rest, fun k => ?_,
      funext fun k => ?_,
      ⟨⟨hb0, hl, hnn, m, hm, trivial⟩, fun _ _ => rfl, fun k hk => ?_⟩, rfl⟩
    · by_cases hk : lo ≤ k ∧ k < lo + n
      · exact .inr (by simp [rest, hk])
      · exact .inl (by simp [seg, hk])
    · show (seg k).or (rest k) = Hf k
      by_cases hk : lo ≤ k ∧ k < lo + n
      · have h1 : seg k = Hf k := by simp [seg, hk]
        have h2 : rest k = none := by simp [rest, hk]
        rw [h1, h2, Option.or_none]
      · simp only [seg, rest, hk, ↓reduceIte, Option.none_or]
    · have h1 : seg k = Hf k := by simp [seg, hk]
      rw [h1]; exact hseg k hk
  · rintro ρ ⟨_, Hf', hH', H₁, H₂, _, hj, ⟨_, hs⟩, rfl⟩
    subst hj
    refine ⟨_, hH', fun k hk => ?_, fun k hk => ?_⟩
    · have h1 : H₁ k = none := by rw [hs.1 k hk]; simp [seg, hk]
      show (H₁ k).or (rest k) = Hf k
      simp [h1, rest, hk]
    · obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp (hs.2 k hk)
      show (H₁ k).or (rest k) ≠ none
      simp [hx]


/-! ## `Sort` meets its contract on the fragment it owns

`Sort`'s fragment contract: `cells` says that the fragment allocates the `n` cells from `lo`,
before and after, and `sorted` that their data are sorted at the end.
`sort_meets_sep_contract_total` proves it read on that fragment
(`Separation.Procedure.contractSepTripleTotal`), from `sort_sep`: the entry fragment gives `lo`,
`n` and the allocated cells (`cells_iff_eval`), and the final fragment is held by the map that
copies the final heap's cells of the segment over the entry fragment's map (`copyCells`), whose
data are sorted (`eval_sorted`). -/

/-- `Sort`'s procedure. -/
private abbrev sortProc : Core.Procedure := procOf sortAST "Sort"

/-- `Sort` is found by name. -/
private theorem sort_find : π "Sort" = some sortProc := by native_decide
/-- The translated body of `Sort`, as a procedure body. -/
private theorem sort_proc_body : sortProc.body = .structured sortBody false := by native_decide
/-- `Sort` has no type parameters. -/
private theorem sort_mono : sortProc.header.typeArgs = [] := by native_decide
/-- `Sort`'s body declares `i`. -/
private theorem sort_defined :
    Block.definedVars (P := Core.Expression) (C := Core.Command) sortBody true = [iId] := by
  native_decide
/-- The requires clauses of `Sort`'s `spec separation(h)`: `cells`. -/
private abbrev sortReqs : ListMap Core.CoreLabel Core.Procedure.Check :=
  sortProc.spec.preconditions.map fun lc => (lc.1, { expr := cellsE, md := lc.2.md })
/-- The ensures clauses of `Sort`'s `spec separation(h)`: `cells` and `sorted`. -/
private abbrev sortEns : ListMap Core.CoreLabel Core.Procedure.Check :=
  match sortProc.spec.postconditions with
  | [(l, c)] => [(l, { expr := cellsE, md := c.md }), ("sorted", { expr := sortedE })]
  | _ => []
/-- `Sort`'s contract about the fragment of the heap it owns. -/
private abbrev sortFrag : Core.Procedure.Spec :=
  Core.SeparationSpec.fragmentSpec Core.valueLoc "Sort" sortReqs sortEns
/-- `Sort`'s contract is the whole-heap contract of its `spec separation(h)`. -/
private theorem sort_spec : sortProc.spec =
    Core.SeparationSpec.separationSpec Core.valueLoc "Sort" hId .int cellTy noneE sortReqs
      sortEns := by
  native_decide
/-- The fragment contract of `Sort` requires `cellsE`. -/
private theorem sort_has_pre :
    ∃ lc ∈ sortFrag.preconditions.toList, lc.2.expr = cellsE := by native_decide
/-- The fragment contract of `Sort` ensures `cellsE` and `sortedE`. -/
private theorem sort_post_expr :
    ∀ lc ∈ sortFrag.postconditions.toList, lc.2.expr = andE cellsE sortedE := by
  native_decide
/-- `Sort`'s inputs are `lo`, `n` and `h`. -/
private theorem sort_inputs :
    sortProc.header.inputs.toList = [(loId, .int), (nId, .int), (hId, heapTy)] := by
  native_decide

/-- `Sort` sees `dtFactory`: the declarations before it are `Swap`'s and `Swap`. -/
private theorem factory_sort : sortAST.factoryBeforeProcedure "Sort" = dtFactory := by
  have h : sortAST.declsBeforeProcedure "Sort" = sortAST.declsBeforeProcedure "Swap" ++
      (sortAST.declsBeforeProcedure "Sort").drop
        (sortAST.declsBeforeProcedure "Swap").length := by native_decide
  have hprocs : ((sortAST.declsBeforeProcedure "Sort").drop
      (sortAST.declsBeforeProcedure "Swap").length).all (·.kind == .proc) := by native_decide
  unfold Core.Program.factoryBeforeProcedure
  rw [h, List.foldl_append, foldl_addToRuntimeFactory_procs _ _ hprocs]
  rfl

/-- `dtFactory` resolves `Int.Le` to Core's order. -/
private theorem dt_intLe :
    dtFactory["Int.Le"]? = some (Lambda.intLeFunc (T := Core.CoreLParams)).func :=
  Core.Program.factoryBeforeProcedure_getElem?_of_core _ _ Core.coreFactory_intLe

/-- A cell of the heap of a map is allocated exactly when the map does not hold `None()`
    there. -/
private theorem heapOf_ne_none_iff {f : Core.Expression.Factory}
    {m : Lambda.SortDenote f.model.tcInterp (κ.keySort f) →
      Lambda.SortDenote f.model.tcInterp (κ.sort f)} {k : Int} :
    heapOf f.model (κ.keySort f) (κ.sort f) (κ.key f) (κ.unalloc f) m k ≠ none
      ↔ selI f m k ≠ noneI f := by
  unfold heapOf cellOf
  constructor
  · intro hne heq
    have heq' : Core.selectInterp f.model (intS f) (κ.sort f) m k = κ.unalloc f := heq
    exact hne (by simp [heq'])
  · intro hne
    have hne' : ¬Core.selectInterp f.model (intS f) (κ.sort f) m k = κ.unalloc f := hne
    simp [hne']

/-- The map holding `src`'s cells at `lo, …, lo + len - 1` and `base`'s elsewhere, written over
    `base` one cell at a time. -/
private noncomputable def copyCells (f : Core.Expression.Factory)
    (base src : Int → Lambda.SortDenote f.model.tcInterp (κ.sort f)) (lo : Int) :
    Nat → (Int → Lambda.SortDenote f.model.tcInterp (κ.sort f))
  | 0 => base
  | len + 1 => Core.updateInterp f.model (intS f) (κ.sort f) (copyCells f base src lo len)
      (lo + len : Int) (Core.selectInterp f.model (intS f) (κ.sort f) src (lo + len : Int))

/-- `copyCells` holds `src`'s cells in the range and `base`'s outside it. -/
private theorem sel_copyCells {f : Core.Expression.Factory}
    (hupd : f.factory["update"]? = some Core.mapUpdateFunc.func)
    (base src : Int → Lambda.SortDenote f.model.tcInterp (κ.sort f)) (lo : Int) :
    ∀ (len : Nat) (k : Int), Core.selectInterp f.model (intS f) (κ.sort f)
      (copyCells f base src lo len) k =
      if lo ≤ k ∧ k < lo + len then Core.selectInterp f.model (intS f) (κ.sort f) src k
      else Core.selectInterp f.model (intS f) (κ.sort f) base k
  | 0, k => by
    have : ¬(lo ≤ k ∧ k < lo + ((0 : Nat) : Int)) := by omega
    simp only [copyCells, this, ↓reduceIte]
  | len + 1, k => by
    simp only [copyCells]
    erw [sel_update_int hupd,
      sel_copyCells hupd base src lo len k]
    by_cases h1 : k = lo + len
    · subst h1
      rw [ite_eq_left rfl, ite_eq_left (by omega)]
    · rw [ite_eq_right h1]
      by_cases h2 : lo ≤ k ∧ k < lo + len
      · rw [ite_eq_left h2, ite_eq_left (by omega)]
      · rw [ite_eq_right h2, ite_eq_right (by omega)]

/-- The ghost values of `Sort`'s contract proof: `lo`, `n`, the runtime factory, and the map
    holding exactly the entry fragment. -/
private structure SortGhost : Type 1 where
  /-- `lo`'s value. -/
  lo : Int
  /-- `n`'s value. -/
  n : Int
  /-- The runtime factory. -/
  fz : Core.Expression.Factory
  /-- A map holding exactly the entry fragment. -/
  mI : Int → Lambda.SortDenote fz.model.tcInterp (κ.sort fz)

/-- What the ghost values say of the entry fragment `H₀`: the runtime factory is over
    `dtFactory`, `mI` holds exactly `H₀`, and `H₀` allocates the segment. -/
private def SortGhost.OK (H₀ : Heap Int Lambda.SemValue) (g : SortGhost) : Prop :=
  g.fz.factory = dtFactory ∧ heapOf g.fz.model (κ.keySort g.fz) (κ.sort g.fz) (κ.key g.fz)
    (κ.unalloc g.fz) g.mI = H₀ ∧
    ∀ k, g.lo ≤ k ∧ k < g.lo + g.n → H₀ k ≠ none

/-- **`Sort` meets its contract on the fragment it owns**, under total correctness: from a
    fragment allocating the `n` cells from `lo`, every run of the body terminates with valid
    assertions, every call's precondition included, and ends with a fragment allocating the
    same cells, their data sorted, whatever disjoint rest of the heap a frame describes
    (`Separation.Procedure.contractSepTripleTotal`). -/
theorem sort_meets_sep_contract_total :
    Separation.Procedure.contractSepTripleTotal sortAST testParams κ hId "Sort"
      (fun _ => sortFrag) := by
  refine ⟨sortProc, sort_find,
    Core.Procedure.forall_instance_of_typeArgs_nil sort_mono ⟨by native_decide, ?_⟩⟩
  rw [sort_proc_body]
  intro H₀
  rw [factory_sort]
  intro R
  have hna : loId ≠ hId := by decide
  have hoa : loId ≠ hOldId := by simp [loId, hOldId, Core.CoreIdent.mkOld, Core.CoreIdent.oldStr]
  have hnb : nId ≠ hId := by decide
  have hob : nId ≠ hOldId := by simp [nId, hOldId, Core.CoreIdent.mkOld, Core.CoreIdent.oldStr]
  refine Core.Logic.HoareTotal.ghost π testParams (C := SortGhost.OK H₀)
    (P := fun g => Holds (HeapAt κ hId) dtFactory
      (star (Base g.lo g.n g.fz H₀ fun _ => True) (lift R)))
    (Q := fun g => Holds (HeapAt κ hId) dtFactory
      (star (Base g.lo g.n g.fz H₀ (Sorted g.lo g.n)) (lift R)))
    (fun g hg => ?_) ?_ ?_
  · -- For each ghost value, `sort_sep` under the frame; leaving the block drops `i`.
    refine Core.Logic.HoareTotal.block π testParams ?_ ?_
    · have h := sort_sep (lo := g.lo) (n := g.n) (H₀ := H₀) hg.1 R
      rw [sort_body_eq] at h
      exact h
    · rintro ρ ⟨hf, H, ⟨mv, hh, hsel⟩, H₁, H₂, hd, hj, ⟨⟨hfz, hl, hnn, m, hm, hS⟩, hs⟩, hr⟩
      have hkeep : ∀ z, z ≠ iId → dropVars (Block.definedVars (P := Core.Expression)
          (C := Core.Command) sortBody true) ρ.store z = ρ.store z := fun z hz => by
        rw [sort_defined]; simp [dropVars, hz]
      exact ⟨hf, H, ⟨mv, (hkeep _ (by decide)).trans hh, hsel⟩, H₁, H₂, hd, hj,
        ⟨⟨hfz, (hkeep _ (by decide)).trans hl, (hkeep _ (by decide)).trans hnn, m,
          (hkeep _ (by decide)).trans hm, hS⟩, hs⟩, hr⟩
  · -- The entry gives the ghost values: read `cells` on the fragment.
    rintro ρ ⟨hf, Hf, hH, H₁, H₂, hd, hj, ⟨⟨m, hmH, hpre, hfac, -, hin, -⟩, rfl, -⟩, hr⟩
    have hfac' : ρ.factory.factory = dtFactory := hfac
    have hops := dt_bool_ops hfac'
    obtain ⟨⟨l, c⟩, hmem, hce⟩ := sort_has_pre
    have hev : Core.Expression.eval ρ.factory (withHeapMaps κ hId ρ m m).store cellsE =
        some (HasBool.ttVal ρ.factory) := by
      rcases hpre l c hmem (someValuation _) with ⟨_, hex⟩ | ⟨hne, _⟩
      · rw [← hce]; exact hex
      · exact absurd hfac hne
    obtain ⟨ul, hul, htyl⟩ := hin loId .int (by rw [sort_inputs]; simp)
    obtain ⟨un, hun, htyn⟩ := hin nId .int (by rw [sort_inputs]; simp)
    obtain ⟨lo, hl⟩ := int_of_eval hev (by decide +kernel) hul htyl
    obtain ⟨n, hn⟩ := int_of_eval hev (by decide +kernel) hun htyn
    have hcells := (cells_iff_eval hops (hfac' ▸ dt_intLe) (hfac' ▸ dt_intLt)
      (hfac' ▸ dt_intAdd) withHeapMaps_store_self hl hn).mp hev
    rw [withHeapMaps_other hna hoa] at hl
    rw [withHeapMaps_other hnb hob] at hn
    have hA : ∀ k, lo ≤ k ∧ k < lo + n → H₁ k ≠ none := fun k hk => by
      rw [← hmH, heapOf_ne_none_iff]; exact hcells k hk
    obtain ⟨mw, hmw, _⟩ := id hH
    exact ⟨⟨lo, n, ρ.factory, m⟩, ⟨hfac', hmH, hA⟩, hf, Hf, hH, H₁, H₂, hd, hj,
      ⟨⟨rfl, hl, hn, mw, hmw, trivial⟩, fun _ _ => rfl, hA⟩, hr⟩
  · -- The final fragment is held by `copyCells` of the final heap over the entry fragment's
    -- map, and `cells` and `sorted` hold of it.
    rintro ⟨lo, n, f, mI⟩ ⟨σ, f⟩ ⟨hfz, hmI, -⟩
      ⟨hf, Hf', ⟨mw, hh, hsel⟩, H₁, H₂, hd, hj, ⟨⟨hb0, hl, hnn, mb, hmb, hS⟩, hs⟩, hr⟩
    simp only at hb0 hf hh hsel hl hnn hfz hmI hmb hS
    subst f
    obtain rfl := heapVal_inj (Option.some.inj (hmb.symm.trans hh))
    have hops := dt_bool_ops hf
    have hupd : f.factory["update"]? = some Core.mapUpdateFunc.func := hf ▸ dt_heapFactory.update
    let m' := copyCells f mI mb lo n.toNat
    have hsel' : ∀ k : Int, Core.selectInterp f.model (intS f) (κ.sort f) m' k =
        if lo ≤ k ∧ k < lo + n then Core.selectInterp f.model (intS f) (κ.sort f) mb k
        else Core.selectInterp f.model (intS f) (κ.sort f) mI k := fun k => by
      rw [sel_copyCells hupd]
      by_cases hn0 : 0 ≤ n
      · rw [Int.toNat_of_nonneg hn0]
      · have h1 : ¬(lo ≤ k ∧ k < lo + ((n.toNat : Nat) : Int)) := by omega
        have h2 : ¬(lo ≤ k ∧ k < lo + n) := by omega
        rw [ite_eq_right h1, ite_eq_right h2]
    -- In the segment, `m'` holds the final heap's cells.
    have hseg : ∀ k, lo ≤ k ∧ k < lo + n → selI f m' k = selI f mb k := fun k hk => by
      show Core.selectInterp f.model (intS f) (κ.sort f) m' k = Core.selectInterp f.model (intS f)
        (κ.sort f) mb k
      rw [hsel' k, ite_eq_left hk]
    -- In the segment, the final heap's map holds the final fragment's cells.
    have hin : ∀ k, lo ≤ k ∧ k < lo + n →
        heapOf f.model (κ.keySort f) (κ.sort f) (κ.key f) (κ.unalloc f) mb k = H₁ k :=
          fun k hk => by
      rw [hsel, ← hj]
      show (H₁ k).or (H₂ k) = H₁ k
      obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp (hs.2 k hk)
      rw [hx]; rfl
    have hm' : heapOf f.model (κ.keySort f) (κ.sort f) (κ.key f) (κ.unalloc f) m' = H₁ := by
      funext k
      by_cases hk : lo ≤ k ∧ k < lo + n
      · rw [← hin k hk]
        show cellOf _ (Core.selectInterp _ (intS f) _ m' k) =
          cellOf _ (Core.selectInterp _ (intS f) _ mb k)
        rw [hsel' k, ite_eq_left hk]
      · rw [hs.1 k hk, ← hmI]
        show cellOf _ (Core.selectInterp _ (intS f) _ m' k) =
          cellOf _ (Core.selectInterp _ (intS f) _ mI k)
        rw [hsel' k, ite_eq_right hk]
    refine ⟨hf, Hf', ⟨mb, hh, hsel⟩, H₁, H₂, hd, hj, ⟨m', mI, hm', hmI, ?_⟩, hr⟩
    intro label check hmem _ _
    refine .inl ⟨hf, ?_⟩
    change Core.Expression.eval f (withHeapMaps κ hId ⟨σ, f⟩ m' mI).store check.expr =
      some (HasBool.ttVal f)
    have hl' : (withHeapMaps κ hId ⟨σ, f⟩ m' mI).store loId = some (intOf f lo) :=
      (withHeapMaps_other hna hoa).trans hl
    have hn' : (withHeapMaps κ hId ⟨σ, f⟩ m' mI).store nId = some (intOf f n) :=
      (withHeapMaps_other hnb hob).trans hnn
    rw [sort_post_expr _ hmem]
    refine eval_and hops ?_ ?_
    · refine (cells_iff_eval hops (hf ▸ dt_intLe) (hf ▸ dt_intLt) (hf ▸ dt_intAdd)
        withHeapMaps_store_self hl' hn').mpr fun k hk => ?_
      erw [← heapOf_ne_none_iff, hm']
      exact hs.2 k hk
    · refine eval_sorted hops (hf ▸ dt_intLe) (hf ▸ dt_intLt) (hf ▸ dt_intAdd) (dt_cellLt hf)
        (hf ▸ dt_strLt) withHeapMaps_store_self hl' hn' fun k ⟨hk, hk1⟩ => ?_
      rw [hseg k ⟨hk, by omega⟩, hseg (k + 1) ⟨by omega, hk1⟩]
      exact hS k hk hk1

/-! ## `Sort` meets its whole-heap contract -/

/-- `Sort`'s outputs. -/
private theorem sort_outputs : sortProc.header.outputs.toList = [(hId, heapTy)] := by
  native_decide

/-- The clauses of `Sort`'s `spec separation(h)` read `h` as a heap, and not `old h`. -/
private theorem sort_clauses : SeparationClausesWF κ hId
    (Core.SeparationSpec.joinClauses "Sort_requires_0" Core.valueLoc sortReqs).2.expr
    (Core.SeparationSpec.joinClauses "Sort_ensures_0" Core.valueLoc sortEns).2.expr := by
  have hP : (Core.SeparationSpec.joinClauses "Sort_requires_0" Core.valueLoc sortReqs).2.expr =
      cellsE := by native_decide
  have hQ : (Core.SeparationSpec.joinClauses "Sort_ensures_0" Core.valueLoc sortEns).2.expr =
      andE cellsE sortedE := by native_decide
  rw [hP, hQ]
  refine ⟨by native_decide, ?_, ?_, ?_, ?_⟩
  · show (cellsE.freeVars.all fun p => p.1 != hId ||
      p.2 == some (Core.SeparationSpec.heapTy .int cellTy)) = true
    native_decide
  · show (cellsE.freeVars.all fun p => p.1 != Core.CoreIdent.mkOld hId.name) = true
    native_decide
  · show ((andE cellsE sortedE).freeVars.all fun p => p.1 != hId ||
      p.2 == some (Core.SeparationSpec.heapTy .int cellTy)) = true
    native_decide
  · show ((andE cellsE sortedE).freeVars.all fun p => p.1 != Core.CoreIdent.mkOld hId.name ||
      p.2 == some (Core.SeparationSpec.heapTy .int cellTy)) = true
    native_decide

/-- `Sort`'s header and body fit its `spec separation(h)`. -/
private theorem sort_header : SeparationHeaderWF κ hId [] sortProc where
  input := by rw [sort_inputs]; simp
  inout := by native_decide
  inputTy ty h := by
    rw [sort_inputs] at h
    simp only [loId, nId, hId, List.mem_cons, Prod.mk.injEq, Lambda.Identifier.mk.injEq,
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

/-- **`Sort` meets its whole-heap contract**, under total correctness: from a heap that splits
    into a fragment allocating the `n` cells from `lo` and a rest, every run of the body
    terminates with valid assertions and ends with a heap that splits into a fragment
    allocating the same cells, their data sorted, and the same rest
    (`Hoare.Procedure.contractTripleTotal`). It follows from `sort_meets_sep_contract_total`
    by `Separation.Procedure.contractTripleTotal_of_contractSepTripleTotal`. -/
theorem sort_meets_contract_total :
    Core.Logic.Hoare.Procedure.contractTripleTotal sortAST testParams "Sort" :=
  Separation.Procedure.contractTripleTotal_of_contractSepTripleTotal (m := Core.valueLoc)
    (reqs := sortReqs) (ens := sortEns) (factory_sort ▸ dt_mapSepConj)
    (factory_sort ▸ dt_mapSplit) (factory_sort ▸ dt_boolAnd) sort_clauses
    (fun proc₀ hfind => by
      rw [show sortAST.findProcByString? "Sort" = some sortProc from sort_find] at hfind
      cases hfind
      exact Core.Procedure.forall_instance_of_typeArgs_nil sort_mono ⟨sort_spec, sort_header⟩)
    sort_meets_sep_contract_total

/-! ## `Sort` under partial correctness -/

/-- **`Sort` meets its contract on the fragment it owns**, under partial correctness
    (`Separation.Procedure.contractSepTriple`): from a fragment allocating the `n` cells from
    `lo`, the assertions of every run hold, and a run that finishes ends with a fragment
    allocating the same cells, their data sorted, whatever disjoint rest of the heap a frame
    describes. It is proved from `sort_sep_partial` with the partial rules. -/
theorem sort_meets_sep_contract :
    Separation.Procedure.contractSepTriple sortAST testParams κ hId "Sort"
      (fun _ => sortFrag) := by
  refine ⟨sortProc, sort_find,
    Core.Procedure.forall_instance_of_typeArgs_nil sort_mono ⟨by native_decide, ?_⟩⟩
  rw [sort_proc_body]
  intro H₀
  rw [factory_sort]
  intro R
  have hna : loId ≠ hId := by decide
  have hoa : loId ≠ hOldId := by simp [loId, hOldId, Core.CoreIdent.mkOld, Core.CoreIdent.oldStr]
  have hnb : nId ≠ hId := by decide
  have hob : nId ≠ hOldId := by simp [nId, hOldId, Core.CoreIdent.mkOld, Core.CoreIdent.oldStr]
  refine Core.Logic.Hoare.ghost π testParams (C := SortGhost.OK H₀)
    (P := fun g => Holds (HeapAt κ hId) dtFactory
      (star (Base g.lo g.n g.fz H₀ fun _ => True) (lift R)))
    (Q := fun g => Holds (HeapAt κ hId) dtFactory
      (star (Base g.lo g.n g.fz H₀ (Sorted g.lo g.n)) (lift R)))
    (fun g hg => ?_) ?_ ?_
  · -- For each ghost value, `sort_sep` under the frame; leaving the block drops `i`.
    refine Core.Logic.Hoare.block π testParams ?_ ?_
    · have h := sort_sep_partial (lo := g.lo) (n := g.n) (H₀ := H₀) hg.1 R
      rw [sort_body_eq] at h
      exact h
    · rintro ρ ⟨hf, H, ⟨mv, hh, hsel⟩, H₁, H₂, hd, hj, ⟨⟨hfz, hl, hnn, m, hm, hS⟩, hs⟩, hr⟩
      have hkeep : ∀ z, z ≠ iId → dropVars (Block.definedVars (P := Core.Expression)
          (C := Core.Command) sortBody true) ρ.store z = ρ.store z := fun z hz => by
        rw [sort_defined]; simp [dropVars, hz]
      exact ⟨hf, H, ⟨mv, (hkeep _ (by decide)).trans hh, hsel⟩, H₁, H₂, hd, hj,
        ⟨⟨hfz, (hkeep _ (by decide)).trans hl, (hkeep _ (by decide)).trans hnn, m,
          (hkeep _ (by decide)).trans hm, hS⟩, hs⟩, hr⟩
  · -- The entry gives the ghost values: read `cells` on the fragment.
    rintro ρ ⟨hf, Hf, hH, H₁, H₂, hd, hj, ⟨⟨m, hmH, hpre, hfac, -, hin, -⟩, rfl, -⟩, hr⟩
    have hfac' : ρ.factory.factory = dtFactory := hfac
    have hops := dt_bool_ops hfac'
    obtain ⟨⟨l, c⟩, hmem, hce⟩ := sort_has_pre
    have hev : Core.Expression.eval ρ.factory (withHeapMaps κ hId ρ m m).store cellsE =
        some (HasBool.ttVal ρ.factory) := by
      rcases hpre l c hmem (someValuation _) with ⟨_, hex⟩ | ⟨hne, _⟩
      · rw [← hce]; exact hex
      · exact absurd hfac hne
    obtain ⟨ul, hul, htyl⟩ := hin loId .int (by rw [sort_inputs]; simp)
    obtain ⟨un, hun, htyn⟩ := hin nId .int (by rw [sort_inputs]; simp)
    obtain ⟨lo, hl⟩ := int_of_eval hev (by decide +kernel) hul htyl
    obtain ⟨n, hn⟩ := int_of_eval hev (by decide +kernel) hun htyn
    have hcells := (cells_iff_eval hops (hfac' ▸ dt_intLe) (hfac' ▸ dt_intLt)
      (hfac' ▸ dt_intAdd) withHeapMaps_store_self hl hn).mp hev
    rw [withHeapMaps_other hna hoa] at hl
    rw [withHeapMaps_other hnb hob] at hn
    have hA : ∀ k, lo ≤ k ∧ k < lo + n → H₁ k ≠ none := fun k hk => by
      rw [← hmH, heapOf_ne_none_iff]; exact hcells k hk
    obtain ⟨mw, hmw, _⟩ := id hH
    exact ⟨⟨lo, n, ρ.factory, m⟩, ⟨hfac', hmH, hA⟩, hf, Hf, hH, H₁, H₂, hd, hj,
      ⟨⟨rfl, hl, hn, mw, hmw, trivial⟩, fun _ _ => rfl, hA⟩, hr⟩
  · -- The final fragment is held by `copyCells` of the final heap over the entry fragment's
    -- map, and `cells` and `sorted` hold of it.
    rintro ⟨lo, n, f, mI⟩ ⟨σ, f⟩ ⟨hfz, hmI, -⟩
      ⟨hf, Hf', ⟨mw, hh, hsel⟩, H₁, H₂, hd, hj, ⟨⟨hb0, hl, hnn, mb, hmb, hS⟩, hs⟩, hr⟩
    simp only at hb0 hf hh hsel hl hnn hfz hmI hmb hS
    subst f
    obtain rfl := heapVal_inj (Option.some.inj (hmb.symm.trans hh))
    have hops := dt_bool_ops hf
    have hupd : f.factory["update"]? = some Core.mapUpdateFunc.func := hf ▸ dt_heapFactory.update
    let m' := copyCells f mI mb lo n.toNat
    have hsel' : ∀ k : Int, Core.selectInterp f.model (intS f) (κ.sort f) m' k =
        if lo ≤ k ∧ k < lo + n then Core.selectInterp f.model (intS f) (κ.sort f) mb k
        else Core.selectInterp f.model (intS f) (κ.sort f) mI k := fun k => by
      rw [sel_copyCells hupd]
      by_cases hn0 : 0 ≤ n
      · rw [Int.toNat_of_nonneg hn0]
      · have h1 : ¬(lo ≤ k ∧ k < lo + ((n.toNat : Nat) : Int)) := by omega
        have h2 : ¬(lo ≤ k ∧ k < lo + n) := by omega
        rw [ite_eq_right h1, ite_eq_right h2]
    -- In the segment, `m'` holds the final heap's cells.
    have hseg : ∀ k, lo ≤ k ∧ k < lo + n → selI f m' k = selI f mb k := fun k hk => by
      show Core.selectInterp f.model (intS f) (κ.sort f) m' k = Core.selectInterp f.model (intS f)
        (κ.sort f) mb k
      rw [hsel' k, ite_eq_left hk]
    -- In the segment, the final heap's map holds the final fragment's cells.
    have hin : ∀ k, lo ≤ k ∧ k < lo + n →
        heapOf f.model (κ.keySort f) (κ.sort f) (κ.key f) (κ.unalloc f) mb k = H₁ k :=
          fun k hk => by
      rw [hsel, ← hj]
      show (H₁ k).or (H₂ k) = H₁ k
      obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp (hs.2 k hk)
      rw [hx]; rfl
    have hm' : heapOf f.model (κ.keySort f) (κ.sort f) (κ.key f) (κ.unalloc f) m' = H₁ := by
      funext k
      by_cases hk : lo ≤ k ∧ k < lo + n
      · rw [← hin k hk]
        show cellOf _ (Core.selectInterp _ (intS f) _ m' k) =
          cellOf _ (Core.selectInterp _ (intS f) _ mb k)
        rw [hsel' k, ite_eq_left hk]
      · rw [hs.1 k hk, ← hmI]
        show cellOf _ (Core.selectInterp _ (intS f) _ m' k) =
          cellOf _ (Core.selectInterp _ (intS f) _ mI k)
        rw [hsel' k, ite_eq_right hk]
    refine ⟨hf, Hf', ⟨mb, hh, hsel⟩, H₁, H₂, hd, hj, ⟨m', mI, hm', hmI, ?_⟩, hr⟩
    intro label check hmem _ _
    refine .inl ⟨hf, ?_⟩
    change Core.Expression.eval f (withHeapMaps κ hId ⟨σ, f⟩ m' mI).store check.expr =
      some (HasBool.ttVal f)
    have hl' : (withHeapMaps κ hId ⟨σ, f⟩ m' mI).store loId = some (intOf f lo) :=
      (withHeapMaps_other hna hoa).trans hl
    have hn' : (withHeapMaps κ hId ⟨σ, f⟩ m' mI).store nId = some (intOf f n) :=
      (withHeapMaps_other hnb hob).trans hnn
    rw [sort_post_expr _ hmem]
    refine eval_and hops ?_ ?_
    · refine (cells_iff_eval hops (hf ▸ dt_intLe) (hf ▸ dt_intLt) (hf ▸ dt_intAdd)
        withHeapMaps_store_self hl' hn').mpr fun k hk => ?_
      erw [← heapOf_ne_none_iff, hm']
      exact hs.2 k hk
    · refine eval_sorted hops (hf ▸ dt_intLe) (hf ▸ dt_intLt) (hf ▸ dt_intAdd) (dt_cellLt hf)
        (hf ▸ dt_strLt) withHeapMaps_store_self hl' hn' fun k ⟨hk, hk1⟩ => ?_
      rw [hseg k ⟨hk, by omega⟩, hseg (k + 1) ⟨by omega, hk1⟩]
      exact hS k hk hk1

/-! ## `Sort` meets its whole-heap contract -/

/-- **`Sort` meets its whole-heap contract**, under partial correctness
    (`Hoare.Procedure.contractTriple`), from `sort_meets_sep_contract` by the partial bridge
    (`Separation.Procedure.contractTriple_of_contractSepTriple`). -/
theorem sort_meets_contract :
    Core.Logic.Hoare.Procedure.contractTriple sortAST testParams "Sort" :=
  Separation.Procedure.contractTriple_of_contractSepTriple (m := Core.valueLoc)
    (reqs := sortReqs) (ens := sortEns) (factory_sort ▸ dt_mapSepConj)
    (factory_sort ▸ dt_mapSplit) (factory_sort ▸ dt_boolAnd) sort_clauses
    (fun proc₀ hfind => by
      rw [show sortAST.findProcByString? "Sort" = some sortProc from sort_find] at hfind
      cases hfind
      exact Core.Procedure.forall_instance_of_typeArgs_nil sort_mono ⟨sort_spec, sort_header⟩)
    sort_meets_sep_contract

end Strata.SeparationBubbleSortTest
