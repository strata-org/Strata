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

namespace Strata.SeparationListReverseTest

open HoareUtils
open Core.Logic
open Core.Logic.Separation hiding Triple LocalTriple
open Core.Logic.SeparationTotal hiding Triple LocalTriple
open Strata.Util (Heap PCM)
open Strata.SeparationUtils
open Core.Logic.SeparationUsingMapHeapPrelude (hId hOldId val_of_typed cellHeap tvK tvT cellTyAt
  heapTyAt ShapeMd PreludeProcs)

/-- The program, without the prelude it uses.  It comes first in the file: the translation
    records the byte offsets of its statements in their metadata, which the body below spells
    out with `loc`, so an edit above it moves them. -/
private def revPgm : Program :=
#strata
program Core;

// What the program uses from the prelude, declared for the parser; `withPrelude` replaces
// these by the prelude's declarations, which are the same.
datatype Cell (K : Type, T : Type) { Addr(addr: K), Data(data: T) };
datatype Option (a : Type) { None(), Some(val: a) };
function pointsTo<K, T>(m : Map K (Option (Cell K T)), x : K, v : Option (Cell K T)) : bool;

datatype Node { MkNode(data: string, next: int) };
datatype SList { SNil(), SCons(hd: string, tl: SList) };

// h is exactly a list of n nodes from x to the null address 0, holding the data xs.
rec function lseg(h : Map int (Option (Cell int Node)), x : int, xs : SList, n : int) : bool
  decreases n
{
  if int.le(n, 0) then x == 0 && xs == SNil() && (forall k : int :: h[k] == None())
  else x != 0 && (exists d : string :: exists ys : SList :: exists y : int ::
    xs == SCons(d, ys) && Map.sepConj(h,
      fun hx : Map int (Option (Cell int Node)) => pointsTo(hx, x, Some(Data(MkNode(d, y)))),
      fun hr : Map int (Option (Cell int Node)) => lseg(hr, y, ys, int.sub(n, 1)), None()))
};

// rs is the n data of xs, reversed, followed by acc.
rec function revOnto(xs : SList, acc : SList, rs : SList, n : int) : bool
  decreases n
{
  if int.le(n, 0) then xs == SNil() && rs == acc
  else (exists d : string :: exists ys : SList ::
    xs == SCons(d, ys) && revOnto(ys, SCons(d, acc), rs, int.sub(n, 1)))
};

// Reverse in place the list of n nodes from x; r is its new first node, and the data of the
// reversed list are those of the list at entry, old(h), reversed.
// k counts the nodes left from q: the loop's measure is read off the store.
procedure Reverse(x : int, n : int, inout h : Map int (Option (Cell int Node)), out r : int)
spec separation(h) {
  requires [list]: exists xs : SList :: lseg(h, x, xs, n);
  ensures [reversed]: exists xs : SList :: exists rs : SList ::
    lseg(old(h), x, xs, n) && (revOnto(xs, SNil(), rs, n) && lseg(h, r, rs, n));
}
{
  var p : int;
  p := 0;
  var q : int;
  q := x;
  var k : int;
  k := n;
  while (q != 0) {
    var c : Option (Cell int Node);
    call MapHeap.Load(q, h, out c);
    var w : Option (Cell int Node);
    w := Some(Data(MkNode(Node..data(Cell..data(Option..val(c))), p)));
    call MapHeap.Store(q, w, inout h);
    p := q;
    q := Node..next(Cell..data(Option..val(c)));
    k := int.sub(k, 1);
  }
  r := p;
};
#end

open Strata.Logic.Separation (star lift)

/-- The program after the prelude (`Core.Logic.SeparationUsingMapHeapPrelude`), type-checked. -/
private def revAST : Core.Program :=
  match Core.typeCheck { Core.VerifyOptions.default with verbose := .quiet }
      (eraseProgLocs (Core.Logic.SeparationUsingMapHeapPrelude.withPrelude
        (TransM.run Inhabited.default (translateProgram revPgm)).fst)) with
  | .ok p => p
  | .error _ => default


/-! # In-place list reversal, with ghost contents

The program uses the prelude (`Core.Logic.SeparationUsingMapHeapPrelude`): the heap is a
`Map int (Option (Cell int Node))`, a cell holding `None()` being unallocated, and a cell
`Some(Data(MkNode(d, y)))` holds a node with the data `d` and the address `y` of the next node,
`0` being null.
`lseg(h, x, xs, n)` says that `h` is exactly a list of `n` nodes from `x` to null whose data are
the ghost list `xs`; it is a recursive function whose body unfolds one node with `Map.sepConj`
and the prelude's `pointsTo`.
`revOnto(xs, acc, rs, n)` says that `rs` is the `n` data of `xs`, reversed, followed by `acc`.

`Reverse(x, n, h, r)` reverses the list in place, calling the prelude's `MapHeap.Load` and
`MapHeap.Store` once per node. Its contract is a separation specification, `spec separation(h)`,
about the fragment of the heap it owns: `list` requires `exists xs :: lseg(h, x, xs, n)`, and
`reversed` ensures that `h` is a list of `n` nodes from `r` whose data reverse those of the entry
fragment `old(h)`. The data `xs` are not an argument: `reversed` names them again by `exists`, and
`lseg(old(h), x, xs, n)` ties them to the entry. The translation elaborates the contract into a
contract about the whole heap (`Core.SeparationSpec.separationSpec`), which callers use: the heap
splits into such a fragment and a rest, which the body keeps.

A call asserts the callee's contract over the functions the callee sees (`Procedure.contractPre`
fixes the runtime factory). `withPrelude` puts `MapHeap.Load` and `MapHeap.Store` right before
`Reverse`, so they see the same functions as `Reverse`, `Node`, `SList`, `lseg` and `revOnto`
included (`preludeProcs`), and each call is a local action (`load_call_local`, `store_call_local`).

- `rev_sep` proves, in separation logic, that the body terminates with valid assertions and
  ends with the reversed list. The loop's invariant (`Inv`) splits the fragment into the
  reversed part, a list from `p`, and the part left, a list from `q`, as two Lean-level maps of
  the model (`Disj`), and relates their data to the entry's, `xs0`, through `revOnto`.
  Each iteration unfolds the first node of the part left (`lseg_cases`) and folds it, pointing
  back at `p`, onto the reversed part (`lseg_cons`); `k` counts the nodes left and is the
  loop's measure.
- `rev_meets_sep_contract_total` reads it as `Reverse`'s fragment contract
  (`Core.SeparationSpec.fragmentSpec`) on its fragment
  (`Separation.Procedure.contractSepTripleTotal`).
- `rev_meets_contract_total` derives the whole-heap contract
  (`Hoare.Procedure.contractTripleTotal`) from it
  (`Separation.Procedure.contractTripleTotal_of_contractSepTripleTotal`).

`n` is an argument because a loop's measure is a function of the store: `k` starts at `n` and
`lseg` says that the part left has `k` nodes.

The proofs need, in every model of the factory, the facts the functions' definitions give:
the bodies of `lseg` and `revOnto` (`FactoryG.InterpConsistent`), the concrete evaluators of the
destructors (`Destrs`), the prelude's `pointsTo` (`pointsTo_iff_at`), and that `Some(w)` is not
`None()` (`some_ne_none`, from constructor
disjointness).

Facts about the translated program use `native_decide`: the translation is `partial`, so the
kernel cannot reduce it.
-/

/-- `Reverse`'s procedures, by name. -/
private abbrev π : String → Option Core.Procedure := revAST.findProcByString?

/-- `q`. -/
private def qId : Core.Expression.Ident := ⟨"q", ()⟩
/-- `w`. -/
private def wId : Core.Expression.Ident := ⟨"w", ()⟩

/-- The heap of the program: the prelude's maps from integer addresses to
    `Option (Cell int Node)`, a cell holding `None()` being unallocated. -/
private noncomputable abbrev κ : HeapKind := nodeHeap

/-- `Node..data(e)`. -/
private abbrev dataNE (e : Core.Expression.Expr) : Core.Expression.Expr :=
  .app Core.valueLoc (.op Core.valueLoc ⟨"Node..data", ()⟩ (some (.arrow nodeTy dataTy))) e
/-- `Node..next(e)`. -/
private abbrev nextE (e : Core.Expression.Expr) : Core.Expression.Expr :=
  .app Core.valueLoc (.op Core.valueLoc ⟨"Node..next", ()⟩ (some (.arrow nodeTy .int))) e
/-- The cell written at `q`: `Some(Data(MkNode(Node..data(Cell..data(Option..val(c))), p)))`. -/
private abbrev newE : Core.Expression.Expr := someE (dataCE (mkNodeE (dataNE nodeOfC) (v pId)))

/-- `q != 0`. -/
private abbrev guardE : Core.Expression.Expr := notE (.eq Core.valueLoc (v qId) (ic 0))

/-- The cell type, as a declaration gives it. -/
private abbrev ocLTy : Lambda.LTy := .forAll [] ocTy

/-- `var c : Option (Cell int Node); call MapHeap.Load(q, h, out c)`. -/
private abbrev loadPart : Core.Statements :=
  [Core.Statement.init cId ocLTy .nondet (loc 3323 3354),
    Core.Statement.call "MapHeap.Load" (some [.forAll [] .int, .forAll [] nodeTy])
      (SeparationUsingMapHeapPrelude.loadArgs .int nodeTy qId cId) (loc 3359 3390)]

/-- `var w : Option (Cell int Node)`, `w := Some(Data(MkNode(…, p)))` and
    `call MapHeap.Store(q, w, inout h)`. -/
private abbrev storePart : Core.Statements :=
  [Core.Statement.init wId ocLTy .nondet (loc 3395 3426),
    Core.Statement.set wId newE (loc 3431 3498),
    Core.Statement.call "MapHeap.Store" (some [.forAll [] .int, .forAll [] nodeTy])
      (SeparationUsingMapHeapPrelude.storeArgs .int nodeTy qId wId) (loc 3503 3537)]

/-- `p := q`. -/
private abbrev setP : Core.Statement := Core.Statement.set pId (v qId) (loc 3542 3549)
/-- `q := Node..next(Cell..data(Option..val(c)))`. -/
private abbrev setQ : Core.Statement := Core.Statement.set qId (nextE nodeOfC) (loc 3554 3598)
/-- `k := int.sub(k, 1)`. -/
private abbrev setK : Core.Statement := Core.Statement.set kId (subE (v kId) (ic 1)) (loc 3603 3622)

/-- The body of the loop. -/
private abbrev loopBody : Core.Statements :=
  loadPart ++ (storePart ++ ([setP] ++ ([setQ] ++ [setK])))

/-- The loop. -/
private abbrev loopS : Core.Statement := .loop (.det guardE) none [] loopBody (loc 3302 3626)

/-- `r := p`. -/
private abbrev setR : Core.Statement := Core.Statement.set rId (v pId) (loc 3629 3636)

/-- The body of `Reverse`. -/
private abbrev revBody : Core.Statements :=
  [Core.Statement.init pId intLTy .nondet (loc 3227 3239)] ++
  ([Core.Statement.set pId (ic 0) (loc 3242 3249)] ++
  ([Core.Statement.init qId intLTy .nondet (loc 3252 3264)] ++
  ([Core.Statement.set qId (v sxId) (loc 3267 3274)] ++
  ([Core.Statement.init kId intLTy .nondet (loc 3277 3289)] ++
  ([Core.Statement.set kId (v nId) (loc 3292 3299)] ++
  ([loopS] ++
  [setR]))))))

/-- The translated body of `Reverse` is `revBody`. -/
private theorem rev_body_eq : bodyOf revAST "Reverse" = revBody := by native_decide

/-! ## The functions `Reverse` sees -/

/-- The functions `Reverse` sees: Core's, those of `Option`, `Node` and `SList`, `lseg` and
    `revOnto`. -/
private abbrev dtF : Lambda.Factory Core.CoreLParams := revAST.factoryBeforeProcedure "Reverse"

/-- `dtF` resolves `Int.Le` to Core's order. -/
private theorem dt_intLe : dtF["Int.Le"]? = some (Lambda.intLeFunc (T := Core.CoreLParams)).func :=
  Core.Program.factoryBeforeProcedure_getElem?_of_core _ _ Core.coreFactory_intLe
/-- `dtF` resolves `Int.Sub` to Core's subtraction. -/
private theorem dt_intSub :
    dtF["Int.Sub"]? = some (Lambda.intSubFunc (T := Core.CoreLParams)).func :=
  Core.Program.factoryBeforeProcedure_getElem?_of_core _ _ Core.coreFactory_intSub
/-- `dtF` resolves `Map.sepConj` to Core's function. -/
private theorem dt_mapSepConj : dtF["Map.sepConj"]? = some Core.mapSepConjFunc.func :=
  Core.Program.factoryBeforeProcedure_getElem?_of_core _ _ Core.coreFactory_mapSepConj
/-- `dtF` resolves `Map.split` to Core's function. -/
private theorem dt_mapSplit : dtF["Map.split"]? = some Core.mapSplitFunc.func :=
  Core.Program.factoryBeforeProcedure_getElem?_of_core _ _ Core.coreFactory_mapSplit
/-- `dtF` resolves `mapConst` to Core's function. -/
private theorem dt_mapConst : dtF["mapConst"]? = some Core.mapConstFunc.func :=
  Core.Program.factoryBeforeProcedure_getElem?_of_core _ _ Core.coreFactory_mapConst
/-- `dtF` resolves `Bool.Not` to Core's negation. -/
private theorem dt_boolNot :
    dtF["Bool.Not"]? = some (Lambda.boolNotFunc (T := Core.CoreLParams)).func :=
  Core.Program.factoryBeforeProcedure_getElem?_of_core _ _ Core.coreFactory_boolNot
/-- `dtF` has the functions a heap command needs. -/
private theorem dt_heapFactory : HeapFactory dtF :=
  heapFactory_before _ _

/-! ## The prelude's `MapHeap.Load` and `MapHeap.Store`

`withPrelude` puts `MapHeap.Load` and `MapHeap.Store` right before `Reverse`, so they see the
functions `Reverse` sees. -/

/-- The first precondition of the procedure `n`. -/
private def preOf (n : String) : Core.Procedure.Check :=
  ((procOf revAST n).spec.preconditions.toList.head?.map (·.2)).getD default
/-- The first postcondition of the procedure `n`. -/
private def postOf (n : String) : Core.Procedure.Check :=
  ((procOf revAST n).spec.postconditions.toList.head?.map (·.2)).getD default
/-- The metadata of the first statement of the procedure `n`, when it is an assignment. -/
private def cmdMdOf (n : String) : MetaData Core.Expression :=
  match bodyOf revAST n with
  | .cmd (.cmd (.set _ _ md)) :: _ => md
  | _ => #[]
/-- The metadata of the procedure `n`. -/
private def shapeMdOf (n : String) : ShapeMd := ⟨preOf n, postOf n, cmdMdOf n⟩

/-- A procedure such that only procedures are declared between it and `Reverse` sees the
    functions `Reverse` sees: a procedure adds no function. -/
private theorem factory_eq (name : String)
    (h : revAST.declsBeforeProcedure "Reverse" = revAST.declsBeforeProcedure name ++
      (revAST.declsBeforeProcedure "Reverse").drop (revAST.declsBeforeProcedure name).length)
    (hprocs : ((revAST.declsBeforeProcedure "Reverse").drop
      (revAST.declsBeforeProcedure name).length).all (·.kind == .proc)) :
    revAST.factoryBeforeProcedure name = dtF := by
  show _ = revAST.factoryBeforeProcedure "Reverse"
  unfold Core.Program.factoryBeforeProcedure
  rw [h, List.foldl_append, foldl_addToRuntimeFactory_procs _ _ hprocs]

/-- `Reverse`'s program holds the prelude's `MapHeap.Load` and `MapHeap.Store`, which see `dtF`. -/
private def preludeProcs : PreludeProcs revAST testParams dtF where
  loadMd := shapeMdOf "MapHeap.Load"
  storeMd := shapeMdOf "MapHeap.Store"
  load_find := by native_decide
  store_find := by native_decide
  load_factory := factory_eq _ (by native_decide) (by native_decide)
  store_factory := factory_eq _ (by native_decide) (by native_decide)
  heapFactory := dt_heapFactory
  load_noAxioms := by native_decide
  store_noAxioms := by native_decide
  noPrefixIdents := rfl
  noPrefixBlockLabels := rfl
  declaredFuncs _ := rfl

/-- The Boolean connectives of a runtime factory over `dtF`. -/
private theorem dt_bool_ops {f : Core.Expression.Factory} (hF : f.factory = dtF) : BoolOps f :=
  boolOps_before hF

/-- `dtF` has `lseg`, with the body `lsegBodyE`. -/
private theorem dt_lseg {f : Core.Expression.Factory} (hF : f.factory = dtF) :
    UserFn f "lseg" [(hId, lheapTy), (sxId, .int), (xsId, slTy), (nId, .int)] lsegBodyE :=
  UserFn.of_shape hF (by native_decide)

/-- `dtF` has the prelude's `pointsTo`. -/
private theorem dt_pointsTo {f : Core.Expression.Factory} (hF : f.factory = dtF) :
    UserFn f "pointsTo" [(smId, heapTyAt tvK tvT), (sxId, tvK), (svId, cellTyAt tvK tvT)]
      pointsToBodyE :=
  UserFn.of_shape hF (by native_decide)

/-- `dtF` has `revOnto`, with the body `revOntoBodyE`. -/
private theorem dt_revOnto {f : Core.Expression.Factory} (hF : f.factory = dtF) :
    UserFn f "revOnto" [(xsId, slTy), (accId, slTy), (rsId, slTy), (nId, .int)] revOntoBodyE :=
  UserFn.of_shape hF (by native_decide)

/-- The constructor `Some`. -/
private def someFn : Lambda.LFunc Core.CoreLParams := (dtF["Some"]?).get!
/-- The constructor `None`. -/
private def noneFn : Lambda.LFunc Core.CoreLParams := (dtF["None"]?).get!

/-- In every model of a factory over `dtF`, `Some(w)` is not `None()`. -/
private theorem some_ne_none {f : Core.Expression.Factory} (hF : f.factory = dtF) (w : CN f) :
    someL f w ≠ lnone f :=
  someL_ne_none (hF ▸ lookup_get! (by native_decide)) (hF ▸ lookup_get! (by native_decide))
    (fs := someFn) (fn := noneFn) (by native_decide) (by native_decide) (vx := ⟨"val", ()⟩)
    (by have h : someFn.inputs.toList = [(⟨"val", ()⟩, .ftvar "a")] := by native_decide
        exact h)
    (by native_decide)
    (by have h : noneFn.inputs.toList = [] := by native_decide
        exact h)
    (by native_decide) w

/-- The destructors of `dtF` take a node apart. -/
private structure Destrs (f : Core.Expression.Factory) : Prop where
  /-- `Option..val(Some(w)) = w`. -/
  val : ∀ w, valL f (someL f w) = w
  /-- `Cell..data(Data(w)) = w`. -/
  cdata : ∀ w, cdataL f (dataCL f w) = w
  /-- `Node..data(MkNode(z, w)) = z`. -/
  data : ∀ z w, dataL f (mkNodeL f z w) = z
  /-- `Node..next(MkNode(z, w)) = w`. -/
  next : ∀ z w, nextL f (mkNodeL f z w) = w

/-- The destructors of a runtime factory over `dtF` agree with their concrete evaluators. -/
private theorem dt_destrs {f : Core.Expression.Factory} (hF : f.factory = dtF) : Destrs f :=
  ⟨val_some (fn := (dtF["Option..val"]?).get!)
      (hF ▸ lookup_get! (F := dtF) (n := "Option..val") (by native_decide))
      (by native_decide) (by native_decide) (by native_decide),
    cdata_data (fn := (dtF["Cell..data"]?).get!)
      (hF ▸ lookup_get! (F := dtF) (n := "Cell..data") (by native_decide))
      (by native_decide) (by native_decide) (by native_decide),
    data_mkNode (fn := (dtF["Node..data"]?).get!)
      (hF ▸ lookup_get! (F := dtF) (n := "Node..data") (by native_decide))
      (by native_decide) (by native_decide) (by native_decide),
    next_mkNode (fn := (dtF["Node..next"]?).get!)
      (hF ▸ lookup_get! (F := dtF) (n := "Node..next") (by native_decide))
      (by native_decide) (by native_decide) (by native_decide)⟩

/-! ## Fragments as unions of maps -/

/-- The cell holding `x` under the runtime factory `f`. -/
private noncomputable abbrev cell (f : Core.Expression.Factory)
    (x : Lambda.SortDenote f.model.tcInterp (ocS f)) : Option Lambda.SemValue :=
  cellOf (lnone f) x

/-- The fragment `H` is the disjoint union of the heaps the maps `mp` and `mq` hold. -/
private def Disj (f : Core.Expression.Factory) (H : Heap Int Lambda.SemValue) (mp mq : LMap f) :
    Prop :=
  ∀ i, (lsel f mp i = lnone f ∨ lsel f mq i = lnone f) ∧
    H i = (cell f (lsel f mp i)).or (cell f (lsel f mq i))

/-- The fragment `H` is the disjoint union of the heap `mp` holds, the cell holding `w` at `a`,
    and the heap `m₂` holds. -/
private def Disj3 (f : Core.Expression.Factory) (H : Heap Int Lambda.SemValue) (mp : LMap f)
    (a : Int) (w : Lambda.SortDenote f.model.tcInterp (ocS f)) (m₂ : LMap f) : Prop :=
  lsel f mp a = lnone f ∧ lsel f m₂ a = lnone f ∧ H a = cell f w ∧
    ∀ i, i ≠ a → (lsel f mp i = lnone f ∨ lsel f m₂ i = lnone f) ∧
      H i = (cell f (lsel f mp i)).or (cell f (lsel f m₂ i))

/-- The cell of a value other than `None()` is allocated, holding it. -/
private theorem cell_some {f : Core.Expression.Factory}
    {w : Lambda.SortDenote f.model.tcInterp (ocS f)} (hw : w ≠ lnone f) :
    cell f w = some ⟨f.model.tcInterp, ocS f, w⟩ := by
  unfold cell cellOf; simp [hw]

/-- The cell of `None()` is unallocated. -/
private theorem cell_none {f : Core.Expression.Factory} : cell f (lnone f) = none := by
  unfold cell cellOf; simp

/-- **Splitting off the first node.**  Where `H` is the union of the heaps of `mp` and `mq`, and
    `mq` splits into a map holding exactly `w` at `a` and the map `m₂`, `H` is the union of the
    heap of `mp`, the cell at `a`, and the heap of `m₂`. -/
private theorem disj3_of {f : Core.Expression.Factory}
    (hsplit : f.factory["Map.split"]? = some Core.mapSplitFunc.func)
    {H : Heap Int Lambda.SemValue} {mp mq m₁ m₂ : LMap f} {a : Int}
    {w : Lambda.SortDenote f.model.tcInterp (ocS f)} (hD : Disj f H mp mq)
    (hs : lsplit f mq m₁ m₂ = true) (h₁ : lsel f m₁ a = w) (hw : w ≠ lnone f)
    (ho : ∀ i, i ≠ a → lsel f m₁ i = lnone f) : Disj3 f H mp a w m₂ := by
  have hc := (Core.mapSplit_iff_cells f.model hsplit _ _ _ _ _ _).mp hs
  rcases Core.mapSplitCell_eq_true.mp (hc a) with ⟨h1, _⟩ | ⟨_, h2, h3⟩
  · exact absurd (h₁.symm.trans h1) hw
  · have hq : lsel f mq a = w := h3.trans h₁
    have hp : lsel f mp a = lnone f := (hD a).1.resolve_right (by rw [hq]; exact hw)
    refine ⟨hp, h2, ?_, fun i hi => ?_⟩
    · rw [(hD a).2, hp, hq, cell_none, Option.none_or]
    · rcases Core.mapSplitCell_eq_true.mp (hc i) with ⟨_, h5⟩ | ⟨h4, _⟩
      · have h6 : lsel f mq i = lsel f m₂ i := h5
        rw [← h6]; exact hD i
      · exact absurd (ho i hi) h4

/-- **Writing the first node.**  Writing the cell of `w'` at `a` in the union of the heap of
    `mp`, the cell at `a`, and the heap of `m₂` gives the union of the heap of `mp` written at
    `a` and the heap of `m₂`. -/
private theorem disj_write {f : Core.Expression.Factory}
    (hupd : f.factory["update"]? = some Core.mapUpdateFunc.func)
    {H : Heap Int Lambda.SemValue} {mp m₂ : LMap f} {a : Int}
    {w w' : Lambda.SortDenote f.model.tcInterp (ocS f)} (hD : Disj3 f H mp a w m₂) :
    Disj f (H.write a (cell f w')) (Core.updateInterp f.model (intS f) (ocS f) mp a w') m₂ := by
  intro i
  show (Core.selectInterp _ (intS f) _ (Core.updateInterp _ (intS f) _ mp a w') i = lnone f ∨ _) ∧
    (if i = a then cell f w' else H i) =
      (cell f (Core.selectInterp _ (intS f) _ (Core.updateInterp _ (intS f) _ mp a w') i)).or _
  erw [sel_update_int hupd]
  by_cases hi : i = a
  · subst hi
    rw [ite_eq_left rfl, ite_eq_left rfl, hD.2.1, cell_none, Option.or_none]
    exact ⟨.inr rfl, rfl⟩
  · rw [ite_eq_right hi, ite_eq_right hi]
    exact hD.2.2.2 i hi

/-- The map holding `w'` at `a` and `None()` elsewhere, written over `mapConst(None())`. -/
private noncomputable abbrev single (f : Core.Expression.Factory) (a : Int)
    (w' : Lambda.SortDenote f.model.tcInterp (ocS f)) : LMap f :=
  Core.updateInterp f.model (intS f) (ocS f) (Core.mapConstInterp f.model (intS f) (ocS f)
    (lnone f)) a w'

/-- `single` holds `w'` at `a` and `None()` elsewhere. -/
private theorem sel_single {f : Core.Expression.Factory}
    (hupd : f.factory["update"]? = some Core.mapUpdateFunc.func)
    (hconst : f.factory["mapConst"]? = some Core.mapConstFunc.func) (a : Int)
    (w' : Lambda.SortDenote f.model.tcInterp (ocS f)) (i : Int) :
    lsel f (single f a w') i = if i = a then w' else lnone f := by
  show Core.selectInterp _ (intS f) _ (Core.updateInterp _ (intS f) _ _ a w') i = _
  erw [sel_update_int hupd,
    Core.select_mapConst (K := intS f) _ hconst]

/-- **The new first node.**  The map `mp` written at `a`, where it holds `None()`, with a value
    other than `None()` splits into `single` at `a` and `mp`. -/
private theorem split_single {f : Core.Expression.Factory}
    (hupd : f.factory["update"]? = some Core.mapUpdateFunc.func)
    (hconst : f.factory["mapConst"]? = some Core.mapConstFunc.func)
    (hsplit : f.factory["Map.split"]? = some Core.mapSplitFunc.func)
    {mp : LMap f} {a : Int} {w' : Lambda.SortDenote f.model.tcInterp (ocS f)}
    (hmp : lsel f mp a = lnone f) (hw' : w' ≠ lnone f) :
    lsplit f (Core.updateInterp f.model (intS f) (ocS f) mp a w') (single f a w') mp = true := by
  refine (Core.mapSplit_iff_cells f.model hsplit _ _ _ _ _ _).mpr fun (i : Int) => ?_
  rw [Core.mapSplitCell_eq_true]
  have h1 := sel_single hupd hconst a w' i
  change Core.selectInterp _ (intS f) _ (single f a w') i = _ at h1
  erw [h1, sel_update_int hupd]
  by_cases hi : i = a
  · subst hi
    rw [ite_eq_left rfl, ite_eq_left rfl]
    exact .inr ⟨hw', hmp, rfl⟩
  · rw [ite_eq_right hi, ite_eq_right hi]
    exact .inl ⟨rfl, rfl⟩

/-- At entry, the fragment is the union of the empty heap and the heap of the map holding it. -/
private theorem disj_init {f : Core.Expression.Factory}
    (hconst : f.factory["mapConst"]? = some Core.mapConstFunc.func)
    {H : Heap Int Lambda.SemValue} {m : LMap f}
    (hm : heapOf f.model (intS f) (ocS f) (fun a => a) (lnone f) m = H) :
    Disj f H (Core.mapConstInterp f.model (intS f) (ocS f) (lnone f)) m := by
  intro i
  have h0 : lsel f (Core.mapConstInterp f.model (intS f) (ocS f) (lnone f)) i = lnone f :=
    Core.select_mapConst (K := intS _) _ hconst _ i
  rw [h0, cell_none, Option.none_or, ← hm]
  exact ⟨.inl rfl, rfl⟩

/-- At exit, where the second heap is empty, the fragment is the heap of the first map. -/
private theorem heap_of_disj {f : Core.Expression.Factory} {H : Heap Int Lambda.SemValue}
    {mp mq : LMap f} (hD : Disj f H mp mq) (hq : ∀ i, lsel f mq i = lnone f) :
    heapOf f.model (intS f) (ocS f) (fun a => a) (lnone f) mp = H := by
  funext i
  rw [(hD i).2, hq i, cell_none, Option.or_none]
  rfl

/-! ## `Reverse` in separation logic -/

/-- An update of `z` leaves every other variable alone. -/
private theorem keep {σ σ' : Core.CoreStore} {z w : Core.Expression.Ident}
    (hrest : ∀ y, z ≠ y → σ' y = σ y)
    (hne : z ≠ w := by first | decide | simp [hId, pId, qId, kId, cId, wId, nId, xsId, rId, sxId]) :
    σ' w = σ w :=
  hrest w hne

/-- A cell-typed value of the runtime factory is a cell. -/
private theorem cell_of_valueOfTy {f : Core.Expression.Factory} {u : Core.Expression.Val}
    (h : HasVal.valueOfTy (P := Core.Expression) f u ocLTy) :
    ∃ y, u = ⟨f.model.tcInterp, ocS f, y⟩ := by
  obtain ⟨htc, hty⟩ := h
  obtain ⟨tc, s, y⟩ := u
  obtain rfl : s = ocS f :=
    Lambda.LSort.toMonoTy_injective (t := ocS f) (Option.some.inj hty).symm
  simp only at htc
  subst htc
  exact ⟨y, rfl⟩

/-- The loop's guard evaluates to whether `q` is not null. -/
private theorem eval_guard {ρ : Env Core.Expression} (hF : ρ.factory.factory = dtF) {qv : Int}
    (hq : ρ.store qId = some (intOf ρ.factory qv)) :
    Core.Expression.eval ρ.factory ρ.store guardE =
      some (Lambda.SemValue.ofBool ρ.factory.model.tcInterp (!decide (qv = 0))) := by
  refine Core.eval_app1_op "Bool.Not" (c := .bool) rfl rfl ?_
    (Core.boolNot_opInterp_of_lookup _ (hF ▸ dt_boolNot) _)
  by_cases h0 : qv = 0
  · subst h0
    rw [decide_eq_true rfl]
    exact Core.eval_eq_true _ (Core.eval_fvar_int _ hq) (Core.eval_intConst _ _ _)
  · rw [decide_eq_false h0]
    exact Core.eval_eq_false _ (Core.eval_fvar_int _ hq) (Core.eval_intConst _ _ _) rfl
      (fun h => h0 (Lambda.SemValue.ofInt_injective h))

/-- `r` holds an integer-typed value. -/
private abbrev TypedR (ρ : Env Core.Expression) : Prop :=
  ∃ u, ρ.store rId = some u ∧ HasVal.valueOfTy (P := Core.Expression) ρ.factory u intLTy

section Assertions

variable (fz : Core.Expression.Factory) (n : Int) (xs0 : Lambda.SemValue)

/-- The runtime factory is `fz`, `n` holds its value, and the fragment is the union
    of a list of `j` nodes from `ap` holding `ys`, the reversed part, and a list of `ak` nodes
    from `aq` holding `zs`, the part left; reversing `zs` onto `ys` reverses the data `xs0`. -/
private def Core1 (ap aq ak : Int) : HAssn Int := fun ρ H =>
  ρ.factory = fz ∧ ρ.store nId = some (intOf ρ.factory n) ∧ TypedR ρ ∧
  ∃ xsv : SL ρ.factory, ⟨ρ.factory.model.tcInterp, slS ρ.factory, xsv⟩ = xs0 ∧
  ∃ (j : Int) (mp mq : LMap ρ.factory) (ys zs : SL ρ.factory),
    j + ak = n ∧ 0 ≤ j ∧ (0 ≤ ak ∨ j = 0) ∧ Disj ρ.factory H mp mq ∧
    lsegL ρ.factory mp ap ys j = true ∧ lsegL ρ.factory mq aq zs ak = true ∧
    ∀ rs, revOntoL ρ.factory zs ys rs ak = true →
      revOntoL ρ.factory xsv (snilL ρ.factory) rs n = true

/-- `p`, `q` and `k` hold `pv`, `qv` and `kv`. -/
private abbrev PQK (pv qv kv : Int) (ρ : Env Core.Expression) : Prop :=
  ρ.store pId = some (intOf ρ.factory pv) ∧ ρ.store qId = some (intOf ρ.factory qv) ∧
    ρ.store kId = some (intOf ρ.factory kv)

/-- The loop's invariant: `Core1` at the values of `p`, `q` and `k`. -/
private def Inv : HAssn Int := fun ρ H => ∃ pv qv kv, Core1 fz n xs0 pv qv kv ρ H ∧ PQK pv qv kv ρ

/-- In the loop's body, with `p`, `q` and `k` holding `pv`, `qv` and `kv`: the first node of the
    part left, at `qv`, holds `MkNode(d, y)`, and `E` holds of `d` and `y`. -/
private def Opn (pv qv kv : Int) (E : Env Core.Expression → Strata.SmtStr → Int →
  Prop) : HAssn Int :=
  fun ρ H =>
  ρ.factory = fz ∧ ρ.store nId = some (intOf ρ.factory n) ∧ TypedR ρ ∧ PQK pv qv kv ρ ∧ qv ≠ 0 ∧
  0 < kv ∧
  ∃ xsv : SL ρ.factory, ⟨ρ.factory.model.tcInterp, slS ρ.factory, xsv⟩ = xs0 ∧
  ∃ (j : Int) (mp m₂ : LMap ρ.factory) (ys zs : SL ρ.factory) (d : Strata.SmtStr) (y : Int),
    j + kv = n ∧ 0 ≤ j ∧
    Disj3 ρ.factory H mp qv (nodeCell ρ.factory d y) m₂ ∧
    lsegL ρ.factory mp pv ys j = true ∧ lsegL ρ.factory m₂ y zs (kv - 1) = true ∧
    (∀ rs, revOntoL ρ.factory (sconsL ρ.factory d zs) ys rs kv = true →
      revOntoL ρ.factory xsv (snilL ρ.factory) rs n = true) ∧ E ρ d y

/-- After the store: the first node of the part left is the first of the reversed part, and
    `S` holds of its data `d` and its old next address `y`. -/
private def Stored (qv kv : Int) (S : Env Core.Expression → Strata.SmtStr → Int →
  Prop) : HAssn Int :=
  fun ρ H => 0 < kv ∧ ∃ d y, Core1 fz n xs0 qv y (kv - 1) ρ H ∧ S ρ d y

end Assertions

/-- `c` holds the cell `Some(Data(MkNode(d, y)))`. -/
private abbrev CHolds (ρ : Env Core.Expression) (d : Strata.SmtStr) (y : Int) : Prop :=
  ρ.store cId = some ⟨ρ.factory.model.tcInterp, ocS ρ.factory,
    nodeCell ρ.factory d y⟩

/-- The loop's measure: `k`. -/
private noncomputable abbrev Mk (ρ : Env Core.Expression) : Nat :=
  (intIn ρ.factory (ρ.store kId)).toNat

/-- An update of a variable other than `n` and `r` keeps `Core1`. -/
private theorem core1_keep {fz : Core.Expression.Factory} {xs0 : Lambda.SemValue} {n ap aq ak : Int}
    {ρ : Env Core.Expression} {H : Heap Int Lambda.SemValue} {σ' : Core.CoreStore}
    (hn : σ' nId = ρ.store nId) (hr : σ' rId = ρ.store rId)
    (hc : Core1 fz n xs0 ap aq ak ρ H) : Core1 fz n xs0 ap aq ak { ρ with store := σ' } H := by
  obtain ⟨hf, hnn, ⟨u, hu, hty⟩, xsv, hxs, rest⟩ := hc
  exact ⟨hf, hn.trans hnn, ⟨u, hr.trans hu, hty⟩, xsv, hxs, rest⟩

/-- The node of `c` evaluates to `MkNode(d, y)`, where `c` holds `Some(Data(MkNode(d, y)))`. -/
private theorem eval_nodeOfC {ρ : Env Core.Expression} (D : Destrs ρ.factory) {d : Strata.SmtStr}
    {y : Int} (hc : CHolds ρ d y) :
    Core.Expression.eval ρ.factory ρ.store nodeOfC =
      some ⟨ρ.factory.model.tcInterp, nodeS ρ.factory, mkNodeL ρ.factory d y⟩ :=
  Core.eval_app1_op "Cell..data" (a := cellNTy) (c := nodeTy) rfl rfl
    (Core.eval_app1_op "Option..val" (a := ocTy) (c := cellNTy) rfl rfl
      (Core.eval_fvar _ hc rfl) (D.val _)) (D.cdata _)

/-- The node written at `q` evaluates to `Some(Data(MkNode(d, pv)))`, where `c` holds
    `Some(Data(MkNode(d, y)))` and `p` holds `pv`. -/
private theorem eval_new {ρ : Env Core.Expression} (D : Destrs ρ.factory) {d : Strata.SmtStr}
    {y pv : Int} (hc : CHolds ρ d y) (hp : ρ.store pId = some (intOf ρ.factory pv)) :
    Core.Expression.eval ρ.factory ρ.store newE =
      some ⟨ρ.factory.model.tcInterp, ocS ρ.factory, nodeCell ρ.factory d pv⟩ :=
  Core.eval_app1_op "Some" rfl rfl (Core.eval_app1_op "Data" (a := nodeTy) (c := cellNTy) rfl rfl
    (Core.eval_app2_op "MkNode" (a := dataTy) (b := .int) (c := nodeTy) rfl rfl rfl
      (Core.eval_app1_op "Node..data" (a := nodeTy) (c := dataTy) rfl rfl
        (eval_nodeOfC D hc) (D.data d y))
      (Core.eval_fvar_int _ hp) rfl) rfl) rfl

/-- `Node..next(Cell..data(Option..val(c)))` evaluates to `y`, where `c` holds
    `Some(Data(MkNode(d, y)))`. -/
private theorem eval_next {ρ : Env Core.Expression} (D : Destrs ρ.factory) {d : Strata.SmtStr}
    {y : Int} (hc : CHolds ρ d y) :
    Core.Expression.eval ρ.factory ρ.store (nextE nodeOfC) = some (intOf ρ.factory y) :=
  Core.eval_app1_op "Node..next" (a := nodeTy) (c := .int) rfl rfl (eval_nodeOfC D hc)
    (D.next d y)

/-- **Entering the loop's body**: where the guard holds, the part left is not empty, and its
    first node is unfolded. -/
private theorem open_of {fz : Core.Expression.Factory} {xs0 : Lambda.SemValue}
    (hfz : fz.factory = dtF) {n : Int}
    {ρ : Env Core.Expression} {H : Heap Int Lambda.SemValue}
    (h : Inv fz n xs0 ρ H ∧ Core.Expression.eval ρ.factory ρ.store guardE =
      some (HasBool.ttVal ρ.factory)) :
    ∃ pv qv kv, Opn fz n xs0 pv qv kv (fun _ _ _ => True) ρ H ∧ Mk ρ = kv.toNat := by
  obtain ⟨⟨pv, qv, kv, ⟨hf, hn, hR, xsv, hxs, j, mp, mq, ys, zs, hjk, hj, -, hD, hp, hq, hrev⟩,
    hpv, hqv, hkv⟩, hg⟩ := h
  have hF : ρ.factory.factory = dtF := hf ▸ hfz
  have hq0 : qv ≠ 0 := by
    have := of_eval_tt (eval_guard hF hqv) hg
    simpa using this
  rcases lseg_cases (dt_bool_ops hF) (hF ▸ dt_intLe) (hF ▸ dt_intSub) (hF ▸ dt_mapSepConj)
    (dt_lseg hF) (dt_pointsTo hF) hq with
    ⟨-, h0, -⟩ | ⟨hk, -, d, zs', y, rfl, m₁, m₂, hs, h₁, ho, h₂⟩
  · exact absurd h0 hq0
  · refine ⟨pv, qv, kv, ⟨hf, hn, hR, ⟨hpv, hqv, hkv⟩, hq0, by omega, xsv, hxs, j, mp, m₂, ys,
      zs', d, y, hjk, hj, disj3_of (hF ▸ dt_mapSplit) hD hs h₁ (some_ne_none hF _) ho, hp, h₂, hrev,
      trivial⟩, ?_⟩
    show (intIn ρ.factory (ρ.store kId)).toNat = _
    rw [intIn_eq hkv]

/-- `c` holds a cell. -/
private abbrev CCell (ρ : Env Core.Expression) : Prop :=
  ∃ j, ρ.store cId = some ⟨ρ.factory.model.tcInterp, ocS ρ.factory, j⟩

/-- **The load** `var c : Option (Cell int Node); call MapHeap.Load(q, h, out c)`: `c` gets the
    first
    node of the part left. -/
private theorem load_step {fz : Core.Expression.Factory} {xs0 : Lambda.SemValue}
    (hfz : fz.factory = dtF)
    {n pv qv kv : Int} :
    SeparationTotal.Triple π testParams (HeapAt κ hId) dtF
      (Opn fz n xs0 pv qv kv (fun _ _ _ => True))
      loadPart (Opn fz n xs0 pv qv kv CHolds) := by
  refine SeparationTotal.Triple.seq π (ss₁ := [_]) (ss₂ := [_])
    (Q := Opn fz n xs0 pv qv kv fun ρ _ _ => CCell ρ) ?_ ?_ (by covered)
  · -- `var c : Option (Cell int Node)`.
    refine Triple.init_nondet π (by decide)
      (fun ρ _ _ => ⟨⟨ρ.factory.model.tcInterp, ocS ρ.factory, lnone ρ.factory⟩, rfl, rfl⟩) ?_
    rintro ρ H σ' u ⟨hf, hn, ⟨u', hu, hty'⟩, ⟨hpv, hqv, hkv⟩, hq0, hk, xsv, hxs, j, mp, m₂, ys,
      zs, d, y, hjk, hj, hD, hp, h₂, hrev, -⟩ ⟨_, hnew, hrest⟩ hty
    obtain ⟨cv, rfl⟩ := cell_of_valueOfTy hty
    exact ⟨hf, (keep hrest).trans hn, ⟨u', (keep hrest).trans hu, hty'⟩,
      ⟨(keep hrest).trans hpv, (keep hrest).trans hqv, (keep hrest).trans hkv⟩, hq0, hk, xsv,
      hxs, j, mp, m₂, ys, zs, d, y, hjk, hj, hD, hp, h₂, hrev, cv, hnew⟩
  · -- `call MapHeap.Load(q, h, out c)` reads the first node of the part left.
    refine SeparationTotal.Triple.of_local π (preludeProcs.load_call_local (x := cId) rfl
      (by simp [cId, hId]) rfl (fun ρ H hP => ?_) (fun ρ H hP => ?_) ?_)
    · obtain ⟨hf, -, -, ⟨-, hqv, -⟩, -, -, _, -, _, _, _, _, _, _, _, -, -, hD, -⟩ := hP
      have hF : ρ.factory.factory = dtF := hf ▸ hfz
      refine ⟨qv, hqv, ?_⟩
      rw [hD.2.2.1, cell_some (some_ne_none hF _)]
      simp
    · obtain ⟨-, -, -, -, -, -, _, -, _, _, _, _, _, _, _, -, -, -, -, -, -, hc⟩ := hP
      exact hc
    · rintro ρ H a c σ' ⟨hf, hn, ⟨u, hu, hty⟩, ⟨hpv, hqv, hkv⟩, hq0, hk, xsv, hxs, j, mp, m₂, ys,
        zs, d, y, hjk, hj, hD, hp, h₂, hrev, -⟩ ha hHa ⟨_, hnew, hrest⟩
      have hF : ρ.factory.factory = dtF := hf ▸ hfz
      obtain rfl := Lambda.SemValue.ofInt_injective (Option.some.inj (ha.symm.trans hqv))
      rw [hD.2.2.1, cell_some (some_ne_none hF _)] at hHa
      obtain rfl := Option.some.inj hHa
      exact ⟨hf, (keep hrest).trans hn, ⟨u, (keep hrest).trans hu, hty⟩,
        ⟨(keep hrest).trans hpv, (keep hrest).trans hqv,
        (keep hrest).trans hkv⟩, hq0, hk, xsv, hxs, j, mp, m₂, ys, zs, d, y,
        hjk, hj, hD, hp, h₂, hrev, hnew⟩

/-- `w` holds a cell. -/
private abbrev WCell (ρ : Env Core.Expression) : Prop :=
  ∃ j, ρ.store wId = some ⟨ρ.factory.model.tcInterp, ocS ρ.factory, j⟩

/-- `w` holds the cell `Some(Data(MkNode(d, pv)))`. -/
private abbrev WHolds (pv : Int) (ρ : Env Core.Expression) (d : Strata.SmtStr) : Prop :=
  ρ.store wId = some ⟨ρ.factory.model.tcInterp, ocS ρ.factory, nodeCell ρ.factory d pv⟩

/-- **The store** `var w : Option (Cell int Node); w := Some(Data(MkNode(d, p)));
    call MapHeap.Store(q, w, inout h)`: the first node of the part left moves to the reversed part,
    pointing back at `p`. -/
private theorem store_step {fz : Core.Expression.Factory} {xs0 : Lambda.SemValue}
    (hfz : fz.factory = dtF)
    {n pv qv kv : Int} :
    SeparationTotal.Triple π testParams (HeapAt κ hId) dtF (Opn fz n xs0 pv qv kv CHolds) storePart
      (Stored fz n xs0 qv kv fun ρ d y => PQK pv qv kv ρ ∧ CHolds ρ d y) := by
  refine SeparationTotal.Triple.seq π (ss₁ := [_]) (ss₂ := [_, _])
    (Q := Opn fz n xs0 pv qv kv fun ρ d y => CHolds ρ d y ∧ WCell ρ) ?_
    (SeparationTotal.Triple.seq π (ss₁ := [_]) (ss₂ := [_])
      (Q := Opn fz n xs0 pv qv kv fun ρ d y => CHolds ρ d y ∧ WHolds pv ρ d) ?_ ?_ (by covered))
    (by covered)
  · -- `var w : Option (Cell int Node)`.
    refine Triple.init_nondet π (by decide)
      (fun ρ _ _ => ⟨⟨ρ.factory.model.tcInterp, ocS ρ.factory, lnone ρ.factory⟩, rfl, rfl⟩) ?_
    rintro ρ H σ' u ⟨hf, hn, ⟨u', hu, hty'⟩, ⟨hpv, hqv, hkv⟩, hq0, hk, xsv, hxs, j, mp, m₂, ys,
      zs, d, y, hjk, hj, hD, hp, h₂, hrev, hc⟩ ⟨_, hnew, hrest⟩ hty
    obtain ⟨cv, rfl⟩ := cell_of_valueOfTy hty
    exact ⟨hf, (keep hrest).trans hn, ⟨u', (keep hrest).trans hu, hty'⟩,
      ⟨(keep hrest).trans hpv, (keep hrest).trans hqv, (keep hrest).trans hkv⟩, hq0, hk, xsv,
      hxs, j, mp, m₂, ys, zs, d, y, hjk, hj, hD, hp, h₂, hrev,
      (keep hrest).trans hc, cv, hnew⟩
  · -- `w := Some(Data(MkNode(Node..data(Cell..data(Option..val(c))), p)))`.
    refine Triple.set π (by decide) (fun ρ H _ hP => ?_) ?_
    · obtain ⟨hf, -, -, ⟨hpv, -, -⟩, -, -, _, -, _, _, _, _, _, d, y, -, -, -, -, -, -, hc,
        _, hw⟩ := hP
      have hF : ρ.factory.factory = dtF := hf ▸ hfz
      exact ⟨_, eval_new (dt_destrs hF) hc hpv,
        Core.valueOfStoredTy_ground (V := ocTy) rfl hw _⟩
    · rintro ρ H σ' v _ ⟨hf, hn, ⟨u', hu, hty'⟩, ⟨hpv, hqv, hkv⟩, hq0, hk, xsv, hxs, j, mp, m₂,
        ys, zs, d, y, hjk, hj, hD, hp, h₂, hrev, hc, -⟩ hev ⟨_, hnew, hrest⟩
      have hF : ρ.factory.factory = dtF := hf ▸ hfz
      obtain rfl := Option.some.inj (hev.symm.trans (eval_new (dt_destrs hF) hc hpv))
      exact ⟨hf, (keep hrest).trans hn, ⟨u', (keep hrest).trans hu, hty'⟩,
        ⟨(keep hrest).trans hpv, (keep hrest).trans hqv, (keep hrest).trans hkv⟩, hq0, hk, xsv,
        hxs, j, mp, m₂, ys, zs, d, y, hjk, hj, hD, hp, h₂, hrev,
        (keep hrest).trans hc, hnew⟩
  · -- `call MapHeap.Store(q, w, inout h)` writes the new node at `q`.
    refine SeparationTotal.Triple.of_local π (preludeProcs.store_call_local rfl rfl
      (fun ρ H hP => ?_) (fun ρ H hP => ?_) ?_)
    · obtain ⟨hf, -, -, ⟨-, hqv, -⟩, -, -, _, -, _, _, _, _, _, _, _, -, -, hD, -⟩ := hP
      have hF : ρ.factory.factory = dtF := hf ▸ hfz
      refine ⟨qv, hqv, ?_⟩
      rw [hD.2.2.1, cell_some (some_ne_none hF _)]
      simp
    · obtain ⟨-, -, -, -, -, -, _, -, _, _, _, _, _, d, _, -, -, -, -, -, -, -, hw⟩ := hP
      exact ⟨_, hw⟩
    rintro ρ H a b σ' w ⟨hf, hn, ⟨u, hu, hty⟩, ⟨hpv, hqv, hkv⟩, hq0, hk, xsv, hxs, j, mp, m₂, ys,
      zs, d, y, hjk, hj, hD, hp, h₂, hrev, hc, hw⟩ ha hwb ⟨_, -, hrest⟩
    have hF : ρ.factory.factory = dtF := hf ▸ hfz
    have hops := dt_bool_ops hF
    obtain rfl := Lambda.SemValue.ofInt_injective (Option.some.inj (ha.symm.trans hqv))
    have hb := Option.some.inj (hwb.symm.trans hw)
    obtain rfl : b = nodeCell ρ.factory d pv :=
      eq_of_heq (Lambda.SemValue.mk.inj hb).2.2
    have hupd : ρ.factory.factory["update"]? = some Core.mapUpdateFunc.func :=
      hF ▸ dt_heapFactory.update
    have hconst : ρ.factory.factory["mapConst"]? = some Core.mapConstFunc.func := hF ▸ dt_mapConst
    have hseg : lsegL ρ.factory (Core.updateInterp ρ.factory.model (intS ρ.factory)
      (ocS ρ.factory) mp a
        (nodeCell ρ.factory d pv)) a (sconsL ρ.factory d ys) (j + 1) = true := by
      refine lseg_cons hops (hF ▸ dt_intLe) (hF ▸ dt_intSub) (hF ▸ dt_mapSepConj) (dt_lseg hF)
        (dt_pointsTo hF) (by omega) hq0
        (split_single hupd hconst (hF ▸ dt_mapSplit) hD.1 (some_ne_none hF _))
        ?_ (some_ne_none hF _) (fun k hk => ?_) (by rw [Int.add_sub_cancel]; exact hp)
      · rw [sel_single hupd hconst, ite_eq_left rfl]
      · rw [sel_single hupd hconst, ite_eq_right hk]
    refine ⟨hk, d, y, ⟨hf, (keep hrest).trans hn, ⟨u, (keep hrest).trans hu, hty⟩, xsv,
      hxs, j + 1, _, m₂,
      sconsL ρ.factory d ys, zs, by omega, by omega, .inl (by omega), disj_write hupd hD, hseg, h₂,
      fun rs hr => hrev rs (revOnto_cons hops (hF ▸ dt_intLe) (hF ▸ dt_intSub) (dt_revOnto hF)
        (by omega) hr)⟩, ⟨(keep hrest).trans hpv, (keep hrest).trans hqv, (keep hrest).trans hkv⟩,
      (keep hrest).trans hc⟩

/-- **The loop's body**, with `p`, `q` and `k` holding `pv`, `qv` and `kv`: it moves the first
    node of the part left to the reversed part, and decreases `k`. -/
private theorem body_step {fz : Core.Expression.Factory} {xs0 : Lambda.SemValue}
    (hfz : fz.factory = dtF)
    {n pv qv kv : Int} :
    SeparationTotal.Triple π testParams (HeapAt κ hId) dtF
      (Opn fz n xs0 pv qv kv (fun _ _ _ => True)) loopBody
      (fun ρ H => Inv fz n xs0 ρ H ∧ Mk ρ < kv.toNat) := by
  refine SeparationTotal.Triple.seq π (load_step hfz)
    (SeparationTotal.Triple.seq π (store_step hfz)
      (SeparationTotal.Triple.seq π
        (Q := Stored fz n xs0 qv kv fun ρ d y => PQK qv qv kv ρ ∧ CHolds ρ d y) ?_
        (SeparationTotal.Triple.seq π (Q := Stored fz n xs0 qv kv fun ρ _ y => PQK qv y kv ρ) ?_ ?_
          (by covered)) (by covered)) (by covered)) (by covered)
  · -- `p := q`.
    refine Triple.set π (by decide)
      (fun ρ H hf ⟨_, d, y, _, ⟨_, hqv, _⟩, _⟩ => ⟨_, Core.eval_fvar_int _ hqv,
        Core.valueOfStoredTy_int (by assumption) _⟩) ?_
    rintro ρ H σ' w hf ⟨hk, d, y, hC, ⟨hpv, hqv, hkv⟩, hc⟩ hev ⟨_, hnew, hrest⟩
    obtain rfl := Option.some.inj (hev.symm.trans (Core.eval_fvar_int _ hqv))
    exact ⟨hk, d, y, core1_keep (keep hrest) (keep hrest) hC,
      ⟨hnew, (keep hrest).trans hqv, (keep hrest).trans hkv⟩, (keep hrest).trans hc⟩
  · -- `q := Node..next(Option..val(c))`.
    refine Triple.set π (by decide)
      (fun ρ H hf ⟨_, d, y, ⟨hfz', _⟩, ⟨_, hqv, _⟩, hc⟩ =>
        ⟨_, eval_next (dt_destrs (hfz' ▸ hfz)) hc, Core.valueOfStoredTy_int hqv _⟩) ?_
    rintro ρ H σ' w hf ⟨hk, d, y, hC, ⟨hpv, hqv, hkv⟩, hc⟩ hev ⟨_, hnew, hrest⟩
    obtain rfl := Option.some.inj (hev.symm.trans (eval_next (dt_destrs (hC.1 ▸ hfz)) hc))
    exact ⟨hk, d, y, core1_keep (keep hrest) (keep hrest) hC,
      ⟨(keep hrest).trans hpv, hnew, (keep hrest).trans hkv⟩⟩
  · -- `k := int.sub(k, 1)`.
    refine Triple.set π (by decide)
      (fun ρ H hf ⟨_, d, y, _, ⟨_, _, hkv⟩⟩ =>
        ⟨_, Core.eval_intSub (hf ▸ dt_intSub) (Core.eval_fvar_int _ hkv) (Core.eval_intConst _ _ _),
          Core.valueOfStoredTy_int hkv _⟩) ?_
    rintro ρ H σ' w hf ⟨hk, d, y, hC, ⟨hpv, hqv, hkv⟩⟩ hev ⟨_, hnew, hrest⟩
    obtain rfl := Option.some.inj (hev.symm.trans
      (Core.eval_intSub (hf ▸ dt_intSub) (Core.eval_fvar_int _ hkv) (Core.eval_intConst _ _ _)))
    refine ⟨⟨qv, y, kv - 1, core1_keep (keep hrest) (keep hrest) hC,
      ⟨(keep hrest).trans hpv, (keep hrest).trans hqv, hnew⟩⟩, ?_⟩
    show (intIn ρ.factory (σ' kId)).toNat < _
    rw [intIn_eq hnew]
    omega

/-- **The loop**: it keeps the invariant, ending with `q` null. -/
private theorem loop_step {fz : Core.Expression.Factory} {xs0 : Lambda.SemValue}
    (hfz : fz.factory = dtF) {n : Int} :
    SeparationTotal.Triple π testParams (HeapAt κ hId) dtF (Inv fz n xs0) [loopS]
      (fun ρ H => Inv fz n xs0 ρ H ∧ Core.Expression.eval ρ.factory ρ.store guardE =
        some (HasBool.ffVal ρ.factory)) := by
  have hdef : Block.definedVars (P := Core.Expression) (C := Core.Command) loopBody true =
      [cId, wId] := by native_decide
  refine SeparationTotal.Triple.while_rule π Mk
    (fun ρ H hf ⟨_, qv, _, _, ⟨_, hqv, _⟩⟩ => Core.eval_tt_or_ff_of_ofBool (eval_guard hf hqv))
    (fun N => ?_) (by covered) ?_
  · refine SeparationTotal.Triple.consequence π
      (SeparationTotal.Triple.exists π
        (α := {x : ULift.{1} (Int × Int × Int) // x.down.2.2.toNat = N})
        (P := fun x => Opn fz n xs0 x.1.down.1 x.1.down.2.1 x.1.down.2.2 (fun _ _ _ => True))
        (Q := fun x ρ H => Inv fz n xs0 ρ H ∧ Mk ρ < x.1.down.2.2.toNat)
        fun x => body_step hfz) ?_ ?_
    · rintro ρ H ⟨h, hN⟩
      obtain ⟨pv, qv, kv, hO, hM⟩ := open_of hfz h
      exact ⟨⟨⟨(pv, qv, kv)⟩, hM ▸ hN⟩, hO⟩
    · rintro ρ H ⟨⟨x, hx⟩, hinv, hlt⟩
      exact ⟨hinv, hx ▸ hlt⟩
  · -- Leaving the body drops `c`, which neither the invariant nor the measure reads.
    rintro R N ρ ⟨⟨hf, H, ⟨mv, hh, hsel⟩, H₁, H₂, hd, hj, ⟨pv, qv, kv, hC, hpv, hqv, hkv⟩, hr⟩,
      hlt⟩
    have hkeep : ∀ z, z ≠ cId → z ≠ wId → dropVars (Block.definedVars (P := Core.Expression)
        (C := Core.Command) loopBody true) ρ.store z = ρ.store z := fun z hz hw => by
      rw [hdef]; simp [dropVars, hz, hw]
    refine ⟨⟨hf, H, ⟨mv, (hkeep _ (by decide) (by decide)).trans hh, hsel⟩, H₁, H₂, hd, hj,
      ⟨pv, qv, kv, core1_keep (hkeep _ (by decide) (by decide))
        (hkeep _ (by decide) (by decide)) hC,
        (hkeep _ (by decide) (by decide)).trans hpv, (hkeep _ (by decide) (by decide)).trans hqv,
        (hkeep _ (by decide) (by decide)).trans hkv⟩, hr⟩, ?_⟩
    show (intIn ρ.factory (dropVars (Block.definedVars (P := Core.Expression)
      (C := Core.Command) loopBody true) ρ.store kId)).toNat < N
    rw [hkeep _ (by decide) (by decide)]
    exact hlt

section Ends

variable (fz : Core.Expression.Factory) (n xv : Int) (xs0 : Lambda.SemValue)

/-- At entry: the runtime factory is `fz`, `n` and `x` hold their values, `r` an integer, and
    the fragment is held by a map that is a list of `n` nodes from `x` holding the data `xs0`. -/
private def Pre0 : HAssn Int := fun ρ H =>
  ρ.factory = fz ∧ ρ.store nId = some (intOf ρ.factory n) ∧
  ρ.store sxId = some (intOf ρ.factory xv) ∧ TypedR ρ ∧
  ∃ xsv : SL ρ.factory, ⟨ρ.factory.model.tcInterp, slS ρ.factory, xsv⟩ = xs0 ∧
  ∃ m : LMap ρ.factory, heapOf ρ.factory.model (intS ρ.factory) (ocS ρ.factory) (fun a => a)
    (lnone ρ.factory) m = H ∧
    lsegL ρ.factory m xv xsv n = true

/-- At exit: the runtime factory is `fz`, `n` holds its value, and the fragment is held by a
    map that is a list of `n` nodes from `r` holding the reverse `rs` of the data `xs0`. -/
private def Post0 : HAssn Int := fun ρ H =>
  ρ.factory = fz ∧ ρ.store nId = some (intOf ρ.factory n) ∧
  ∃ xsv : SL ρ.factory, ⟨ρ.factory.model.tcInterp, slS ρ.factory, xsv⟩ = xs0 ∧
  ∃ rv, ρ.store rId = some (intOf ρ.factory rv) ∧
  ∃ (m : LMap ρ.factory) (rs : SL ρ.factory),
    heapOf ρ.factory.model (intS ρ.factory) (ocS ρ.factory) (fun a => a) (lnone ρ.factory) m = H ∧
    revOntoL ρ.factory xsv (snilL ρ.factory) rs n = true ∧ lsegL ρ.factory m rv rs n = true

end Ends

/-- An update of a variable other than `n`, `x` and `r` keeps `Pre0`. -/
private theorem pre0_keep {fz : Core.Expression.Factory} {xs0 : Lambda.SemValue}
    {n xv : Int} {ρ : Env Core.Expression}
    {H : Heap Int Lambda.SemValue} {σ' : Core.CoreStore} {z : Core.Expression.Ident}
    (hrest : ∀ y, z ≠ y → σ' y = ρ.store y) (hb : Pre0 fz n xv xs0 ρ H)
    (hzn : z ≠ nId := by decide) (hzx : z ≠ sxId := by decide) (hzr : z ≠ rId := by decide) :
    Pre0 fz n xv xs0 { ρ with store := σ' } H := by
  obtain ⟨hf, hn, hx, ⟨u, hu, hty⟩, xsv, hxs, rest⟩ := hb
  exact ⟨hf, (hrest _ hzn).trans hn, (hrest _ hzx).trans hx, ⟨u, (hrest _ hzr).trans hu, hty⟩, xsv,
    hxs, rest⟩

/-- **Leaving the loop**: where `q` is null, the part left is empty, and `r := p` makes `r` the
    first node of the reversed list. -/
private theorem exit_step {fz : Core.Expression.Factory} {xs0 : Lambda.SemValue} {n : Int} :
    SeparationTotal.Triple π testParams (HeapAt κ hId) dtF
      (fun ρ H => Inv fz n xs0 ρ H ∧ Core.Expression.eval ρ.factory ρ.store guardE =
        some (HasBool.ffVal ρ.factory))
      [setR] (Post0 fz n xs0) := by
  refine Triple.set π (by decide)
    (fun ρ H hf ⟨⟨pv, _, _, ⟨_, _, ⟨u, hu, hty⟩, _⟩, hpv, _⟩, _⟩ =>
      ⟨_, Core.eval_fvar_int _ hpv, ⟨u, intLTy, hu, hty, ⟨rfl, rfl⟩⟩⟩) ?_
  rintro ρ H σ' w hf ⟨⟨pv, qv, kv, ⟨hfz', hn, -, xsv, hxs, j, mp, mq, ys, zs, hjk, hj, hj0, hD, hp,
    hq, hrev⟩, hpv, hqv, -⟩, hg⟩ hev ⟨_, hnew, hrest⟩
  obtain rfl := Option.some.inj (hev.symm.trans (Core.eval_fvar_int _ hpv))
  have hops := dt_bool_ops hf
  have hq0 : qv = 0 := by
    have := of_eval_ff (eval_guard hf hqv) hg
    simpa using this
  subst hq0
  rcases lseg_cases hops (hf ▸ dt_intLe) (hf ▸ dt_intSub) (hf ▸ dt_mapSepConj) (dt_lseg hf)
    (dt_pointsTo hf) hq
    with ⟨hk, -, rfl, hmq⟩ | ⟨-, h0, -⟩
  · refine ⟨hfz', (keep hrest).trans hn, xsv, hxs, pv, hnew, mp, ys,
      heap_of_disj hD hmq, hrev ys (revOnto_nil hops (hf ▸ dt_intLe) (dt_revOnto hf) hk), ?_⟩
    by_cases hk0 : kv = 0
    · subst hk0
      rw [show n = j by omega]
      exact hp
    · obtain rfl : j = 0 := by omega
      rcases lseg_cases hops (hf ▸ dt_intLe) (hf ▸ dt_intSub) (hf ▸ dt_mapSepConj) (dt_lseg hf)
        (dt_pointsTo hf) hp
        with ⟨-, rfl, rfl, hmp⟩ | ⟨h1, -⟩
      · exact lseg_nil hops (hf ▸ dt_intLe) (dt_lseg hf) (by omega) hmp
      · exact absurd (Int.le_refl 0) h1
  · exact absurd rfl h0

/-- **`Reverse` in separation logic**: from a fragment that is a list of `n` nodes from `x`
    holding `xs0`, the body of `Reverse` terminates with valid assertions, ending with a fragment
    that is a list of `n` nodes from `r` holding the reverse of `xs0`. -/
theorem rev_sep {fz : Core.Expression.Factory} {xs0 : Lambda.SemValue} (hfz : fz.factory = dtF)
    {n xv : Int} :
    SeparationTotal.Triple π testParams (HeapAt κ hId) dtF (Pre0 fz n xv xs0)
      (bodyOf revAST "Reverse") (Post0 fz n xs0) := by
  rw [rev_body_eq]
  refine SeparationTotal.Triple.seq π (Q := fun ρ H => Pre0 fz n xv xs0 ρ H ∧ Typed pId ρ) ?_
    (SeparationTotal.Triple.seq π
      (Q := fun ρ H => Pre0 fz n xv xs0 ρ H ∧ ρ.store pId = some (intOf ρ.factory 0)) ?_
    (SeparationTotal.Triple.seq π (Q := fun ρ H => (Pre0 fz n xv xs0 ρ H ∧
        ρ.store pId = some (intOf ρ.factory 0)) ∧ Typed qId ρ) ?_
    (SeparationTotal.Triple.seq π (Q := fun ρ H => Pre0 fz n xv xs0 ρ H ∧
        ρ.store pId = some (intOf ρ.factory 0) ∧ ρ.store qId = some (intOf ρ.factory xv)) ?_
    (SeparationTotal.Triple.seq π (Q := fun ρ H => (Pre0 fz n xv xs0 ρ H ∧
        ρ.store pId = some (intOf ρ.factory 0) ∧ ρ.store qId = some (intOf ρ.factory xv)) ∧
        Typed kId ρ) ?_
    (SeparationTotal.Triple.seq π (Q := Inv fz n xs0) ?_
    (SeparationTotal.Triple.seq π (loop_step hfz) exit_step (by covered))
      (by covered)) (by covered)) (by covered)) (by covered)) (by covered)) (by covered)
  · -- `var p : int`.
    refine Triple.init_nondet π (by decide)
      (fun ρ _ _ => Core.exists_valueOfTy_of_ground ρ.factory rfl) ?_
    rintro ρ H σ' u hb ⟨_, hnew, hrest⟩ hty
    exact ⟨pre0_keep hrest hb, u, hnew, hty⟩
  · -- `p := 0`.
    refine Triple.set π (by decide) (fun ρ H hf ⟨_, u, hu, hty⟩ =>
      ⟨_, Core.eval_intConst _ _ _, ⟨u, intLTy, hu, hty, ⟨rfl, rfl⟩⟩⟩) ?_
    rintro ρ H σ' w hf ⟨hb, _⟩ hev ⟨_, hnew, hrest⟩
    obtain rfl := Option.some.inj (hev.symm.trans (Core.eval_intConst _ _ _))
    exact ⟨pre0_keep hrest hb, hnew⟩
  · -- `var q : int`.
    refine Triple.init_nondet π (by decide)
      (fun ρ _ _ => Core.exists_valueOfTy_of_ground ρ.factory rfl) ?_
    rintro ρ H σ' u ⟨hb, hp⟩ ⟨_, hnew, hrest⟩ hty
    exact ⟨⟨pre0_keep hrest hb, (keep hrest).trans hp⟩, u, hnew, hty⟩
  · -- `q := x`.
    refine Triple.set π (by decide) (fun ρ H hf ⟨⟨⟨_, _, hx, _⟩, _⟩, u, hu, hty⟩ =>
      ⟨_, Core.eval_fvar_int _ hx, ⟨u, intLTy, hu, hty, ⟨rfl, rfl⟩⟩⟩) ?_
    rintro ρ H σ' w hf ⟨⟨hb, hp⟩, _⟩ hev ⟨_, hnew, hrest⟩
    obtain rfl := Option.some.inj (hev.symm.trans (Core.eval_fvar_int _ hb.2.2.1))
    exact ⟨pre0_keep hrest hb, (keep hrest).trans hp, hnew⟩
  · -- `var k : int`.
    refine Triple.init_nondet π (by decide)
      (fun ρ _ _ => Core.exists_valueOfTy_of_ground ρ.factory rfl) ?_
    rintro ρ H σ' u ⟨hb, hp, hq⟩ ⟨_, hnew, hrest⟩ hty
    exact ⟨⟨pre0_keep hrest hb, (keep hrest).trans hp, (keep hrest).trans hq⟩, u, hnew, hty⟩
  · -- `k := n`: the reversed part is empty, and the part left is the whole list.
    refine Triple.set π (by decide) (fun ρ H hf ⟨⟨⟨_, hn, _⟩, _⟩, u, hu, hty⟩ =>
      ⟨_, Core.eval_fvar_int _ hn, ⟨u, intLTy, hu, hty, ⟨rfl, rfl⟩⟩⟩) ?_
    rintro ρ H σ' w hf ⟨⟨⟨hfz', hn, hx, ⟨u, hu, hty⟩, xsv, hxs, m, hm, hseg⟩, hp, hq⟩, _⟩ hev
      ⟨_, hnew, hrest⟩
    obtain rfl := Option.some.inj (hev.symm.trans (Core.eval_fvar_int _ hn))
    have hops := dt_bool_ops hf
    have hconst : ρ.factory.factory["mapConst"]? = some Core.mapConstFunc.func := hf ▸ dt_mapConst
    refine ⟨0, xv, n, ⟨hfz', (keep hrest).trans hn, ⟨u, (keep hrest).trans hu, hty⟩, xsv,
      hxs, 0, _, m, snilL ρ.factory, xsv, by omega, Int.le_refl 0, .inr rfl,
      disj_init hconst hm, lseg_nil hops (hf ▸ dt_intLe) (dt_lseg hf) (Int.le_refl 0)
        (fun i => Core.select_mapConst (K := intS _) _ hconst _ i), hseg, fun _ h => h⟩,
      (keep hrest).trans hp, (keep hrest).trans hq, hnew⟩

/-! ## `Reverse` meets its contract on the fragment it owns -/

/-- `Reverse`'s procedure. -/
private abbrev revProc : Core.Procedure := procOf revAST "Reverse"

/-- `Reverse` is found by name. -/
private theorem rev_find : π "Reverse" = some revProc := by native_decide
/-- The translated body of `Reverse`, as a procedure body. -/
private theorem rev_proc_body : revProc.body = .structured revBody false := by native_decide
/-- `Reverse` has no type parameters. -/
private theorem rev_mono : revProc.header.typeArgs = [] := by native_decide
/-- `Reverse`'s body declares `p`, `q` and `k`. -/
private theorem rev_defined :
    Block.definedVars (P := Core.Expression) (C := Core.Command) revBody true =
      [pId, qId, kId] := by
  native_decide
/-- The requires clauses of `Reverse`'s `spec separation(h)`: `list`,
    `exists xs :: lseg(h, x, xs, n)`. -/
private abbrev revReqs : ListMap Core.CoreLabel Core.Procedure.Check :=
  revProc.spec.preconditions.map fun lc => (lc.1, { expr := listE, md := lc.2.md })
/-- The ensures clauses of `Reverse`'s `spec separation(h)`: `reversed`. -/
private abbrev revEns : ListMap Core.CoreLabel Core.Procedure.Check :=
  revProc.spec.postconditions.map fun lc => (lc.1, { expr := reversedE, md := lc.2.md })
/-- `Reverse`'s contract about the fragment of the heap it owns. -/
private abbrev revFrag : Core.Procedure.Spec :=
  Core.SeparationSpec.fragmentSpec Core.valueLoc "Reverse" revReqs revEns
/-- `Reverse`'s contract is the whole-heap contract of its `spec separation(h)`. -/
private theorem rev_spec : revProc.spec =
    Core.SeparationSpec.separationSpec Core.valueLoc "Reverse" hId .int ocTy lnoneE revReqs
      revEns := by
  native_decide
/-- The fragment contract of `Reverse` requires `listE`. -/
private theorem rev_has_pre : ∃ lc ∈ revFrag.preconditions.toList, lc.2.expr = listE := by
  native_decide
/-- The fragment contract of `Reverse` ensures `reversedE`. -/
private theorem rev_post_expr : ∀ lc ∈ revFrag.postconditions.toList, lc.2.expr = reversedE := by
  native_decide
/-- `Reverse`'s inputs. -/
private theorem rev_inputs :
    revProc.header.inputs.toList = [(sxId, .int), (nId, .int), (hId, lheapTy)] := by
  native_decide
/-- `Reverse`'s outputs. -/
private theorem rev_outputs : revProc.header.outputs.toList = [(hId, lheapTy), (rId, .int)] := by
  native_decide

/-- The ghost values of `Reverse`'s contract proof: `n`, `x`, the runtime factory, the map
    holding exactly the entry fragment, and the data of the list it is. -/
private structure RevGhost : Type 1 where
  /-- `n`'s value. -/
  n : Int
  /-- `x`'s value. -/
  xv : Int
  /-- The runtime factory. -/
  fz : Core.Expression.Factory
  /-- A map holding exactly the entry fragment. -/
  mI : LMap fz
  /-- The data of the list the entry fragment is. -/
  xs : SL fz

/-- The data of the list the entry fragment is, as a value. -/
private abbrev RevGhost.xsVal (g : RevGhost) : Lambda.SemValue :=
  ⟨g.fz.model.tcInterp, slS g.fz, g.xs⟩

/-- What the ghost values say of the entry fragment `H₀`: the runtime factory is over `dtF`,
    `mI` holds exactly `H₀`, and it is a list of `n` nodes from `x` holding `xs`. -/
private def RevGhost.OK (H₀ : Heap Int Lambda.SemValue) (g : RevGhost) : Prop :=
  g.fz.factory = dtF ∧ heapOf g.fz.model (intS g.fz) (ocS g.fz) (fun a => a) (lnone g.fz) g.mI = H₀
    ∧
    lsegL g.fz g.mI g.xv g.xs g.n = true

/-- **`Reverse` meets its contract on the fragment it owns**, under total correctness: from a
    fragment that is a list of `n` nodes from `x` holding some `xs`, every run of the body
    terminates with valid assertions, every call's precondition included, and ends with a
    fragment that is a list of `n` nodes from `r` holding some `rs` that
    `revOnto(xs, SNil(), rs, n)` says is the reverse of `xs`, whatever disjoint rest of the heap
    a frame describes (`Separation.Procedure.contractSepTripleTotal`). The body does not modify
    `x`, so the exit reads it as the entry does (`HoareTotal.keep_var`). -/
theorem rev_meets_sep_contract_total :
    Separation.Procedure.contractSepTripleTotal revAST testParams κ hId "Reverse"
      (fun _ => revFrag) := by
  refine ⟨revProc, rev_find,
    Core.Procedure.forall_instance_of_typeArgs_nil rev_mono ⟨by native_decide, ?_⟩⟩
  rw [rev_proc_body]
  intro H₀ R
  have hxh : sxId ≠ hId := by decide
  have hxo : sxId ≠ hOldId := by simp [sxId, hOldId, Core.CoreIdent.mkOld, Core.CoreIdent.oldStr]
  have hnh : nId ≠ hId := by decide
  have hno : nId ≠ hOldId := by simp [nId, hOldId, Core.CoreIdent.mkOld, Core.CoreIdent.oldStr]
  have hrh : rId ≠ hId := by decide
  have hro : rId ≠ hOldId := by simp [rId, hOldId, Core.CoreIdent.mkOld, Core.CoreIdent.oldStr]
  have hmod : sxId ∉ Block.modifiedVars
      [(Stmt.block "" revBody #[] : Core.Statement)] := by native_decide
  refine Core.Logic.HoareTotal.of_storeWF_pre π testParams ?_
  refine Core.Logic.HoareTotal.ghost π testParams (C := RevGhost.OK H₀)
    (P := fun g ρ => Holds (HeapAt κ hId) dtF (star (Pre0 g.fz g.n g.xv g.xsVal) (lift R)) ρ ∧
      ρ.store sxId = some (intOf g.fz g.xv))
    (Q := fun g ρ => Holds (HeapAt κ hId) dtF (star (Post0 g.fz g.n g.xsVal) (lift R)) ρ ∧
      ρ.store sxId = some (intOf g.fz g.xv))
    (fun g hg => Core.Logic.HoareTotal.keep_var π testParams ?_ hmod) ?_ ?_
  · -- For each ghost value, `rev_sep` under the frame; leaving the block drops `p`, `q`, `k`.
    refine Core.Logic.HoareTotal.block π testParams ?_ ?_
    · have h := rev_sep (n := g.n) (xv := g.xv) (xs0 := g.xsVal) hg.1 R
      rw [rev_body_eq] at h
      exact h
    · rintro ρ ⟨hf, H, ⟨mv, hh, hsel⟩, H₁, H₂, hd, hj, ⟨hfz, hn, xsv, hxs, rv, hr, rest⟩, hR⟩
      have hkeep : ∀ z, z ≠ pId → z ≠ qId → z ≠ kId → dropVars (Block.definedVars
          (P := Core.Expression) (C := Core.Command) revBody true) ρ.store z = ρ.store z :=
        fun z hp hq hk => by rw [rev_defined]; simp [dropVars, hp, hq, hk]
      exact ⟨hf, H, ⟨mv, (hkeep _ (by decide) (by decide) (by decide)).trans hh, hsel⟩, H₁, H₂, hd,
        hj, ⟨hfz, (hkeep _ (by decide) (by decide) (by decide)).trans hn, xsv, hxs, rv,
          (hkeep _ (by decide) (by decide) (by decide)).trans hr, rest⟩, hR⟩
  · -- The entry gives the ghost values: read `list` on the fragment.
    rintro ρ ⟨⟨hf, Hf, hH, H₁, H₂, hd, hj, ⟨⟨m, hmH, hpre, hfac, -, hin, hout, -⟩, rfl, -⟩, hR⟩,
      hwf⟩
    have hfac' : ρ.factory.factory = dtF := hfac
    obtain ⟨⟨l, c⟩, hmem, hce⟩ := rev_has_pre
    have hev : Core.Expression.eval ρ.factory (withHeapMaps κ hId ρ m m).store listE =
        some (HasBool.ttVal ρ.factory) := by
      rcases hpre l c hmem (someValuation _) with ⟨_, hex⟩ | ⟨hne, _⟩
      · rw [← hce]; exact hex
      · exact absurd hfac hne
    have hval : ∀ (x : Core.Expression.Ident) (ty : Lambda.LMonoTy) (s : Lambda.LSort),
        s.toMonoTy = ty → x ≠ hId → x ≠ hOldId →
        (∃ u, (withHeapMaps κ hId ρ m m).store x = some u ∧
          Core.Logic.Hoare.Procedure.valueHasType ty u) →
        ∃ y : Lambda.SortDenote ρ.factory.model.tcInterp s,
          ρ.store x = some ⟨ρ.factory.model.tcInterp, s, y⟩ :=
      fun x ty s hs h1 h2 ⟨u, hu, hty⟩ => by
        rw [withHeapMaps_other h1 h2] at hu
        exact val_of_typed hu (hwf x u hu) (hty.trans hs.symm)
    obtain ⟨xv, hx⟩ := hval sxId .int .int rfl hxh hxo (hin _ _ (by rw [rev_inputs]; simp))
    obtain ⟨n, hn⟩ := hval nId .int .int rfl hnh hno (hin _ _ (by rw [rev_inputs]; simp))
    obtain ⟨rv, hr⟩ := hval rId .int .int rfl hrh hro (hout _ _ (by rw [rev_outputs]; simp))
    obtain ⟨xsv, hseg⟩ := lseg_of_eval withHeapMaps_store_self
      ((withHeapMaps_other hxh hxo).trans hx) ((withHeapMaps_other hnh hno).trans hn) hev
    exact ⟨⟨n, xv, ρ.factory, m, xsv⟩, ⟨hfac', hmH, hseg⟩, ⟨hf, Hf, hH, H₁, H₂, hd, hj,
      ⟨rfl, hn, hx, ⟨_, hr, rfl, rfl⟩, xsv, rfl, m, hmH, hseg⟩, hR⟩, hx⟩
  · -- The final fragment is held by the map the reversed list is, the entry fragment by `mI`,
    -- and `reversed` holds of them.
    rintro ⟨n, xv, f, mI, xs⟩ ⟨σ, f⟩ ⟨hfz, hmI, hlI⟩
      ⟨⟨hf, Hf', hH', H₁, H₂, hd, hj, ⟨hb0, hn, xsv, hxs, rv, hr, m, rs, hm, hrev, hseg⟩, hR⟩,
        hx⟩
    simp only at hb0 hfz hmI hlI hf hn hxs hr hm hrev hseg hx
    subst hb0
    simp only [Lambda.SemValue.mk.injEq, heq_eq_eq, true_and] at hxs
    subst hxs
    refine ⟨hf, Hf', hH', H₁, H₂, hd, hj, ⟨m, mI, hm, hmI, ?_⟩, hR⟩
    intro label check hmem _ _
    refine .inl ⟨hf, ?_⟩
    change Core.Expression.eval f (withHeapMaps κ hId ⟨σ, f⟩ m mI).store check.expr =
      some (HasBool.ttVal f)
    rw [rev_post_expr _ hmem]
    exact eval_reversed (dt_bool_ops hf) withHeapMaps_store_self
      (withHeapMaps_store_old (by simp [hId, Core.CoreIdent.mkOld, Core.CoreIdent.oldStr]))
      ((withHeapMaps_other hxh hxo).trans hx) ((withHeapMaps_other hrh hro).trans hr)
      ((withHeapMaps_other hnh hno).trans hn) hlI hrev hseg

/-! ## `Reverse` meets its whole-heap contract -/

/-- `dtF` resolves `Bool.And` to Core's conjunction. -/
private theorem dt_boolAnd :
    dtF["Bool.And"]? = some (Lambda.boolAndFunc (T := Core.CoreLParams)).func :=
  Core.Program.factoryBeforeProcedure_getElem?_of_core _ _ Core.coreFactory_boolAnd

/-- The clauses of `Reverse`'s `spec separation(h)` read `h` and `old h` as heaps. -/
private theorem rev_clauses : SeparationClausesWF κ hId
    (Core.SeparationSpec.joinClauses "Reverse_requires_0" Core.valueLoc revReqs).2.expr
    (Core.SeparationSpec.joinClauses "Reverse_ensures_0" Core.valueLoc revEns).2.expr := by
  have hP : (Core.SeparationSpec.joinClauses "Reverse_requires_0" Core.valueLoc revReqs).2.expr =
      listE := by native_decide
  have hQ : (Core.SeparationSpec.joinClauses "Reverse_ensures_0" Core.valueLoc revEns).2.expr =
      reversedE := by native_decide
  rw [hP, hQ]
  refine ⟨by native_decide, ?_, ?_, ?_, ?_⟩
  · show (listE.freeVars.all fun p => p.1 != hId ||
      p.2 == some (Core.SeparationSpec.heapTy .int ocTy)) = true
    native_decide
  · show (listE.freeVars.all fun p => p.1 != Core.CoreIdent.mkOld hId.name) = true
    native_decide
  · show (reversedE.freeVars.all fun p => p.1 != hId ||
      p.2 == some (Core.SeparationSpec.heapTy .int ocTy)) = true
    native_decide
  · show (reversedE.freeVars.all fun p => p.1 != Core.CoreIdent.mkOld hId.name ||
      p.2 == some (Core.SeparationSpec.heapTy .int ocTy)) = true
    native_decide

/-- `Reverse`'s header and body fit its `spec separation(h)`. -/
private theorem rev_header : SeparationHeaderWF κ hId [] revProc where
  input := by rw [rev_inputs]; simp
  inout := by native_decide
  inputTy ty h := by
    rw [rev_inputs] at h
    simp only [sxId, nId, hId, List.mem_cons, Prod.mk.injEq, Lambda.Identifier.mk.injEq,
      String.reduceEq, and_true, false_and, true_and, List.not_mem_nil, or_false, false_or] at h
    subst h; rfl
  outputTy ty h := by
    rw [rev_outputs] at h
    simp only [hId, rId, List.mem_cons, Prod.mk.injEq, true_and, Lambda.Identifier.mk.injEq,
      String.reduceEq, and_true, false_and, List.not_mem_nil, or_self, or_false] at h
    subst h; rfl
  oldFresh := by unfold Core.Procedure.Header.oldNamesFresh; native_decide
  keepsOld bss b h := by
    rw [rev_proc_body] at h
    cases h
    native_decide
  keepsOldCFG _ _ h := by
    rw [rev_proc_body] at h
    cases h
  keepsPre bss b h := by
    rw [rev_proc_body] at h
    cases h
    native_decide
  keepsPreCFG _ _ h := by
    rw [rev_proc_body] at h
    cases h
  oldsInout := by simp
  keepsOlds _ _ _ := by simp
  keepsOldsCFG _ _ _ := by simp

/-- **`Reverse` meets its whole-heap contract**, under total correctness: from a heap that
    splits into a list of `n` nodes from `x` holding some `xs` and a rest, every run of the body
    terminates with valid assertions and ends with a heap that splits into a list of `n` nodes
    from `r` holding the reverse of `xs` and the same rest
    (`Hoare.Procedure.contractTripleTotal`). This is the contract a caller of `Reverse` uses; it
    follows from `rev_meets_sep_contract_total` by
    `Separation.Procedure.contractTripleTotal_of_contractSepTripleTotal`. -/
theorem rev_meets_contract_total :
    Core.Logic.Hoare.Procedure.contractTripleTotal revAST testParams "Reverse" :=
  Separation.Procedure.contractTripleTotal_of_contractSepTripleTotal (m := Core.valueLoc)
    (reqs := revReqs) (ens := revEns) dt_mapSepConj dt_mapSplit dt_boolAnd rev_clauses
    (fun proc₀ hfind => by
      rw [show revAST.findProcByString? "Reverse" = some revProc from rev_find] at hfind
      cases hfind
      exact Core.Procedure.forall_instance_of_typeArgs_nil rev_mono ⟨rev_spec, rev_header⟩)
    rev_meets_sep_contract_total

end Strata.SeparationListReverseTest
