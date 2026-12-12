/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import StrataTest.Languages.Core.Tests.Logic.HoareUtils
import Strata.Languages.Core.Logic.SeparationUnstructured
import Strata.Languages.Core.Logic.SeparationUsingMapHeapLogic
import Strata.Languages.Core.Logic.SeparationUsingMapHeapPrelude
import Strata.Languages.Core.Logic.SeparationUsingMapHeapPreludeProps
import Strata.Languages.Core.Logic.ContractToSeparationTriple
import Strata.Languages.Core.Logic.ContractToSeparationTripleProps
import Strata.Languages.Core.ProgramProps
import StrataTest.Languages.Core.Tests.Logic.SeparationUtils

open Imperative
open StrataDDM (Program)

namespace Strata.SeparationUnstructuredBSTTest

open HoareUtils
open Core.Logic
open Core.Logic.Separation hiding Triple LocalTriple
open Strata.Util (Heap PCM)
open Strata.SeparationUtils
open Core.Logic.SeparationUsingMapHeapPrelude (hId hOldId tvK tvT cellHeap cellTyAt heapTyAt ShapeMd
  AllocMd PreludeProcs PreludeAllocFree)

/-- The program, without the prelude it uses. -/
private def bstPgm : Program :=
#strata
program Core;

// What the program uses from the prelude, declared for the parser; `withPrelude` replaces
// these by the prelude's declarations, which are the same.
datatype Cell (K : Type, T : Type) { Addr(addr: K), Data(data: T) };
datatype Option (a : Type) { None(), Some(val: a) };

function pointsTo<K, T>(m : Map K (Option (Cell K T)), x : K, v : Option (Cell K T)) : bool;

datatype Node { MkNode(key: int, left: int, right: int) };

// h is exactly a binary search tree from x, of depth at most d, whose keys are those keys holds
// of: 0 is the empty tree, and another address holds a node whose subtrees, disjoint from it and
// from each other, hold the keys below and above the node's.
rec function bst(h : Map int (Option (Cell int Node)), x : int, keys : Map int bool, d : int) : bool
  decreases d
{
  if int.le(d, 0) then
    x == 0 && (forall z : int :: !(keys[z])) && (forall a : int :: h[a] == None())
  else if x == 0 then (forall z : int :: !(keys[z])) && (forall a : int :: h[a] == None())
  else (exists kx : int :: exists l : int :: exists r : int ::
    exists kl : Map int bool :: exists kr : Map int bool ::
      keys[kx] &&
      (forall z : int :: int.lt(z, kx) ==> keys[z] == kl[z]) &&
      (forall z : int :: int.lt(kx, z) ==> keys[z] == kr[z]) &&
      (forall z : int :: kl[z] ==> int.lt(z, kx)) &&
      (forall z : int :: kr[z] ==> int.lt(kx, z)) &&
      Map.sepConj(h,
        fun hx : Map int (Option (Cell int Node)) => pointsTo(hx, x, Some(Data(MkNode(kx, l, r)))),
        fun hs : Map int (Option (Cell int Node)) => Map.sepConj(hs,
          fun hl : Map int (Option (Cell int Node)) => bst(hl, l, kl, int.sub(d, 1)),
          fun hr : Map int (Option (Cell int Node)) => bst(hr, r, kr, int.sub(d, 1)), None()),
        None()))
};

// Search the binary search tree from root for the key k; found says whether it is there.
procedure Search(root : int, k : int, keys : Map int bool, d : int,
    inout h : Map int (Option (Cell int Node)), out found : bool)
spec separation(h) {
  requires [tree]: bst(h, root, keys, d);
  ensures [found]: found == keys[k];
  ensures [kept]: h == old(h);
}
cfg entry {
  entry: {
    var p : int;
    var c : Option (Cell int Node);
    p := root;
    found := false;
    goto loop;
  }
  loop: {
    branch (p != 0) goto body else goto done;
  }
  body: {
    assert [allocated]: h[p] != None();
    c := h[p];
    branch (Node..key(Cell..data(Option..val(c))) == k) goto hit else goto next;
  }
  next: {
    branch (int.lt(k, Node..key(Cell..data(Option..val(c))))) goto left else goto right;
  }
  left: {
    p := Node..left(Cell..data(Option..val(c)));
    goto loop;
  }
  right: {
    p := Node..right(Cell..data(Option..val(c)));
    goto loop;
  }
  hit: {
    found := true;
    return;
  }
  done: {
    return;
  }
};
#end

/-! # Searching a binary search tree, as a control-flow graph

The program uses the prelude (`Core.Logic.SeparationUsingMapHeapPrelude`): the heap is a
`Map int (Option (Cell int Node))`, a cell holding `None()` being unallocated, and a cell
`Some(Data(MkNode(k, l, r)))` holds a tree node with the key `k` and the addresses `l` and `r`
of its subtrees, `0` being the empty tree.

`Search(root, k, keys, d, h, found)` is written as a CFG (`cfg entry { ... }`): the block `loop`
tests whether the current address `p` is null, `body` asserts that the cell at `p` is allocated,
reads it and compares its key with `k`, and `next` moves `p` to the left or the right subtree,
from where `left` and `right` jump back to `loop`. Its `spec separation(h)` requires that the
fragment it owns is a binary search tree from `root` whose keys are those the key set `keys`
holds, of depth at most `d` (`bst`, a recursive function), and ensures `found == keys[k]` and
that the fragment is unchanged.

`search_meets_sep_contract` proves the fragment contract over the CFG
(`Separation.Procedure.contractSepTriple`, read through `Separation.TripleUnstructured` from each
entry environment), so every run's assertions hold, and `Search` reads only allocated cells.
`isBST_of_bst` reads `bst` as a binary search tree (`IsBST`). The proof is the block rule
(`Separation.TripleUnstructured.of_blocks`): each block gets a precondition (`I`), and each
block's commands lead from it to what its transfer owes, one command at a time
(`BlockTriple.cons`). The loop's invariant (`LoopP`) says that `p` is a subtree whose keys hold
`k` exactly when the whole tree's do. `search_meets_contract` reads off the whole-heap contract
(`Hoare.Procedure.contractTriple`) by the partial bridge
(`Separation.Procedure.contractTriple_of_contractSepTriple`).

`withPrelude` puts the prelude's procedures before `Search`; `preludeProcs` collects what the
results about them need, and `free_meets_contract` and `alloc_meets_contract` read off that the
prelude's `MapHeap.Free` and `MapHeap.Alloc` meet their total-correctness contracts in this
program.

Facts about the translated program use `native_decide`: the translation is `partial`, so the
kernel cannot reduce it.
-/

/-! ## The program -/

/-- `tr` with its condition's source locations erased. -/
private def eraseTransfer (tr : TransferCmd String Core.Expression) :
    TransferCmd String Core.Expression :=
  match tr with
  | .condGoto p lt lf md => .condGoto (Core.eraseLocs p) lt lf md
  | .nondetGoto lt lf md => .nondetGoto lt lf md
  | .finish md => .finish md

/-- `blk` with its expressions' source locations erased. -/
private def eraseBlk (blk : BasicBlock String Core.Command Core.Expression) :
    BasicBlock String Core.Command Core.Expression :=
  { blk with
      cmds := blk.cmds.map (Core.Command.mapExpr Core.eraseLocs),
      transfer := eraseTransfer blk.transfer }

/-- `p` with the source locations of the expressions of its CFG bodies erased, so that the
    CFG below compares with the program's structurally. -/
private def eraseCFGLocs (p : Core.Program) : Core.Program :=
  { p with decls := p.decls.map fun d => match d with
      | .proc proc md => match proc.body with
        | .cfg c b =>
          let c' : Core.DetCFG := { c with blocks := c.blocks.map fun q => (q.1, eraseBlk q.2) }
          .proc { proc with body := .cfg c' b } md
        | _ => d
      | other => other }

/-- `Search` after the prelude, type-checked. -/
private def bstAST : Core.Program :=
  match Core.typeCheck { Core.VerifyOptions.default with verbose := .quiet }
      (eraseProgLocs (SeparationUsingMapHeapPrelude.withPrelude
        (TransM.run Inhabited.default (translateProgram bstPgm)).fst)) with
  | .ok p => eraseCFGLocs p
  | .error _ => default

/-- `Search`'s procedures, by name. -/
private abbrev π : String → Option Core.Procedure := bstAST.findProcByString?

/-- The CFG of `Search`. -/
private def bstCFG : Core.DetCFG :=
  match (procOf bstAST "Search").body with
  | .cfg c _ => c
  | _ => default

/-- `root`. -/
private def rootId : Core.Expression.Ident := ⟨"root", ()⟩
/-- `found`. -/
private def foundId : Core.Expression.Ident := ⟨"found", ()⟩

/-- The heap of the program: the prelude's maps from integer addresses to
    `Option (Cell int Node)`, a cell holding `None()` being unallocated. -/
private noncomputable abbrev κ : HeapKind := nodeHeap

/-- A field of a node: `Node..key(e)`, `Node..left(e)` or `Node..right(e)`. -/
private abbrev fieldE (n : String) (e : Core.Expression.Expr) : Core.Expression.Expr :=
  .app Core.valueLoc (.op Core.valueLoc ⟨n, ()⟩ (some (.arrow nodeTy .int))) e

/-- `true`. -/
private abbrev ttE : Core.Expression.Expr := .const Core.valueLoc (.boolConst true)
/-- `false`. -/
private abbrev ffE : Core.Expression.Expr := .const Core.valueLoc (.boolConst false)
/-- `p != 0`. -/
private abbrev guardE : Core.Expression.Expr := notE (.eq Core.valueLoc (v pId) (ic 0))
/-- `h[p] != None()`. -/
private abbrev allocE : Core.Expression.Expr := allocEAt .int nodeTy (lmv hId) (v pId)
/-- `h[p]`. -/
private abbrev readE : Core.Expression.Expr := lselE (lmv hId) (v pId)
/-- `Node..key(Cell..data(Option..val(c))) == k`. -/
private abbrev hitE : Core.Expression.Expr :=
  .eq Core.valueLoc (fieldE "Node..key" nodeOfC) (v kId)
/-- `int.lt(k, Node..key(Cell..data(Option..val(c))))`. -/
private abbrev ltE : Core.Expression.Expr :=
  .app Core.valueLoc (.app Core.valueLoc Core.intLtOp (v kId)) (fieldE "Node..key" nodeOfC)

/-- The metadata of the `k`-th command of the block `l` of `Search`'s CFG. -/
private def cmdMd (l : String) (k : Nat) : MetaData Core.Expression :=
  match bstCFG.blocks.lookup l with
  | some b =>
    match b.cmds[k]? with
    | some (.cmd (.init _ _ _ md)) => md
    | some (.cmd (.set _ _ md)) => md
    | some (.cmd (.assert _ _ md)) => md
    | _ => #[]
  | none => #[]

/-- The metadata of the transfer of the block `l` of `Search`'s CFG. -/
private def trMd (l : String) : MetaData Core.Expression :=
  match bstCFG.blocks.lookup l with
  | some { transfer := .condGoto _ _ _ md, .. } => md
  | some { transfer := .finish md, .. } => md
  | _ => #[]

/-- The block `entry`. -/
private def entryB : BasicBlock String Core.Command Core.Expression :=
  { cmds := [.cmd (.init pId intLTy .nondet (cmdMd "entry" 0)),
      .cmd (.init cId (.forAll [] ocTy) .nondet (cmdMd "entry" 1)),
      .cmd (.set pId (.det (v rootId)) (cmdMd "entry" 2)),
      .cmd (.set foundId (.det ffE) (cmdMd "entry" 3))],
    transfer := .condGoto ttE "loop" "loop" (trMd "entry") }
/-- The block `loop`. -/
private def loopB : BasicBlock String Core.Command Core.Expression :=
  { cmds := [], transfer := .condGoto guardE "body" "done" (trMd "loop") }
/-- The block `body`. -/
private def bodyB : BasicBlock String Core.Command Core.Expression :=
  { cmds := [.cmd (.assert "allocated" allocE (cmdMd "body" 0)),
      .cmd (.set cId (.det readE) (cmdMd "body" 1))],
    transfer := .condGoto hitE "hit" "next" (trMd "body") }
/-- The block `next`. -/
private def nextB : BasicBlock String Core.Command Core.Expression :=
  { cmds := [], transfer := .condGoto ltE "left" "right" (trMd "next") }
/-- The block `left`. -/
private def leftB : BasicBlock String Core.Command Core.Expression :=
  { cmds := [.cmd (.set pId (.det (fieldE "Node..left" nodeOfC)) (cmdMd "left" 0))],
    transfer := .condGoto ttE "loop" "loop" (trMd "left") }
/-- The block `right`. -/
private def rightB : BasicBlock String Core.Command Core.Expression :=
  { cmds := [.cmd (.set pId (.det (fieldE "Node..right" nodeOfC)) (cmdMd "right" 0))],
    transfer := .condGoto ttE "loop" "loop" (trMd "right") }
/-- The block `hit`. -/
private def hitB : BasicBlock String Core.Command Core.Expression :=
  { cmds := [.cmd (.set foundId (.det ttE) (cmdMd "hit" 0))], transfer := .finish (trMd "hit") }
/-- The block `done`. -/
private def doneB : BasicBlock String Core.Command Core.Expression :=
  { cmds := [], transfer := .finish (trMd "done") }

/-- `Search`'s CFG, spelled out. -/
private def expectedCFG : Core.DetCFG :=
  { entry := "entry"
    blocks := [("entry", entryB), ("loop", loopB), ("body", bodyB), ("next", nextB),
      ("left", leftB), ("right", rightB), ("hit", hitB), ("done", doneB)] }

/-- The translated CFG of `Search` is `expectedCFG`. -/
private theorem bst_cfg_eq : bstCFG = expectedCFG := by native_decide

/-- The body of `Search` is its CFG. -/
private theorem search_body : (procOf bstAST "Search").body = .cfg bstCFG false := by
  native_decide

/-! ## The functions `Search` sees -/

/-- The functions `Search` sees: Core's and those of `Cell`, `Option` and `Node`. -/
private abbrev dtF : Lambda.Factory Core.CoreLParams := bstAST.factoryBeforeProcedure "Search"

/-- `dtF` resolves `Bool.Not` to Core's negation. -/
private theorem dt_boolNot :
    dtF["Bool.Not"]? = some (Lambda.boolNotFunc (T := Core.CoreLParams)).func :=
  Core.Program.factoryBeforeProcedure_getElem?_of_core _ _ Core.coreFactory_boolNot
/-- `dtF` resolves `Int.Lt` to Core's order. -/
private theorem dt_intLt : dtF["Int.Lt"]? = some (Lambda.intLtFunc (T := Core.CoreLParams)).func :=
  Core.Program.factoryBeforeProcedure_getElem?_of_core _ _ Core.coreFactory_intLt
/-- `dtF` has the functions a heap command needs. -/
private theorem dt_heapFactory : HeapFactory dtF :=
  heapFactory_before _ _

/-- `dtF` has `bst`, with the body `bstBodyE`. -/
private theorem dt_bst_shape :
    userFnShape dtF "bst" [(hId, lheapTy), (sxId, .int), (keysId, kmTy), (dId, .int)]
      bstBodyE = true := by native_decide

/-- The destructors of `dtF` take a node apart. -/
private structure Destrs (f : Core.Expression.Factory) : Prop where
  /-- `Option..val(Some(w)) = w`. -/
  val : ∀ w, valL f (someL f w) = w
  /-- `Cell..data(Data(w)) = w`. -/
  cdata : ∀ w, cdataL f (dataCL f w) = w
  /-- `Node..key(MkNode(k, l, r)) = k`. -/
  key : ∀ k l r, fieldL "Node..key" f (mkNode3L f k l r) = k
  /-- `Node..left(MkNode(k, l, r)) = l`. -/
  left : ∀ k l r, fieldL "Node..left" f (mkNode3L f k l r) = l
  /-- `Node..right(MkNode(k, l, r)) = r`. -/
  right : ∀ k l r, fieldL "Node..right" f (mkNode3L f k l r) = r

/-- The destructors of a runtime factory over `dtF` agree with their concrete evaluators. -/
private theorem dt_destrs {f : Core.Expression.Factory} (hF : f.factory = dtF) : Destrs f :=
  ⟨val_some (fn := (dtF["Option..val"]?).get!)
      (hF ▸ lookup_get! (F := dtF) (n := "Option..val") (by native_decide))
      (by native_decide) (by native_decide) (by native_decide),
    cdata_data (fn := (dtF["Cell..data"]?).get!)
      (hF ▸ lookup_get! (F := dtF) (n := "Cell..data") (by native_decide))
      (by native_decide) (by native_decide) (by native_decide),
    fieldZ_mkNode3 (fn := (dtF["Node..key"]?).get!)
      (hF ▸ lookup_get! (F := dtF) (n := "Node..key") (by native_decide))
      (by native_decide) (by native_decide) (by native_decide),
    fieldW_mkNode3 (fn := (dtF["Node..left"]?).get!)
      (hF ▸ lookup_get! (F := dtF) (n := "Node..left") (by native_decide))
      (by native_decide) (by native_decide) (by native_decide),
    fieldU_mkNode3 (fn := (dtF["Node..right"]?).get!)
      (hF ▸ lookup_get! (F := dtF) (n := "Node..right") (by native_decide))
      (by native_decide) (by native_decide) (by native_decide)⟩

/-! ## Binary search trees in a fragment -/

/-- **A binary search tree in the fragment `H`**: `IsBST f H a S` says that the address `a` is
    the root of a binary search tree whose keys are those `S` holds of, its nodes cells of `H`:
    `0` is the empty tree, and any other address holds a node `MkNode(k, l, r)` whose subtrees
    `l` and `r` are binary search trees with keys below and above `k`. -/
private inductive IsBST (f : Core.Expression.Factory) (H : Heap Int Lambda.SemValue) :
    Int → (Int → Prop) → Prop where
  /-- The empty tree. -/
  | leaf : IsBST f H 0 (fun _ => False)
  /-- A node with the key `k` and the subtrees `l` and `r`. -/
  | node {a k l r : Int} {L Rk : Int → Prop} : a ≠ 0 →
      H a = some ⟨f.model.tcInterp, ocS f, node3Cell f k l r⟩ →
      IsBST f H l L → IsBST f H r Rk → (∀ x, L x → x < k) → (∀ x, Rk x → k < x) →
      IsBST f H a (fun x => L x ∨ x = k ∨ Rk x)

/-- The empty tree has no key. -/
private theorem IsBST.zero {f : Core.Expression.Factory} {H : Heap Int Lambda.SemValue}
    {T : Int → Prop} (h : IsBST f H 0 T) (x : Int) : ¬ T x := by
  cases h with
  | leaf => exact id
  | node ha => exact absurd rfl ha

/-- A tree at an address other than `0` is a node. -/
private theorem IsBST.ne_zero {f : Core.Expression.Factory} {H : Heap Int Lambda.SemValue}
    {a : Int} {T : Int → Prop} (h : IsBST f H a T) (ha : a ≠ 0) :
    ∃ k l r L Rk, H a = some ⟨f.model.tcInterp, ocS f, node3Cell f k l r⟩ ∧ IsBST f H l L ∧
      IsBST f H r Rk ∧ (∀ x, L x → x < k) ∧ (∀ x, Rk x → k < x) ∧
      ∀ x, T x ↔ L x ∨ x = k ∨ Rk x := by
  cases h with
  | leaf => exact absurd rfl ha
  | node _ hH hl hr hL hR => exact ⟨_, _, _, _, _, hH, hl, hr, hL, hR, fun _ => Iff.rfl⟩

/-! ## Evaluating `Search`'s expressions -/

/-- The Boolean `b` under the runtime factory `f`. -/
private abbrev boolOf (f : Core.Expression.Factory) (b : Bool) : Core.Expression.Val :=
  Lambda.SemValue.ofBool f.model.tcInterp b

/-- `c` holds the cell `Some(Data(MkNode(k, l, r)))`. -/
private abbrev CHolds (ρ : Env Core.Expression) (k l r : Int) : Prop :=
  ρ.store cId = some ⟨ρ.factory.model.tcInterp, ocS ρ.factory, node3Cell ρ.factory k l r⟩

/-- The node of `c` evaluates to `MkNode(k, l, r)`, where `c` holds
    `Some(Data(MkNode(k, l, r)))`. -/
private theorem eval_nodeOfC {ρ : Env Core.Expression} (D : Destrs ρ.factory) {k l r : Int}
    (hc : CHolds ρ k l r) :
    Core.Expression.eval ρ.factory ρ.store nodeOfC =
      some ⟨ρ.factory.model.tcInterp, nodeS ρ.factory, mkNode3L ρ.factory k l r⟩ :=
  Core.eval_app1_op "Cell..data" (a := cellNTy) (c := nodeTy) rfl rfl
    (Core.eval_app1_op "Option..val" (a := ocTy) (c := cellNTy) rfl rfl
      (Core.eval_fvar _ hc rfl) (D.val _)) (D.cdata _)

/-- The key of `c`'s node evaluates to `k`. -/
private theorem eval_key {ρ : Env Core.Expression} (D : Destrs ρ.factory) {k l r : Int}
    (hc : CHolds ρ k l r) :
    Core.Expression.eval ρ.factory ρ.store (fieldE "Node..key" nodeOfC) =
      some (intOf ρ.factory k) :=
  Core.eval_app1_op "Node..key" (a := nodeTy) (c := .int) rfl rfl (eval_nodeOfC D hc)
    (D.key k l r)

/-- The left subtree of `c`'s node evaluates to `l`. -/
private theorem eval_left {ρ : Env Core.Expression} (D : Destrs ρ.factory) {k l r : Int}
    (hc : CHolds ρ k l r) :
    Core.Expression.eval ρ.factory ρ.store (fieldE "Node..left" nodeOfC) =
      some (intOf ρ.factory l) :=
  Core.eval_app1_op "Node..left" (a := nodeTy) (c := .int) rfl rfl (eval_nodeOfC D hc)
    (D.left k l r)

/-- The right subtree of `c`'s node evaluates to `r`. -/
private theorem eval_right {ρ : Env Core.Expression} (D : Destrs ρ.factory) {k l r : Int}
    (hc : CHolds ρ k l r) :
    Core.Expression.eval ρ.factory ρ.store (fieldE "Node..right" nodeOfC) =
      some (intOf ρ.factory r) :=
  Core.eval_app1_op "Node..right" (a := nodeTy) (c := .int) rfl rfl (eval_nodeOfC D hc)
    (D.right k l r)

/-- An equality of two integers evaluates to whether they are equal. -/
private theorem eval_eq_int {ρ : Env Core.Expression} {x y : Core.Expression.Expr} {a b : Int}
    (hx : Core.Expression.eval ρ.factory ρ.store x = some (intOf ρ.factory a))
    (hy : Core.Expression.eval ρ.factory ρ.store y = some (intOf ρ.factory b)) :
    Core.Expression.eval ρ.factory ρ.store (.eq Core.valueLoc x y) =
      some (boolOf ρ.factory (decide (a = b))) := by
  by_cases h : a = b
  · subst h
    rw [decide_eq_true rfl]
    exact Core.eval_eq_true _ hx hy
  · rw [decide_eq_false h]
    exact Core.eval_eq_false _ hx hy rfl (fun he => h (Lambda.SemValue.ofInt_injective he))

/-- The loop's guard evaluates to whether `p` is not null. -/
private theorem eval_guard {ρ : Env Core.Expression} (hF : ρ.factory.factory = dtF) {pv : Int}
    (hp : ρ.store pId = some (intOf ρ.factory pv)) :
    Core.Expression.eval ρ.factory ρ.store guardE =
      some (boolOf ρ.factory (!decide (pv = 0))) :=
  Core.eval_app1_op "Bool.Not" (c := .bool) rfl rfl
    (eval_eq_int (Core.eval_fvar_int _ hp) (Core.eval_intConst _ _ _))
    (Core.boolNot_opInterp_of_lookup _ (hF ▸ dt_boolNot) _)

/-! ## Reading `bst` as a binary search tree -/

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
/-- `dtF` resolves `Bool.And` to Core's conjunction. -/
private theorem dt_boolAnd :
    dtF["Bool.And"]? = some (Lambda.boolAndFunc (T := Core.CoreLParams)).func :=
  Core.Program.factoryBeforeProcedure_getElem?_of_core _ _ Core.coreFactory_boolAnd

/-- The Boolean connectives of a runtime factory over `dtF`. -/
private theorem dt_bool_ops {f : Core.Expression.Factory} (hF : f.factory = dtF) : BoolOps f :=
  boolOps_before hF

/-- `dtF` has `bst`, with the body `bstBodyE`. -/
private theorem dt_bst {f : Core.Expression.Factory} (hF : f.factory = dtF) :
    UserFn f "bst" [(hId, lheapTy), (sxId, .int), (keysId, kmTy), (dId, .int)] bstBodyE :=
  UserFn.of_shape hF dt_bst_shape

/-- `dtF` has the prelude's `pointsTo`. -/
private theorem dt_pointsTo_shape :
    userFnShape dtF "pointsTo" [(smId, heapTyAt tvK tvT), (sxId, tvK), (svId, cellTyAt tvK tvT)]
      pointsToBodyE = true := by native_decide

/-- `dtF` has the prelude's `pointsTo`, at every runtime factory over it. -/
private theorem dt_pointsTo {f : Core.Expression.Factory} (hF : f.factory = dtF) :
    UserFn f "pointsTo" [(smId, heapTyAt tvK tvT), (sxId, tvK), (svId, cellTyAt tvK tvT)]
      pointsToBodyE :=
  UserFn.of_shape hF dt_pointsTo_shape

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

/-- Where a part of a split allocates a cell, the whole map holds what the part holds. -/
private theorem sel_of_split {f : Core.Expression.Factory}
    (hsplit : f.factory["Map.split"]? = some Core.mapSplitFunc.func) {m m₁ m₂ : LMap f}
    (hs : lsplit f m m₁ m₂ = true) (i : Int) :
    (lsel f m₁ i ≠ lnone f → lsel f m i = lsel f m₁ i) ∧
      (lsel f m₂ i ≠ lnone f → lsel f m i = lsel f m₂ i) := by
  rcases Core.mapSplitCell_eq_true.mp ((Core.mapSplit_iff_cells f.model hsplit _ _ _ _ _ _).mp hs i)
    with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · exact ⟨fun hn => absurd h1 hn, fun _ => h2⟩
  · exact ⟨fun _ => h3, fun hn => absurd h2 hn⟩

/-- The heap of a map extends that of a map it agrees with wherever the latter allocates. -/
private theorem heapOf_extends {f : Core.Expression.Factory} {m m' : LMap f}
    (h : ∀ i, lsel f m' i ≠ lnone f → lsel f m i = lsel f m' i) :
    (heapOf f.model (intS f) (ocS f) (fun a => a) (lnone f) m).Extends (heapOf f.model (intS f)
      (ocS f) (fun a => a) (lnone f) m') := by
  intro k c hk
  unfold heapOf cellOf at hk ⊢
  split at hk
  · cases hk
  · next hne =>
    rw [show Core.selectInterp f.model (intS f) (ocS f) m k = Core.selectInterp f.model (intS f)
      (ocS f) m' k
      from h k hne]
    simp only [hne, ↓reduceIte]
    exact hk

/-- A binary search tree in a fragment is one in every heap extending it. -/
private theorem IsBST.mono {f : Core.Expression.Factory} {H H' : Heap Int Lambda.SemValue} {a : Int}
    {S : Int → Prop} (h : IsBST f H a S) (hext : H'.Extends H) : IsBST f H' a S := by
  induction h with
  | leaf => exact .leaf
  | node ha hH _ _ hL hR ihl ihr => exact .node ha (hext _ _ hH) ihl ihr hL hR

/-- **The keys of a binary search tree are determined by the heap and the root.** -/
private theorem IsBST.unique {f : Core.Expression.Factory} (D : Destrs f)
    {H : Heap Int Lambda.SemValue} {a : Int} {S S' : Int → Prop} (h : IsBST f H a S)
    (h' : IsBST f H a S') : ∀ z, S z ↔ S' z := by
  induction h generalizing S' with
  | leaf => exact fun z => ⟨False.elim, fun hz => absurd hz (h'.zero z)⟩
  | @node a k l r L Rk ha hH _ _ _ _ ihl ihr =>
    obtain ⟨k', l', r', L', R', hH', hl', hr', -, -, hT⟩ := h'.ne_zero ha
    have hc : node3Cell f k l r = node3Cell f k' l' r' :=
      eq_of_heq (Lambda.SemValue.mk.inj (Option.some.inj (hH.symm.trans hH'))).2.2
    have hk : k = k' := by
      have := congrArg (fun c => fieldL "Node..key" f (cdataL f (valL f c))) hc
      simpa only [D.val, D.cdata, D.key] using this
    have hl : l = l' := by
      have := congrArg (fun c => fieldL "Node..left" f (cdataL f (valL f c))) hc
      simpa only [D.val, D.cdata, D.left] using this
    have hr : r = r' := by
      have := congrArg (fun c => fieldL "Node..right" f (cdataL f (valL f c))) hc
      simpa only [D.val, D.cdata, D.right] using this
    subst hk hl hr
    intro z
    rw [hT z]
    show L z ∨ z = k ∨ Rk z ↔ L' z ∨ z = k ∨ R' z
    rw [ihl hl' z, ihr hr' z]

set_option maxHeartbeats 400000 in
-- Unfolding `bst` builds the denotation of its body.
/-- **`bst` is a binary search tree**: in every model of a factory over `dtF`, a heap that
    `bst` says is a binary search tree from `x` with the keys `km` is one (`IsBST`). -/
private theorem isBST_of_bst {f : Core.Expression.Factory} (hF : f.factory = dtF) :
    ∀ (n : Nat) {m : LMap f} {x : Int} {km : KM f} {d : Int}, d.toNat ≤ n →
      bstL f m x km d = true →
      IsBST f (heapOf f.model (intS f) (ocS f) (fun a => a) (lnone f) m) x
        (fun z => kselL f km z = true)
  | n, m, x, km, d, hn, h => by
    rcases bst_cases (dt_bool_ops hF) (hF ▸ dt_intLe) (hF ▸ dt_intLt) (hF ▸ dt_intSub)
      (hF ▸ dt_mapSepConj) (dt_bst hF) (dt_pointsTo hF) h with
      ⟨rfl, hk, -⟩ | ⟨hd, hx, kx, l, r, kl, kr, hkx, hbl, hbr, hkl, hkr, m₁, ms, hs, h1, -, ml, mr,
        hs2, hbstl, hbstr⟩
    · have hS : (fun z => kselL f km z = true) = fun _ => False :=
        funext fun z => propext ⟨fun hz => (by rw [hk z] at hz; cases hz), False.elim⟩
      rw [hS]
      exact .leaf
    · cases n with
      | zero => omega
      | succ n =>
        have hsplit := hF ▸ dt_mapSplit
        have ihl := isBST_of_bst hF n (by omega) hbstl
        have ihr := isBST_of_bst hF n (by omega) hbstr
        -- The subtrees lie in the heap: `ml` and `mr` in `ms`, and `ms` in `m`.
        have hml : ∀ i, lsel f ml i ≠ lnone f → lsel f m i = lsel f ml i := fun i hi => by
          rw [(sel_of_split hsplit hs i).2 (by rw [(sel_of_split hsplit hs2 i).1 hi]; exact hi),
            (sel_of_split hsplit hs2 i).1 hi]
        have hmr : ∀ i, lsel f mr i ≠ lnone f → lsel f m i = lsel f mr i := fun i hi => by
          rw [(sel_of_split hsplit hs i).2 (by rw [(sel_of_split hsplit hs2 i).2 hi]; exact hi),
            (sel_of_split hsplit hs2 i).2 hi]
        have hne : node3Cell f kx l r ≠ lnone f := some_ne_none hF _
        have hHx : heapOf f.model (intS f) (ocS f) (fun a => a) (lnone f) m x =
            some ⟨f.model.tcInterp, ocS f, node3Cell f kx l r⟩ := by
          have hmx : lsel f m x = node3Cell f kx l r :=
            ((sel_of_split hsplit hs x).1 (by rw [h1]; exact hne)).trans h1
          unfold heapOf cellOf
          rw [show Core.selectInterp f.model (intS f) (ocS f) m x = node3Cell f kx l r from hmx]
          simp [hne]
        have hS : (fun z => kselL f km z = true) =
            fun z => kselL f kl z = true ∨ z = kx ∨ kselL f kr z = true := by
          funext z
          refine propext ⟨fun hz => ?_, fun hz => ?_⟩
          · rcases Int.lt_trichotomy z kx with hlt | rfl | hgt
            · exact .inl ((hbl z hlt).symm.trans hz)
            · exact .inr (.inl rfl)
            · exact .inr (.inr ((hbr z hgt).symm.trans hz))
          · rcases hz with hz | rfl | hz
            · exact (hbl z (hkl z hz)).trans hz
            · exact hkx
            · exact (hbr z (hkr z hz)).trans hz
        rw [hS]
        exact .node hx hHx (ihl.mono (heapOf_extends hml)) (ihr.mono (heapOf_extends hmr)) hkl hkr

/-! ## `Search`'s contract -/

/-- `Search`'s procedure. -/
private abbrev searchProc : Core.Procedure := procOf bstAST "Search"
/-- `found`, annotated with its type. -/
private abbrev foundE : Core.Expression.Expr := .fvar Core.valueLoc foundId (some .bool)
/-- The fragment reading of `found`: `found == keys[k]`. -/
private abbrev foundEqE : Core.Expression.Expr :=
  .eq Core.valueLoc foundE (kselE (kv keysId) (v kId))
/-- The fragment reading of `kept`: `h == old(h)`. -/
private abbrev keptE : Core.Expression.Expr := .eq Core.valueLoc (lmv hId) (lmv hOldId)
/-- The requires clause of `Search`'s `spec separation(h)`: `tree`. -/
private abbrev searchReqs : ListMap Core.CoreLabel Core.Procedure.Check :=
  searchProc.spec.preconditions.map fun lc =>
    (lc.1, { expr := bstE (lmv hId) (v rootId) (kv keysId) (v dId), md := lc.2.md })
/-- The ensures clauses of `Search`'s `spec separation(h)`: `found` and `kept`. The elaborated
    contract keeps the label and metadata of the first only. -/
private abbrev searchEns : ListMap Core.CoreLabel Core.Procedure.Check :=
  searchProc.spec.postconditions.flatMap fun lc =>
    [(lc.1, { expr := foundEqE, md := lc.2.md }), ("kept", { expr := keptE })]
/-- `Search`'s contract about the fragment of the heap it owns. -/
private abbrev searchFrag : Core.Procedure.Spec :=
  Core.SeparationSpec.fragmentSpec Core.valueLoc "Search" searchReqs searchEns

/-- `Search`'s contract is the whole-heap contract of its `spec separation(h)`. -/
private theorem search_spec : searchProc.spec =
    Core.SeparationSpec.separationSpec Core.valueLoc "Search" hId .int ocTy lnoneE searchReqs
      searchEns := by
  native_decide

/-- The fragment contract of `Search` requires `tree`. -/
private theorem search_has_pre :
    ∃ lc ∈ searchFrag.preconditions.toList,
      lc.2.expr = bstE (lmv hId) (v rootId) (kv keysId) (v dId) := by
  native_decide

/-- The fragment contract of `Search` ensures `found` and `kept`. -/
private theorem search_post_expr :
    ∀ lc ∈ searchFrag.postconditions.toList, lc.2.expr = andE foundEqE keptE := by
  native_decide

/-! ## The blocks' preconditions -/

/-- `Search`'s procedure, with its fragment contract. -/
private abbrev searchFragProc : Core.Procedure := { searchProc with spec := searchFrag }

/-- **What `Search`'s fragment contract assumes**, from the entry environment `E` and the entry
    fragment `H₀` (`Separation.Procedure.contractSepTriple`). -/
private abbrev SearchP (E : Env Core.Expression) (H₀ : Heap Int Lambda.SemValue) : HAssn Int :=
  fun ρ H => (Core.Logic.Separation.Procedure.contractPreAt κ hId dtF searchFragProc ρ H ∧
    H = H₀ ∧ Core.Specification.AxiomsBeforeProcedureDecl "Search" bstAST ρ) ∧ ρ = E

/-- **What `Search`'s fragment contract promises**, on the final store projected onto the
    variables of the entry environment `E`. -/
private abbrev SearchQ (E : Env Core.Expression) (H₀ : Heap Int Lambda.SemValue) : HAssn Int :=
  fun ρ' => Core.Logic.Separation.Procedure.contractPostAt κ hId dtF searchFragProc H₀
    { ρ' with store := Imperative.projectStore E.store ρ'.store }

/-- What the entry environment `E` and the entry fragment `H₀` fix, of the keys `S`: the
    fragment is `H₀`, which a map of the runtime factory holds; the runtime factory and `keys`
    are those of `E`, whose `keys` holds a key set that `S` reads; and `E` binds `k` and
    `found`. -/
private def Entry (E : Env Core.Expression) (H₀ : Heap Int Lambda.SemValue) (S : Int → Prop) :
    HAssn Int := fun ρ H =>
  H = H₀ ∧ ρ.factory = E.factory ∧ ρ.store keysId = E.store keysId ∧ (E.store kId).isSome ∧
    (E.store foundId).isSome ∧
    (∃ m, heapOf E.factory.model (κ.keySort E.factory) (κ.sort E.factory) (κ.key E.factory)
      (κ.unalloc E.factory) m = H₀) ∧
    ∃ km : KM E.factory, E.store keysId = some ⟨E.factory.model.tcInterp, kmS E.factory, km⟩ ∧
      ∀ z, S z ↔ kselL E.factory km z = true

/-- What every block keeps: `root` and `k` hold `r` and `kk`, the fragment is a binary search
    tree from `r` with the keys `S`, and what the entry fixes (`Entry`). -/
private def Base (E : Env Core.Expression) (H₀ : Heap Int Lambda.SemValue) (r kk : Int)
    (S : Int → Prop) : HAssn Int := fun ρ H =>
  ρ.store rootId = some (intOf ρ.factory r) ∧ ρ.store kId = some (intOf ρ.factory kk) ∧
    IsBST ρ.factory H r S ∧ Entry E H₀ S ρ H

/-- **The entry block's precondition**: the fragment is a binary search tree from `root`. -/
private def SearchPre (E : Env Core.Expression) (H₀ : Heap Int Lambda.SemValue) : HAssn Int :=
  fun ρ H => ∃ r kk S, Base E H₀ r kk S ρ H

/-- **Before finishing**: the fragment is still the binary search tree from `root`, and `found`
    holds whether its keys hold `k`. -/
private def SearchPost (E : Env Core.Expression) (H₀ : Heap Int Lambda.SemValue) : HAssn Int :=
  fun ρ H => ∃ r kk S b, Base E H₀ r kk S ρ H ∧ ρ.store foundId = some (boolOf ρ.factory b) ∧
    (b = true ↔ S kk)

/-- **The loop's invariant**, with `C` of the address `pv` that `p` holds: `p` is a binary
    search tree whose keys hold `k` exactly when the whole tree's do, and `found` is false. -/
private def LoopP (E : Env Core.Expression) (H₀ : Heap Int Lambda.SemValue) (C : Int → Prop) :
    HAssn Int := fun ρ H =>
  ∃ r kk S pv T, Base E H₀ r kk S ρ H ∧ ρ.store pId = some (intOf ρ.factory pv) ∧
    IsBST ρ.factory H pv T ∧ (S kk ↔ T kk) ∧ ρ.store foundId = some (boolOf ρ.factory false) ∧
    C pv

/-- After the read: `c` holds a node `MkNode(k', l, r')` of the tree whose keys hold `k` exactly
    when the whole tree's do, with `C` of `k` and `k'`. -/
private def AtNode (E : Env Core.Expression) (H₀ : Heap Int Lambda.SemValue)
    (C : Int → Int → Prop) : HAssn Int := fun ρ H =>
  ∃ r kk S k' l r' L Rk, Base E H₀ r kk S ρ H ∧ CHolds ρ k' l r' ∧ IsBST ρ.factory H l L ∧
    IsBST ρ.factory H r' Rk ∧ (∀ x, L x → x < k') ∧ (∀ x, Rk x → k' < x) ∧
    (S kk ↔ L kk ∨ kk = k' ∨ Rk kk) ∧ ρ.store foundId = some (boolOf ρ.factory false) ∧ C kk k'

/-- Before moving to a subtree: `c` holds a node whose subtree `pick l r'` is a binary search
    tree whose keys hold `k` exactly when the whole tree's do. -/
private def Child (E : Env Core.Expression) (H₀ : Heap Int Lambda.SemValue)
    (pick : Int → Int → Int) : HAssn Int := fun ρ H =>
  ∃ r kk S k' l r' T, Base E H₀ r kk S ρ H ∧ CHolds ρ k' l r' ∧
    IsBST ρ.factory H (pick l r') T ∧ (S kk ↔ T kk) ∧
    ρ.store foundId = some (boolOf ρ.factory false)

/-- At a node with the key `k`. -/
private def Hit (E : Env Core.Expression) (H₀ : Heap Int Lambda.SemValue) : HAssn Int := fun ρ H =>
  ∃ r kk S, Base E H₀ r kk S ρ H ∧ S kk

/-- The precondition of each block of `Search`'s CFG. -/
private def I (E : Env Core.Expression) (H₀ : Heap Int Lambda.SemValue) : String → HAssn Int
  | "entry" => SearchPre E H₀
  | "loop" => LoopP E H₀ fun _ => True
  | "body" => LoopP E H₀ (· ≠ 0)
  | "next" => AtNode E H₀ fun kk k' => k' ≠ kk
  | "left" => Child E H₀ fun l _ => l
  | "right" => Child E H₀ fun _ r => r
  | "hit" => Hit E H₀
  | "done" => SearchPost E H₀
  | _ => fun _ _ => False

/-! ## The blocks -/

/-- An assertion holding with a fragment satisfying `A` and a frame `R` in `Search`'s heap. -/
private abbrev HoldsR (R : Heap Int Lambda.SemValue → Prop) (A : HAssn Int)
  (ρ : Env Core.Expression) :
    Prop :=
  Holds (HeapAt κ hId) dtF (Strata.Logic.Separation.star A (Strata.Logic.Separation.lift R)) ρ

/-- What a block's transfer owes, with the frame `R`: the contract's promise on finishing. -/
private abbrev TPost (E : Env Core.Expression) (H₀ : Heap Int Lambda.SemValue)
    (R : Heap Int Lambda.SemValue → Prop) :
    TransferCmd String Core.Expression → Env Core.Expression → Prop :=
  Imperative.TransferCmd.Post (fun l => HoldsR R (I E H₀ l)) (HoldsR R (SearchQ E H₀))

/-- A block obligation of `Search`. -/
private abbrev BT (R : Heap Int Lambda.SemValue → Prop) (A : HAssn Int) (cs : List Core.Command)
    (Q : Env Core.Expression → Prop) : Prop :=
  Imperative.Logic.Hoare.BlockTriple (Core.EvalCommandE π) (DenoteBasedInterp dtF) (HoldsR R A)
    cs Q

/-- A command obligation of `Search`. -/
private abbrev CT (R : Heap Int Lambda.SemValue → Prop) (A : HAssn Int) (c : Core.Command)
  (B : HAssn Int) :
    Prop :=
  Imperative.Logic.Hoare.CmdTriple (Core.EvalCommandE π) (DenoteBasedInterp dtF) (HoldsR R A) c
    (HoldsR R B)

/-- An update of `z` leaves every other variable alone. -/
private theorem keep {σ σ' : Core.CoreStore} {z w : Core.Expression.Ident}
    (hrest : ∀ y, z ≠ y → σ' y = σ y)
    (hne : z ≠ w := by first | decide | simp [hId, pId, cId, kId, rootId, foundId, keysId]) :
    σ' w = σ w :=
  hrest w hne

/-- **An assignment that leaves the heap alone**: `x := e`, for `x` other than `h`, from `A` to
    `B`, where `B` holds after it of every fragment of the heap of which `A` held before. -/
private theorem set_keep (R : Heap Int Lambda.SemValue → Prop) {A B : HAssn Int}
    {x : Core.Expression.Ident} {e : Core.Expression.Expr} {md : MetaData Core.Expression}
    (hx : x ≠ hId)
    (h : ∀ ρ H Hf w (σ' : Core.CoreStore), ρ.factory.factory = dtF → HeapAt κ hId ρ Hf →
      Hf.Extends H → A ρ H → Core.Expression.eval ρ.factory ρ.store e = some w →
      σ' x = some w → (∀ y, x ≠ y → σ' y = ρ.store y) → B { ρ with store := σ' } H) :
    CT R A (.cmd (.set x (.det e) md)) B :=
  Hoare.CmdTriple.set π x e md fun ρ σ' w hpre hev ⟨_, hnew, hrest⟩ =>
    Holds.star_of_heap_eq (hrest hId hx)
      (fun H Hf hHf hext hA => h ρ H Hf w σ' hpre.1 hHf hext hA hev hnew hrest) hpre

/-- **A declaration that leaves the heap alone**: `var x : ty`, for `x` other than `h`, from `A`
    to `B`, where `B` holds after it of every fragment of which `A` held before. -/
private theorem init_keep (R : Heap Int Lambda.SemValue → Prop) {A B : HAssn Int}
    {x : Core.Expression.Ident} {ty : Core.Expression.Ty} {md : MetaData Core.Expression}
    (hx : x ≠ hId)
    (h : ∀ ρ H (σ' : Core.CoreStore), A ρ H → (∀ y, x ≠ y → σ' y = ρ.store y) →
      B { ρ with store := σ' } H) :
    CT R A (.cmd (.init x ty .nondet md)) B :=
  Hoare.CmdTriple.init_nondet π x ty md fun ρ σ' _ hpre ⟨_, _, hrest⟩ _ =>
    Holds.star_of_heap_eq (hrest hId hx) (fun H _ _ _ hA => h ρ H σ' hA hrest) hpre

/-- **A transfer from `A`**: `B` holds of every fragment of the heap of which `A` holds. -/
private theorem holdsR_mono {R : Heap Int Lambda.SemValue → Prop} {A B : HAssn Int}
    {ρ : Env Core.Expression}
    (h : ρ.factory.factory = dtF → ∀ H Hf, HeapAt κ hId ρ Hf → Hf.Extends H → A ρ H → B ρ H)
    (hA : HoldsR R A ρ) : HoldsR R B ρ :=
  Holds.star_of_heap_eq (σ' := ρ.store) rfl (h hA.1) hA

/-- `Base` keeps across an update of `p`, `c` or `found`. -/
private theorem base_keep {E : Env Core.Expression} {H₀ : Heap Int Lambda.SemValue} {r kk : Int}
    {S : Int → Prop} {ρ : Env Core.Expression} {H : Heap Int Lambda.SemValue} {σ' : Core.CoreStore}
    {x : Core.Expression.Ident} (hx : x = pId ∨ x = cId ∨ x = foundId)
    (hrest : ∀ y, x ≠ y → σ' y = ρ.store y) (hb : Base E H₀ r kk S ρ H) :
    Base E H₀ r kk S { ρ with store := σ' } H := by
  obtain ⟨hr, hk, ht, hH, hf, hks, he⟩ := hb
  rcases hx with rfl | rfl | rfl <;>
    exact ⟨(keep hrest).trans hr, (keep hrest).trans hk, ht, hH, hf, (keep hrest).trans hks, he⟩

/-- `old h` is not `h`. -/
private theorem hOld_ne : Core.CoreIdent.mkOld hId.name ≠ hId := by
  simp [hId, Core.CoreIdent.mkOld, Core.CoreIdent.oldStr]

/-- `withHeapMaps` reads a variable other than `h` and `old h` off the environment. -/
private theorem withHeapMaps_other {ρ : Env Core.Expression}
    {m m₀ : Lambda.SortDenote ρ.factory.model.tcInterp (κ.keySort ρ.factory) →
      Lambda.SortDenote ρ.factory.model.tcInterp (κ.sort ρ.factory)}
    {x : Core.Expression.Ident} (hh : x ≠ hId := by decide)
    (ho : x ≠ hOldId := by
      simp [rootId, kId, dId, keysId, foundId, hOldId, Core.CoreIdent.mkOld,
        Core.CoreIdent.oldStr]) :
    (withHeapMaps κ hId ρ m m₀).store x = ρ.store x :=
  withHeapMaps_store_of_ne hh (by simpa [hOldId, hId] using ho)

/-- **The entry**: at a well-formed entry store, `tree` read on the fragment makes it a binary
    search tree from `root` with the keys that `keys` holds (`isBST_of_bst`). -/
private theorem search_entry (E : Env Core.Expression) (H₀ : Heap Int Lambda.SemValue)
    (ρ : Env Core.Expression) (H : Heap Int Lambda.SemValue)
    (hwf : Imperative.WellFormedStore ρ.store ρ.factory) (h : SearchP E H₀ ρ H) :
    SearchPre E H₀ ρ H := by
  obtain ⟨⟨⟨m, hmH, hpre, hfac, -, hin, hout, -⟩, rfl, -⟩, rfl⟩ := h
  have hfac' : ρ.factory.factory = dtF := hfac
  obtain ⟨⟨l, c⟩, hmem, hce⟩ := search_has_pre
  have hev : Core.Expression.eval ρ.factory (withHeapMaps κ hId ρ m m).store
      (bstE (lmv hId) (v rootId) (kv keysId) (v dId)) = some (HasBool.ttVal ρ.factory) := by
    rcases hpre l c hmem (someValuation _) with ⟨_, hex⟩ | ⟨hne, _⟩
    · rw [← hce]; exact hex
    · exact absurd hfac hne
  -- The inputs hold values of their types.
  have hval : ∀ x ty (s : Lambda.LSort), (x, ty) ∈ searchProc.header.inputs.toList →
      (withHeapMaps κ hId ρ m m).store x = ρ.store x → s.toMonoTy = ty →
      ∃ y : Lambda.SortDenote ρ.factory.model.tcInterp s,
        ρ.store x = some ⟨ρ.factory.model.tcInterp, s, y⟩ := fun x ty s hx hx' hs => by
    obtain ⟨w, hw, hty⟩ := hin x ty hx
    rw [hx'] at hw
    exact SeparationUsingMapHeapPrelude.val_of_typed hw (hwf x w hw) (hty.trans hs.symm)
  obtain ⟨r, hr⟩ := hval rootId .int .int (by native_decide) withHeapMaps_other rfl
  obtain ⟨kk, hk⟩ := hval kId .int .int (by native_decide) withHeapMaps_other rfl
  obtain ⟨dd, hd⟩ := hval dId .int .int (by native_decide) withHeapMaps_other rfl
  obtain ⟨km, hkm⟩ := hval keysId kmTy (kmS ρ.factory) (by native_decide) withHeapMaps_other rfl
  obtain ⟨wf, hwfd, -⟩ := hout foundId .bool (by native_decide)
  rw [withHeapMaps_other] at hwfd
  have hbst := bst_of_eval withHeapMaps_store_self ((withHeapMaps_other).trans hr)
    ((withHeapMaps_other).trans hkm) ((withHeapMaps_other).trans hd) hev
  refine ⟨r, kk, fun z => kselL ρ.factory km z = true, hr, hk, ?_, rfl, rfl, rfl,
    by rw [hk]; rfl, by rw [hwfd]; rfl, ⟨m, hmH⟩, km, hkm, fun _ => Iff.rfl⟩
  rw [← hmH]
  exact isBST_of_bst hfac' dd.toNat (by omega) hbst

/-- **The exit**: `found` holds whether the keys hold `k`, and the fragment is still `H₀`, so
    `Search`'s fragment contract holds on the store projected onto the entry's variables. -/
private theorem search_exit {E : Env Core.Expression} {H₀ : Heap Int Lambda.SemValue}
    {ρ : Env Core.Expression} {H : Heap Int Lambda.SemValue} (hF : ρ.factory.factory = dtF)
    (h : SearchPost E H₀ ρ H) : SearchQ E H₀ ρ H := by
  obtain ⟨σ, f⟩ := ρ
  obtain ⟨r, kk, S, b, ⟨-, hk, -, rfl, hf, hks, hkE, hfE, ⟨m, hm⟩, km, hkm, hS⟩, hfd, hb⟩ := h
  simp only at hf hk hks hfd hF
  subst hf
  obtain rfl : b = kselL E.factory km kk := Bool.eq_iff_iff.mpr (hb.trans (hS kk))
  have hproj : ∀ x, (E.store x).isSome → Imperative.projectStore E.store σ x = σ x :=
    fun x hx => by simp [Imperative.projectStore, hx]
  refine ⟨m, m, hm, hm, fun label check hmem _ _ => .inl ⟨hF, ?_⟩⟩
  change Core.Expression.eval E.factory
    (withHeapMaps κ hId ⟨Imperative.projectStore E.store σ, E.factory⟩ m m).store check.expr =
    some (HasBool.ttVal E.factory)
  rw [search_post_expr _ hmem]
  have hfd' : (withHeapMaps κ hId ⟨Imperative.projectStore E.store σ, E.factory⟩ m m).store
      foundId = some (boolOf E.factory (kselL E.factory km kk)) := by
    rw [withHeapMaps_other]
    show Imperative.projectStore E.store σ foundId = _
    rw [hproj _ hfE]
    exact hfd
  have hks' : (withHeapMaps κ hId ⟨Imperative.projectStore E.store σ, E.factory⟩ m m).store
      keysId = some ⟨E.factory.model.tcInterp, kmS E.factory, km⟩ := by
    rw [withHeapMaps_other]
    show Imperative.projectStore E.store σ keysId = _
    rw [hproj _ (by rw [hkm]; rfl), hks, hkm]
  have hk' : (withHeapMaps κ hId ⟨Imperative.projectStore E.store σ, E.factory⟩ m m).store
      kId = some (intOf E.factory kk) := by
    rw [withHeapMaps_other]
    show Imperative.projectStore E.store σ kId = _
    rw [hproj _ hkE]
    exact hk
  exact eval_and (dt_bool_ops hF)
    (Core.eval_eq_true _ (Core.eval_fvar _ hfd' rfl)
      (Core.eval_select (V := .bool) rfl rfl (Core.eval_fvar _ hks' rfl)
        (Core.eval_fvar_int _ hk')))
    (Core.eval_eq_true _ (Core.eval_fvar _ withHeapMaps_store_self rfl)
      (Core.eval_fvar _ (withHeapMaps_store_old hOld_ne) rfl))

/-- The block `entry`: `var p : int; var c : Option (Cell int Node); p := root; found := false`,
    then to `loop`. -/
private theorem entry_block (E : Env Core.Expression) (H₀ : Heap Int Lambda.SemValue)
    (R : Heap Int Lambda.SemValue → Prop) :
    BT R (SearchPre E H₀) entryB.cmds (TPost E H₀ R entryB.transfer) := by
  refine Imperative.Logic.Hoare.BlockTriple.cons (Mid := HoldsR R (SearchPre E H₀))
    (init_keep R (by decide) fun ρ H σ' ⟨r, kk, S, hb⟩ hrest =>
      ⟨r, kk, S, base_keep (by decide) hrest hb⟩) ?_
  refine Imperative.Logic.Hoare.BlockTriple.cons (Mid := HoldsR R (SearchPre E H₀))
    (init_keep R (by decide) fun ρ H σ' ⟨r, kk, S, hb⟩ hrest =>
      ⟨r, kk, S, base_keep (by decide) hrest hb⟩) ?_
  refine Imperative.Logic.Hoare.BlockTriple.cons
    (Mid := HoldsR R fun ρ H => ∃ r kk S, Base E H₀ r kk S ρ H ∧
      ρ.store pId = some (intOf ρ.factory r))
    (set_keep R (by decide) fun ρ H _ w σ' _ _ _ ⟨r, kk, S, hb⟩ hev hnew hrest => ?_) ?_
  · obtain rfl := Option.some.inj (hev.symm.trans (Core.eval_fvar_int _ hb.1))
    exact ⟨r, kk, S, base_keep (by decide) hrest hb, hnew⟩
  refine Imperative.Logic.Hoare.BlockTriple.cons (Mid := HoldsR R (LoopP E H₀ fun _ => True))
    (set_keep R (by decide) fun ρ H _ w σ' _ _ _ ⟨r, kk, S, hb, hp⟩ hev hnew hrest => ?_) ?_
  · obtain rfl := Option.some.inj (hev.symm.trans (Core.eval_boolConst _ _ false))
    exact ⟨r, kk, S, r, S, base_keep (by decide) hrest hb, (keep hrest).trans hp,
      hb.2.2.1, Iff.rfl, hnew, trivial⟩
  exact Imperative.Logic.Hoare.BlockTriple.nil fun ρ h => ⟨fun _ => h, fun _ => h⟩

/-- The block `loop`: to `body` when `p` is not null, else to `done`, where the subtree at `p`
    is empty, so `S` does not hold of `k`. -/
private theorem loop_block (E : Env Core.Expression) (H₀ : Heap Int Lambda.SemValue)
    (R : Heap Int Lambda.SemValue → Prop) :
    BT R (LoopP E H₀ fun _ => True) loopB.cmds (TPost E H₀ R loopB.transfer) := by
  refine Imperative.Logic.Hoare.BlockTriple.nil fun ρ h => ⟨fun hg => ?_, fun hg => ?_⟩
  · refine holdsR_mono (fun hF _ _ _ _ ⟨r, kk, S, pv, T, hb, hp, ht, hiff, hfd, _⟩ => ?_) h
    have h0 := of_eval_tt (eval_guard hF hp) hg
    exact ⟨r, kk, S, pv, T, hb, hp, ht, hiff, hfd, by simpa using h0⟩
  · refine holdsR_mono (fun hF _ _ _ _ ⟨r, kk, S, pv, T, hb, hp, ht, hiff, hfd, _⟩ => ?_) h
    have h0 := of_eval_ff (eval_guard hF hp) hg
    obtain rfl : pv = 0 := by simpa using h0
    exact ⟨r, kk, S, false, hb, hfd,
      ⟨fun h => absurd h (by decide), fun h => absurd (hiff.mp h) (ht.zero kk)⟩⟩

/-- The block `body`: `assert h[p] != None(); c := h[p]`, then to `hit` when the node's key is
    `k`, else to `next`. -/
private theorem body_block (E : Env Core.Expression) (H₀ : Heap Int Lambda.SemValue)
    (R : Heap Int Lambda.SemValue → Prop) :
    BT R (LoopP E H₀ (· ≠ 0)) bodyB.cmds (TPost E H₀ R bodyB.transfer) := by
  refine Imperative.Logic.Hoare.BlockTriple.cons (Mid := HoldsR R (LoopP E H₀ (· ≠ 0)))
    (Hoare.CmdTriple.assert π _ _ _ (fun _ h => h.1) fun ρ h => ?_) ?_
  · -- The cell at `p` is a node of the fragment, so the heap allocates it.
    obtain ⟨hf, Hf, ⟨mv, hmv, hsel⟩, H₁, H₂, hd, hj, ⟨_, _, _, pv, _, _, hp, ht, _, _, hne⟩, _⟩ :=
      h
    obtain ⟨_, _, _, _, _, hH, -⟩ := ht.ne_zero hne
    exact (eval_owned_cell (κ := κ) (m := Core.valueLoc) (e := v pId) dt_heapFactory hf hmv hsel
      (hj ▸ Strata.Util.Heap.extends_join hd) (Core.eval_fvar_int _ hp)
      (by rw [hH]; exact Option.some_ne_none _)).2.2
  refine Imperative.Logic.Hoare.BlockTriple.cons (Mid := HoldsR R (AtNode E H₀ fun _ _ => True))
    (set_keep R (by decide) fun ρ H Hf w σ' hF hHf hext hA hev hnew hrest => ?_) ?_
  · -- `c` reads the node at `p`.
    obtain ⟨r, kk, S, pv, T, hb, hp, ht, hiff, hfd, hne⟩ := hA
    obtain ⟨k', l, r', L, Rk, hH, hl, hr, hL, hR, hT⟩ := ht.ne_zero hne
    obtain ⟨mv, hmv, hsel⟩ := hHf
    have hrd := (eval_owned_cell (κ := κ) (m := Core.valueLoc) (e := v pId) dt_heapFactory hF hmv
      hsel hext (Core.eval_fvar_int _ hp) (by rw [hH]; exact Option.some_ne_none _)).1
    obtain rfl := Option.some.inj ((hev.symm.trans hrd).trans hH)
    exact ⟨r, kk, S, k', l, r', L, Rk, base_keep (by decide) hrest hb, hnew, hl, hr, hL,
      hR, hiff.trans (hT kk), (keep hrest).trans hfd, trivial⟩
  refine Imperative.Logic.Hoare.BlockTriple.nil fun ρ h => ⟨fun hg => ?_, fun hg => ?_⟩
  · refine holdsR_mono (fun hF _ _ _ _ ⟨r, kk, S, k', l, r', L, Rk, hb, hc, _, _, _, _, hiff, _,
      _⟩ => ?_) h
    have h0 := of_eval_tt (eval_eq_int (eval_key (dt_destrs hF) hc) (Core.eval_fvar_int _ hb.2.1))
      hg
    exact ⟨r, kk, S, hb, hiff.mpr (.inr (.inl (of_decide_eq_true h0).symm))⟩
  · refine holdsR_mono (fun hF _ _ _ _ ⟨r, kk, S, k', l, r', L, Rk, hb, hc, hl, hr, hL, hR, hiff,
      hfd, _⟩ => ?_) h
    have h0 := of_eval_ff (eval_eq_int (eval_key (dt_destrs hF) hc) (Core.eval_fvar_int _ hb.2.1))
      hg
    exact ⟨r, kk, S, k', l, r', L, Rk, hb, hc, hl, hr, hL, hR, hiff, hfd, of_decide_eq_false h0⟩

/-- The block `next`: to `left` when `k` is below the node's key, else to `right`. -/
private theorem next_block (E : Env Core.Expression) (H₀ : Heap Int Lambda.SemValue)
    (R : Heap Int Lambda.SemValue → Prop) :
    BT R (AtNode E H₀ fun kk k' => k' ≠ kk) nextB.cmds (TPost E H₀ R nextB.transfer) := by
  refine Imperative.Logic.Hoare.BlockTriple.nil fun ρ h => ⟨fun hg => ?_, fun hg => ?_⟩
  · refine holdsR_mono (fun hF _ _ _ _ ⟨r, kk, S, k', l, r', L, Rk, hb, hc, hl, _, _, hR, hiff,
      hfd, _⟩ => ?_) h
    have hlt := of_decide_eq_true (of_eval_tt (Core.eval_intLt (hF ▸ dt_intLt)
      (Core.eval_fvar_int _ hb.2.1) (eval_key (dt_destrs hF) hc)) hg)
    refine ⟨r, kk, S, k', l, r', L, hb, hc, hl, hiff.trans ⟨fun h => ?_, .inl⟩, hfd⟩
    rcases h with h | rfl | h
    · exact h
    · exact absurd hlt (Int.lt_irrefl _)
    · exact absurd (hR _ h) (Int.lt_asymm hlt)
  · refine holdsR_mono (fun hF _ _ _ _ ⟨r, kk, S, k', l, r', L, Rk, hb, hc, _, hr, hL, _, hiff,
      hfd, hne⟩ => ?_) h
    have hge := of_decide_eq_false (of_eval_ff (Core.eval_intLt (hF ▸ dt_intLt)
      (Core.eval_fvar_int _ hb.2.1) (eval_key (dt_destrs hF) hc)) hg)
    refine ⟨r, kk, S, k', l, r', Rk, hb, hc, hr, hiff.trans ⟨fun h => ?_, fun h => .inr (.inr h)⟩,
      hfd⟩
    rcases h with h | rfl | h
    · exact absurd (hL _ h) hge
    · exact absurd rfl hne
    · exact h

/-- The block `left` or `right`: `p` moves to the subtree `pick l r'` of `c`'s node, the field
    `n` of the node, then to `loop`. -/
private theorem child_block (E : Env Core.Expression) (H₀ : Heap Int Lambda.SemValue)
    (R : Heap Int Lambda.SemValue → Prop) (pick : Int → Int → Int)
    (n : String) {md : MetaData Core.Expression} {tmd : MetaData Core.Expression}
    (heval : ∀ {ρ : Env Core.Expression} {k l r : Int}, ρ.factory.factory = dtF →
      CHolds ρ k l r → Core.Expression.eval ρ.factory ρ.store (fieldE n nodeOfC) =
        some (intOf ρ.factory (pick l r))) :
    BT R (Child E H₀ pick) [.cmd (.set pId (.det (fieldE n nodeOfC)) md)]
      (TPost E H₀ R (.condGoto ttE "loop" "loop" tmd)) := by
  refine Imperative.Logic.Hoare.BlockTriple.cons (Mid := HoldsR R (LoopP E H₀ fun _ => True))
    (set_keep R (by decide) fun ρ H _ w σ' hF _ _ hA hev hnew hrest => ?_) ?_
  · obtain ⟨r, kk, S, k', l, r', T, hb, hc, ht, hiff, hfd⟩ := hA
    obtain rfl := Option.some.inj (hev.symm.trans (heval hF hc))
    exact ⟨r, kk, S, pick l r', T, base_keep (by decide) hrest hb, hnew, ht, hiff,
      (keep hrest).trans hfd, trivial⟩
  exact Imperative.Logic.Hoare.BlockTriple.nil fun ρ h => ⟨fun _ => h, fun _ => h⟩

/-- The block `hit`: `found := true`, then finish. -/
private theorem hit_block (E : Env Core.Expression) (H₀ : Heap Int Lambda.SemValue)
    (R : Heap Int Lambda.SemValue → Prop) :
    BT R (Hit E H₀) hitB.cmds (TPost E H₀ R hitB.transfer) := by
  refine Imperative.Logic.Hoare.BlockTriple.cons (Mid := HoldsR R (SearchPost E H₀))
    (set_keep R (by decide) fun ρ H _ w σ' _ _ _ ⟨r, kk, S, hb, hS⟩ hev hnew hrest => ?_) ?_
  · obtain rfl := Option.some.inj (hev.symm.trans (Core.eval_boolConst _ _ true))
    exact ⟨r, kk, S, true, base_keep (by decide) hrest hb, hnew, ⟨fun _ => hS, fun _ => rfl⟩⟩
  exact Imperative.Logic.Hoare.BlockTriple.nil fun _ h =>
    holdsR_mono (fun hF _ _ _ _ h => search_exit hF h) h

/-- The block `done`: finish. -/
private theorem done_block (E : Env Core.Expression) (H₀ : Heap Int Lambda.SemValue)
    (R : Heap Int Lambda.SemValue → Prop) :
    BT R (SearchPost E H₀) doneB.cmds (TPost E H₀ R doneB.transfer) :=
  Imperative.Logic.Hoare.BlockTriple.nil fun _ h =>
    holdsR_mono (fun hF _ _ _ _ h => search_exit hF h) h

/-! ## `Search` meets its contract -/

/-- **`Search` searches a binary search tree**, in separation logic over its CFG, from the entry
    environment `E` and the entry fragment `H₀`: from a fragment that `tree` describes, every
    run's assertions hold, so `Search` reads only cells of the tree, and every finished run
    ends with the same fragment and with `found == keys[k]`, read on the final store projected
    onto the variables of `E`. The proof is the block rule
    (`Separation.TripleUnstructured.of_blocks`). -/
private theorem search_sep (E : Env Core.Expression) (H₀ : Heap Int Lambda.SemValue) :
    Separation.TripleUnstructured π testParams (HeapAt κ hId) dtF (SearchP E H₀) bstCFG
      (SearchQ E H₀) := by
  rw [bst_cfg_eq]
  refine Separation.TripleUnstructured.of_blocks π (I E H₀) (search_entry E H₀)
    fun R l b hlk => ?_
  have hmem := List.mem_of_lookup_eq_some hlk
  simp only [expectedCFG, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact entry_block E H₀ R
  · exact loop_block E H₀ R
  · exact body_block E H₀ R
  · exact next_block E H₀ R
  · exact child_block E H₀ R (fun l _ => l) "Node..left" fun hF hc => eval_left (dt_destrs hF) hc
  · exact child_block E H₀ R (fun _ r => r) "Node..right" fun hF hc =>
      eval_right (dt_destrs hF) hc
  · exact hit_block E H₀ R
  · exact done_block E H₀ R

/-- `Search` is found by name. -/
private theorem search_find : π "Search" = some searchProc := by native_decide
/-- `Search` has no type parameters. -/
private theorem search_mono : searchProc.header.typeArgs = [] := by native_decide
/-- `Search`'s inputs. -/
private theorem search_inputs : searchProc.header.inputs.toList =
    [(rootId, .int), (kId, .int), (keysId, kmTy), (dId, .int), (hId, lheapTy)] := by
  native_decide
/-- `Search`'s outputs. -/
private theorem search_outputs : searchProc.header.outputs.toList =
    [(hId, lheapTy), (foundId, .bool)] := by
  native_decide

/-- **`Search` meets its contract on the fragment it owns**, under partial correctness
    (`Separation.Procedure.contractSepTriple`): from a fragment that `tree` describes, every run
    of its CFG has valid assertions, and every finished run ends with the same fragment and with
    `found == keys[k]`. -/
theorem search_meets_sep_contract :
    Separation.Procedure.contractSepTriple bstAST testParams κ hId "Search"
      (fun _ => searchFrag) := by
  refine ⟨searchProc, search_find,
    Core.Procedure.forall_instance_of_typeArgs_nil search_mono ⟨by native_decide, ?_⟩⟩
  rw [search_body]
  exact fun H₀ E => search_sep E H₀

/-- The clauses of `Search`'s `spec separation(h)` read `h` and `old h` as heaps. -/
private theorem search_clauses : SeparationClausesWF κ hId
    (Core.SeparationSpec.joinClauses "Search_requires_0" Core.valueLoc searchReqs).2.expr
    (Core.SeparationSpec.joinClauses "Search_ensures_0" Core.valueLoc searchEns).2.expr := by
  have hP : (Core.SeparationSpec.joinClauses "Search_requires_0" Core.valueLoc
      searchReqs).2.expr = bstE (lmv hId) (v rootId) (kv keysId) (v dId) := by native_decide
  have hQ : (Core.SeparationSpec.joinClauses "Search_ensures_0" Core.valueLoc
      searchEns).2.expr = andE foundEqE keptE := by native_decide
  rw [hP, hQ]
  refine ⟨by native_decide, ?_, ?_, ?_, ?_⟩
  · show ((bstE (lmv hId) (v rootId) (kv keysId) (v dId)).freeVars.all fun p => p.1 != hId ||
      p.2 == some (Core.SeparationSpec.heapTy .int ocTy)) = true
    native_decide
  · show ((bstE (lmv hId) (v rootId) (kv keysId) (v dId)).freeVars.all fun p =>
      p.1 != Core.CoreIdent.mkOld hId.name) = true
    native_decide
  · show ((andE foundEqE keptE).freeVars.all fun p => p.1 != hId ||
      p.2 == some (Core.SeparationSpec.heapTy .int ocTy)) = true
    native_decide
  · show ((andE foundEqE keptE).freeVars.all fun p => p.1 != Core.CoreIdent.mkOld hId.name ||
      p.2 == some (Core.SeparationSpec.heapTy .int ocTy)) = true
    native_decide

/-- `Search`'s header and body fit its `spec separation(h)`. -/
private theorem search_header : SeparationHeaderWF κ hId [] searchProc where
  input := by rw [search_inputs]; simp
  inout := by native_decide
  inputTy ty h := by
    rw [search_inputs] at h
    simp only [rootId, kId, keysId, dId, hId, List.mem_cons, Prod.mk.injEq,
      Lambda.Identifier.mk.injEq, String.reduceEq, false_and, true_and, List.not_mem_nil,
      or_false, false_or] at h
    subst h; rfl
  outputTy ty h := by
    rw [search_outputs] at h
    simp only [foundId, hId, List.mem_cons, Prod.mk.injEq, Lambda.Identifier.mk.injEq,
      String.reduceEq, false_and, true_and, List.not_mem_nil, or_false] at h
    subst h; rfl
  oldFresh := by unfold Core.Procedure.Header.oldNamesFresh; native_decide
  keepsOld _ _ h := by
    rw [search_body] at h
    cases h
  keepsOldCFG cfg b h := by
    rw [search_body] at h
    cases h
    native_decide
  keepsPre _ _ h := by
    rw [search_body] at h
    cases h
  keepsPreCFG cfg b h := by
    rw [search_body] at h
    cases h
    native_decide
  oldsInout := by simp
  keepsOlds _ _ _ := by simp
  keepsOldsCFG _ _ _ := by simp

/-- **`Search` meets its whole-heap contract**, under partial correctness
    (`Hoare.Procedure.contractTriple`): from a heap that splits into a binary search tree from
    `root` whose keys `keys` holds and a rest, every run of the CFG has valid assertions, and
    every finished run ends with the same heap and with `found == keys[k]`. It follows from
    `search_meets_sep_contract` by `Separation.Procedure.contractTriple_of_contractSepTriple`. -/
theorem search_meets_contract :
    Core.Logic.Hoare.Procedure.contractTriple bstAST testParams "Search" :=
  Separation.Procedure.contractTriple_of_contractSepTriple (m := Core.valueLoc)
    (reqs := searchReqs) (ens := searchEns) dt_mapSepConj dt_mapSplit dt_boolAnd search_clauses
    (fun proc₀ hfind => by
      rw [show bstAST.findProcByString? "Search" = some searchProc from search_find] at hfind
      cases hfind
      exact Core.Procedure.forall_instance_of_typeArgs_nil search_mono
        ⟨search_spec, search_header⟩)
    search_meets_sep_contract

/-! ## The prelude's procedures

`withPrelude` puts the prelude's procedures right before `Search`, so they see the functions
`Search` sees. -/

/-- The `i`-th precondition of the procedure `n`. -/
private def preOf (n : String) (i : Nat) : Core.Procedure.Check :=
  ((procOf bstAST n).spec.preconditions.toList[i]?.map (·.2)).getD default
/-- The `i`-th postcondition of the procedure `n`. -/
private def postOf (n : String) (i : Nat) : Core.Procedure.Check :=
  ((procOf bstAST n).spec.postconditions.toList[i]?.map (·.2)).getD default
/-- The metadata of the `i`-th statement of the procedure `n`. -/
private def stmtMdOf (n : String) (i : Nat) : MetaData Core.Expression :=
  match (bodyOf bstAST n)[i]? with
  | some (.cmd (.cmd (.set _ _ md))) => md
  | some (.cmd (.cmd (.assume _ _ md))) => md
  | _ => #[]
/-- The metadata of the procedure `n`, whose contract has one precondition and one
    postcondition and whose body is one statement. -/
private def shapeMdOf (n : String) : ShapeMd := ⟨preOf n 0, postOf n 0, stmtMdOf n 0⟩
/-- The metadata of `MapHeap.Alloc`. -/
private def allocMdOf : AllocMd :=
  ⟨preOf "MapHeap.Alloc" 0, preOf "MapHeap.Alloc" 1, postOf "MapHeap.Alloc" 0,
    postOf "MapHeap.Alloc" 1,
    stmtMdOf "MapHeap.Alloc" 0, stmtMdOf "MapHeap.Alloc" 1, stmtMdOf "MapHeap.Alloc" 2⟩

/-- A procedure such that only procedures are declared between it and `Search` sees the
    functions `Search` sees: a procedure adds no function. -/
private theorem factory_eq (name : String)
    (h : bstAST.declsBeforeProcedure "Search" = bstAST.declsBeforeProcedure name ++
      (bstAST.declsBeforeProcedure "Search").drop (bstAST.declsBeforeProcedure name).length)
    (hprocs : ((bstAST.declsBeforeProcedure "Search").drop
      (bstAST.declsBeforeProcedure name).length).all (·.kind == .proc)) :
    bstAST.factoryBeforeProcedure name = dtF := by
  show _ = bstAST.factoryBeforeProcedure "Search"
  unfold Core.Program.factoryBeforeProcedure
  rw [h, List.foldl_append, foldl_addToRuntimeFactory_procs _ _ hprocs]

/-- `Search`'s program holds the prelude's four procedures, which see `dtF`. -/
private def preludeProcs : PreludeAllocFree bstAST testParams dtF where
  loadMd := shapeMdOf "MapHeap.Load"
  storeMd := shapeMdOf "MapHeap.Store"
  freeMd := shapeMdOf "MapHeap.Free"
  allocMd := allocMdOf
  load_find := by native_decide
  store_find := by native_decide
  free_find := by native_decide
  alloc_find := by native_decide
  load_factory := factory_eq _ (by native_decide) (by native_decide)
  store_factory := factory_eq _ (by native_decide) (by native_decide)
  free_factory := factory_eq _ (by native_decide) (by native_decide)
  alloc_factory := factory_eq _ (by native_decide) (by native_decide)
  heapFactory := dt_heapFactory
  load_noAxioms := by native_decide
  store_noAxioms := by native_decide
  free_noAxioms := by native_decide
  alloc_noAxioms := by native_decide
  noPrefixIdents := rfl
  noPrefixBlockLabels := rfl
  declaredFuncs _ := rfl

/-- **The prelude's `MapHeap.Free` meets its total-correctness contract** in `Search`'s
    program: `h := h[a := None()]` runs and ends with `h == old(h)[a := None()]`. -/
theorem free_meets_contract :
    Hoare.Procedure.contractTripleTotal bstAST testParams "MapHeap.Free" :=
  preludeProcs.free_meets_contract_total

/-- **The prelude's `MapHeap.Alloc` meets its total-correctness contract** in `Search`'s
    program: `havoc a; assume h[a] == None(); h := h[a := v]` runs and ends with
    `old(h)[a] == None()` and `h == old(h)[a := v]`. -/
theorem alloc_meets_contract :
    Hoare.Procedure.contractTripleTotal bstAST testParams "MapHeap.Alloc" :=
  preludeProcs.alloc_meets_contract_total

end Strata.SeparationUnstructuredBSTTest
