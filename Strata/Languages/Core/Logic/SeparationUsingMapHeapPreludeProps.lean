/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Logic.SeparationUsingMapHeapLogic
public import Strata.Languages.Core.Logic.HoareCallAssign
public import Strata.Languages.Core.Logic.ContractToHoareTripleProps
public import Strata.Languages.Core.Logic.LangDefProps
public import Strata.Languages.Core.ProcedureProps
public import Strata.Languages.Core.Analysis.ProcedureCorrectnessProps
public import Strata.Languages.Core.InstWellFormedSemanticsEval
import Strata.Languages.Core.StatementSemanticsProps
import all Strata.DL.Lambda.LTy
import all Strata.DL.Lambda.LTyUnify
import all Strata.DL.Lambda.LExprWF
import all Strata.DL.Lambda.LExprType
import all Strata.DL.Imperative.Cmd
import all Strata.DL.Imperative.CmdCallFormals
import all Strata.DL.Imperative.InterpreterCall
import all Strata.DL.Imperative.Stmt
import all Strata.Languages.Core.Procedure
import all Strata.Languages.Core.Statement
import all Strata.Util.ListMap
import all Strata.DL.Lambda.Identifiers
import all Strata.Languages.Core.Identifiers
import Strata.DL.Imperative.InterpreterCallProps

/-! # The prelude's procedures: contracts and local actions

The procedures `MapHeap.Load<K, T>(a, h, out x)` and `MapHeap.Store<K, T>(a, v, inout h)` of
the prelude (`Core.Logic.SeparationUsingMapHeapPrelude`) read and write a cell of a heap
`h : Map K (Option (Cell K T))`, `MapHeap.Free<K, T>(a, inout h)` frees one, and
`MapHeap.Alloc<K, T>(v, out a, inout h)` picks an unallocated cell `a` and writes `v` there; it
requires that `h` has one (`hasFree`), since on a full heap it has no run whose `assume`
holds, after which every assertion would hold. Up to the type `K` of addresses, the type `D`
of cell data and the metadata of their clauses and statements (`ShapeMd`, `AllocMd`), they are
`loadShape K D`, `storeShape K D`, `freeShape K D` and `allocShape K D`.

`PreludeProcs p params factory` collects what the results need of a program `p` that holds the
prelude's `MapHeap.Load` and `MapHeap.Store` (for example a type-checked `withPrelude q`): its
procedures named `MapHeap.Load` and `MapHeap.Store` are the prelude's, both see the functions
`factory` (which has the functions a heap command needs, `HeapFactory`), no axiom precedes
them, and the gate parameters `params` reserve no prefix and declare every function.
`PreludeAllocFree p params factory` adds the same of `MapHeap.Free` and `MapHeap.Alloc`.

- `loadShape_meets_contract_total`, `storeShape_meets_contract_total`,
  `freeShape_meets_contract_total` and `allocShape_meets_contract_total`: the body of each
  shape meets its total-correctness contract, at all types `K` and `D`.
- `PreludeProcs.load_meets_contract_total`, `PreludeProcs.store_meets_contract_total`,
  `PreludeAllocFree.free_meets_contract_total` and `PreludeAllocFree.alloc_meets_contract_total`:
  the procedures meet their total-correctness contracts in `p`, at every type of addresses and
  of cell data.
- `PreludeProcs.load_call_local` and `PreludeProcs.store_call_local`: a call at the addresses of
  an `AddrKind` `α` and a ground type `D` of cell data is a local action
  (`SeparationTotal.LocalTriple`) on the heap `HeapAt (cellHeap α D hD) h`:
  from a fragment that allocates the cell, the call runs, its precondition holds, and it reads
  or writes only that cell. They apply `HoareTotal.Procedure.call_of_contract` to the callee's
  contract, with the facts about every run of the callee's body, a single assignment, from
  `Core.Logic.HoareCallAssign`.
-/

public section

namespace Core.Logic.SeparationUsingMapHeapPrelude

open Imperative Core.Logic.Separation

/-! ## Names, types and expressions -/

/-- The address formal `a` of `MapHeap.Load` and `MapHeap.Store`. -/
@[expose] def aId : Expression.Ident := ⟨"a", ()⟩
/-- The heap formal `h` of `MapHeap.Load` and `MapHeap.Store`. -/
@[expose] def hId : Expression.Ident := ⟨"h", ()⟩
/-- The `old` snapshot of `h`. -/
@[expose] def hOldId : Expression.Ident := CoreIdent.mkOld "h"
/-- The output `x` of `MapHeap.Load`. -/
@[expose] def xId : Expression.Ident := ⟨"x", ()⟩
/-- The value formal `v` of `MapHeap.Store`. -/
@[expose] def vId : Expression.Ident := ⟨"v", ()⟩

/-- The type parameter `K` of the prelude's functions and procedures, of addresses. -/
abbrev tvK : Lambda.LMonoTy := .ftvar "K"
/-- The type parameter `T` of the prelude's functions and procedures, of cell data. -/
abbrev tvT : Lambda.LMonoTy := .ftvar "T"
/-- The type of a cell's value with addresses of type `K` and data of type `D`,
    `Option (Cell K D)`. -/
abbrev cellTyAt (K D : Lambda.LMonoTy) : Lambda.LMonoTy :=
  .tcons "Option" [.tcons "Cell" [K, D]]
/-- The type of a heap with addresses of type `K` and data of type `D`,
    `Map K (Option (Cell K D))`. -/
abbrev heapTyAt (K D : Lambda.LMonoTy) : Lambda.LMonoTy := keyMapTy K (cellTyAt K D)

/-- `None()` at addresses of type `K` and data of type `D`. -/
abbrev noneEAt (K D : Lambda.LMonoTy) : Expression.Expr :=
  .op valueLoc ⟨"None", ()⟩ (some (cellTyAt K D))
/-- A variable holding an address of type `K`. -/
abbrev keyVarE (K : Lambda.LMonoTy) (x : Expression.Ident) : Expression.Expr :=
  .read valueLoc x (some K)
/-- A variable holding a heap with addresses of type `K` and data of type `D`. -/
abbrev mvAt (K D : Lambda.LMonoTy) (x : Expression.Ident) : Expression.Expr :=
  .read valueLoc x (some (heapTyAt K D))
/-- A variable holding a cell with addresses of type `K` and data of type `D`. -/
abbrev cvAt (K D : Lambda.LMonoTy) (x : Expression.Ident) : Expression.Expr :=
  .read valueLoc x (some (cellTyAt K D))
/-- `x[e]`, for a heap `x` with addresses of type `K` and data of type `D`. -/
abbrev rdAt (K D : Lambda.LMonoTy) (x : Expression.Ident) (e : Expression.Expr) :
    Expression.Expr :=
  .app valueLoc (.app valueLoc
    (.op valueLoc ⟨"select", ()⟩ (some (keySelectTy K (cellTyAt K D)))) (mvAt K D x)) e
/-- `x[e] != None()`, for a heap `x` with addresses of type `K` and data of type `D`. -/
abbrev alAt (K D : Lambda.LMonoTy) (x : Expression.Ident) (e : Expression.Expr) :
    Expression.Expr :=
  .app valueLoc (.op valueLoc ⟨"Bool.Not", ()⟩ (some (.arrow .bool .bool)))
    (.eq valueLoc (rdAt K D x e) (noneEAt K D))
/-- `x[e := w]`, for a heap `x` with addresses of type `K` and data of type `D`. -/
abbrev wrAt (K D : Lambda.LMonoTy) (x : Expression.Ident) (e w : Expression.Expr) :
    Expression.Expr :=
  .app valueLoc (.app valueLoc (.app valueLoc
    (.op valueLoc ⟨"update", ()⟩ (some (keyUpdateTy K (cellTyAt K D)))) (mvAt K D x)) e) w

/-- `Option (Cell K D)` is ground when `K` and `D` are. -/
theorem cellTyAt_isGround {K D : Lambda.LMonoTy} (hK : K.IsGround) (hD : D.IsGround) :
    (cellTyAt K D).IsGround := by
  unfold Lambda.LMonoTy.IsGround at hK hD ⊢
  simp only [Lambda.LMonoTy.substTyVars, Lambda.LMonoTy.substTyVars.map, Lambda.LSort.toMonoTy,
    Lambda.LSort.toMonoTy.map, hK, hD]

/-- `Map K (Option (Cell K D))` is ground when `K` and `D` are. -/
theorem heapTyAt_isGround {K D : Lambda.LMonoTy} (hK : K.IsGround) (hD : D.IsGround) :
    (heapTyAt K D).IsGround :=
  keyMapTy_isGround hK (cellTyAt_isGround hK hD)

/-- The heap of the prelude at addresses of the kind `α` and a ground type `D` of cell data:
    maps from addresses to `Option (Cell α.K D)`, a cell holding `None()` being
    unallocated. -/
noncomputable abbrev cellHeap (α : AddrKind) (D : Lambda.LMonoTy) (hD : D.IsGround) :
    HeapKind where
  toAddrKind := α
  V := cellTyAt α.K D
  ground := cellTyAt_isGround α.keyGround hD
  u := noneEAt α.K D
  unalloc f := f.model.opInterp "None" ((cellTyAt α.K D).substTyVars f.tyVarVal)
  eval_u _ σ := eval_op "None" (cellTyAt_isGround α.keyGround hD) σ

/-! ## The procedures -/

/-- The metadata of a procedure whose contract has one precondition and one postcondition and
    whose body is one statement: the two clauses (whose expressions `loadShape` and `storeShape`
    replace, and whose postcondition they make a checked one) and the statement's metadata. -/
structure ShapeMd where
  /-- The precondition. -/
  pre : Procedure.Check
  /-- The postcondition. -/
  post : Procedure.Check
  /-- The metadata of the body's statement. -/
  body : MetaData Expression

/-- The body of `MapHeap.Load` at addresses of type `K` and data of type `D`: `x := h[a]`. -/
abbrev loadBodyAt (K D : Lambda.LMonoTy) (md : ShapeMd) : Statements :=
  [Statement.set xId (rdAt K D hId (keyVarE K aId)) md.body]

/-- The body of `MapHeap.Store` at addresses of type `K` and data of type `D`: `h := h[a := v]`. -/
abbrev storeBodyAt (K D : Lambda.LMonoTy) (md : ShapeMd) : Statements :=
  [Statement.set hId (wrAt K D hId (keyVarE K aId) (cvAt K D vId)) md.body]

/-- `MapHeap.Load` at addresses of type `K` and data of type `D`. -/
@[expose] def loadShape (K D : Lambda.LMonoTy) (md : ShapeMd) : Procedure where
  header := { name := ⟨"MapHeap.Load", ()⟩, typeArgs := [],
              inputs := [(aId, K), (hId, heapTyAt K D)],
              outputs := [(xId, cellTyAt K D)] }
  spec := { preconditions := [("allocated", { md.pre with expr := alAt K D hId (keyVarE K aId) })],
            postconditions := [("read", { md.post with
              expr := .eq valueLoc (cvAt K D xId) (rdAt K D hId (keyVarE K aId)),
              attr := .Default })] }
  body := .structured (loadBodyAt K D md) false

/-- `MapHeap.Store` at addresses of type `K` and data of type `D`. -/
@[expose] def storeShape (K D : Lambda.LMonoTy) (md : ShapeMd) : Procedure where
  header := { name := ⟨"MapHeap.Store", ()⟩, typeArgs := [],
              inputs := [(aId, K), (vId, cellTyAt K D), (hId, heapTyAt K D)],
              outputs := [(hId, heapTyAt K D)] }
  spec := { preconditions := [("allocated", { md.pre with expr := alAt K D hId (keyVarE K aId) })],
            postconditions := [("written", { md.post with
              expr := .eq valueLoc (mvAt K D hId) (wrAt K D hOldId (keyVarE K aId) (cvAt K D vId)),
              attr := .Default })] }
  body := .structured (storeBodyAt K D md) false

/-- The body of `MapHeap.Free` at addresses of type `K` and data of type `D`: `h := h[a := None()]`.
    -/
abbrev freeBodyAt (K D : Lambda.LMonoTy) (md : ShapeMd) : Statements :=
  [Statement.set hId (wrAt K D hId (keyVarE K aId) (noneEAt K D)) md.body]

/-- `MapHeap.Free` at addresses of type `K` and data of type `D`. -/
@[expose] def freeShape (K D : Lambda.LMonoTy) (md : ShapeMd) : Procedure where
  header := { name := ⟨"MapHeap.Free", ()⟩, typeArgs := [],
              inputs := [(aId, K), (hId, heapTyAt K D)], outputs := [(hId, heapTyAt K D)] }
  spec := { preconditions := [("allocated", { md.pre with expr := alAt K D hId (keyVarE K aId) })],
            postconditions := [("freed", { md.post with
              expr := .eq valueLoc (mvAt K D hId) (wrAt K D hOldId (keyVarE K aId) (noneEAt K D)),
              attr := .Default })] }
  body := .structured (freeBodyAt K D md) false

/-- The metadata of `MapHeap.Alloc`: its precondition, its two postconditions (whose
    expressions `allocShape` replaces, and which it makes checked ones) and the metadata of the
    three statements of its body. -/
structure AllocMd where
  /-- The precondition `nonempty`. -/
  pre : Procedure.Check
  /-- The precondition `hasFree`. -/
  hasFree : Procedure.Check
  /-- The postcondition `fresh`. -/
  fresh : Procedure.Check
  /-- The postcondition `written`. -/
  written : Procedure.Check
  /-- The metadata of `havoc a`. -/
  havoc : MetaData Expression
  /-- The metadata of `assume [unallocated]: h[a] == None()`. -/
  assume : MetaData Expression
  /-- The metadata of `h := h[a := v]`. -/
  set : MetaData Expression

/-- `h[a] == None()`, for a heap `h` with addresses of type `K` and data of type `D`. -/
abbrev unallocAt (K D : Lambda.LMonoTy) (x : Expression.Ident) : Expression.Expr :=
  .eq valueLoc (rdAt K D x (keyVarE K aId)) (noneEAt K D)

/-- `exists k :: h[k] == None()`: the heap `h`, with addresses of type `K` and data of type `D`,
    has an unallocated cell. -/
abbrev hasFreeAt (K D : Lambda.LMonoTy) (x : Expression.Ident) : Expression.Expr :=
  .quant valueLoc .exist "k" (some K) (.bvar valueLoc 0)
    (.eq valueLoc (rdAt K D x (.bvar valueLoc 0)) (noneEAt K D))

/-- The body of `MapHeap.Alloc` at addresses of type `K` and data of type `D`:
    `havoc a; assume [unallocated]: h[a] == None(); h := h[a := v]`. -/
abbrev allocBodyAt (K D : Lambda.LMonoTy) (md : AllocMd) : Statements :=
  [Statement.havoc aId md.havoc, Statement.assume "unallocated" (unallocAt K D hId) md.assume,
    Statement.set hId (wrAt K D hId (keyVarE K aId) (cvAt K D vId)) md.set]

/-- `MapHeap.Alloc` at addresses of type `K` and data of type `D`. -/
@[expose] def allocShape (K D : Lambda.LMonoTy) (md : AllocMd) : Procedure where
  header := { name := ⟨"MapHeap.Alloc", ()⟩, typeArgs := [],
              inputs := [(vId, cellTyAt K D), (hId, heapTyAt K D)],
              outputs := [(aId, K), (hId, heapTyAt K D)] }
  spec := { preconditions := [("nonempty", { md.pre with
              expr := .app valueLoc (.op valueLoc ⟨"Bool.Not", ()⟩ (some (.arrow .bool .bool)))
                (.eq valueLoc (cvAt K D vId) (noneEAt K D)) }),
              ("hasFree", { md.hasFree with expr := hasFreeAt K D hId })],
            postconditions := [
              ("fresh", { md.fresh with expr := unallocAt K D hOldId, attr := .Default }),
              ("written", { md.written with
                expr := .eq valueLoc (mvAt K D hId) (wrAt K D hOldId (keyVarE K aId)
                  (cvAt K D vId)),
                attr := .Default })] }
  body := .structured (allocBodyAt K D md) false

/-- `p` with the type parameters `K` and `T`. -/
abbrev withTyParams (p : Procedure) : Procedure :=
  { p with header := { p.header with typeArgs := ["K", "T"] } }

/-- The substitution of `K` and `D` for the prelude's type parameters `K` and `T`. -/
abbrev preludeSubst (K D : Lambda.LMonoTy) : Lambda.Subst :=
  Strata.Util.HMaps.ofScopes [[("K", K), ("T", D)]]

/-- `preludeSubst K D` takes `K` to `K`. -/
theorem subst_tvK (K D : Lambda.LMonoTy) : Lambda.LMonoTy.subst (preludeSubst K D) tvK = K :=
  Lambda.LMonoTy.subst_ftvar_of_some (by
    simp [Strata.Util.HMaps.ofScopes, Strata.Util.HMaps.find?,
      Strata.Util.HMap.find?_ofList_findSome?])

/-- `preludeSubst K D` takes `T` to `D`. -/
theorem subst_tvT (K D : Lambda.LMonoTy) : Lambda.LMonoTy.subst (preludeSubst K D) tvT = D :=
  Lambda.LMonoTy.subst_ftvar_of_some (by
    simp [Strata.Util.HMaps.ofScopes, Strata.Util.HMaps.find?,
      Strata.Util.HMap.find?_ofList_findSome?])

/-- Distinct variable names are distinct. -/
local macro "ids_ne" : tactic =>
  `(tactic| simp [aId, hId, xId, vId, hOldId, CoreIdent.mkOld, CoreIdent.oldStr])

/-- Substituting in the types of `loadShape K D` substitutes in `K` and `D`. -/
theorem loadShape_mapTys (K D : Lambda.LMonoTy) (md : ShapeMd) (S : Lambda.Subst) :
    (loadShape K D md).mapTys (Lambda.LMonoTy.subst S) [] =
      loadShape (Lambda.LMonoTy.subst S K) (Lambda.LMonoTy.subst S D) md := by
  have hb : Lambda.LMonoTy.subst S .bool = .bool := Lambda.LMonoTy.subst_ground S _ rfl
  simp [hb, cellTyAt, heapTyAt, alAt, rdAt, cvAt, mvAt, noneEAt, keyVarE,
    Procedure.mapTys, loadShape, mapStmtsTys, mapCmdTys, mapCmdWith,
    Lambda.mapExprTys, Imperative.Block.mapExpr,
    Imperative.Stmt.mapExpr, Imperative.ExprOrNondet.map, Lambda.LMonoTy.subst_tcons,
    Lambda.LMonoTys.subst_eq_map, keyMapTy, keySelectTy, Lambda.LMonoTy.arrow]

/-- Substituting in the types of `storeShape K D` substitutes in `K` and `D`. -/
theorem storeShape_mapTys (K D : Lambda.LMonoTy) (md : ShapeMd) (S : Lambda.Subst) :
    (storeShape K D md).mapTys (Lambda.LMonoTy.subst S) [] =
      storeShape (Lambda.LMonoTy.subst S K) (Lambda.LMonoTy.subst S D) md := by
  have hb : Lambda.LMonoTy.subst S .bool = .bool := Lambda.LMonoTy.subst_ground S _ rfl
  simp [hb, cellTyAt, heapTyAt, alAt, rdAt, cvAt, wrAt, mvAt, noneEAt, keyVarE,
    Procedure.mapTys, storeShape, mapStmtsTys, mapCmdTys, mapCmdWith,
    Lambda.mapExprTys, Imperative.Block.mapExpr,
    Imperative.Stmt.mapExpr, Imperative.ExprOrNondet.map, Lambda.LMonoTy.subst_tcons,
    Lambda.LMonoTys.subst_eq_map, keyMapTy, keySelectTy, keyUpdateTy, Lambda.LMonoTy.arrow]

/-- Substituting `K` and `D` for the type parameters in `MapHeap.Load` gives `loadShape K D`. -/
theorem load_subst (md : ShapeMd) (K D : Lambda.LMonoTy) :
    (withTyParams (loadShape tvK tvT md)).mapTys (Lambda.LMonoTy.subst (preludeSubst K D)) [] =
      loadShape K D md := by
  erw [loadShape_mapTys, subst_tvK, subst_tvT]

/-- Substituting `K` and `D` for the type parameters in `MapHeap.Store` gives `storeShape K D`. -/
theorem store_subst (md : ShapeMd) (K D : Lambda.LMonoTy) :
    (withTyParams (storeShape tvK tvT md)).mapTys (Lambda.LMonoTy.subst (preludeSubst K D)) [] =
      storeShape K D md := by
  erw [storeShape_mapTys, subst_tvK, subst_tvT]

/-- Substituting in the types of `freeShape K D` substitutes in `K` and `D`. -/
theorem freeShape_mapTys (K D : Lambda.LMonoTy) (md : ShapeMd) (S : Lambda.Subst) :
    (freeShape K D md).mapTys (Lambda.LMonoTy.subst S) [] =
      freeShape (Lambda.LMonoTy.subst S K) (Lambda.LMonoTy.subst S D) md := by
  have hb : Lambda.LMonoTy.subst S .bool = .bool := Lambda.LMonoTy.subst_ground S _ rfl
  simp [hb, cellTyAt, heapTyAt, alAt, rdAt, wrAt, mvAt, noneEAt, keyVarE,
    Procedure.mapTys, freeShape, mapStmtsTys, mapCmdTys, mapCmdWith,
    Lambda.mapExprTys, Imperative.Block.mapExpr,
    Imperative.Stmt.mapExpr, Imperative.ExprOrNondet.map, Lambda.LMonoTy.subst_tcons,
    Lambda.LMonoTys.subst_eq_map, keyMapTy, keySelectTy, keyUpdateTy, Lambda.LMonoTy.arrow]

/-- Substituting in the types of `allocShape K D` substitutes in `K` and `D`. -/
theorem allocShape_mapTys (K D : Lambda.LMonoTy) (md : AllocMd) (S : Lambda.Subst) :
    (allocShape K D md).mapTys (Lambda.LMonoTy.subst S) [] =
      allocShape (Lambda.LMonoTy.subst S K) (Lambda.LMonoTy.subst S D) md := by
  have hb : Lambda.LMonoTy.subst S .bool = .bool := Lambda.LMonoTy.subst_ground S _ rfl
  simp [hb, cellTyAt, heapTyAt, unallocAt, hasFreeAt, rdAt, cvAt, wrAt, mvAt, noneEAt, keyVarE,
    Procedure.mapTys, allocShape, mapStmtsTys, mapCmdTys, mapCmdWith,
    Lambda.mapExprTys, Imperative.Block.mapExpr,
    Imperative.Stmt.mapExpr, Imperative.ExprOrNondet.map, Lambda.LMonoTy.subst_tcons,
    Lambda.LMonoTys.subst_eq_map, keyMapTy, keySelectTy, keyUpdateTy, Lambda.LMonoTy.arrow]

/-- Substituting `K` and `D` for the type parameters in `MapHeap.Free` gives `freeShape K D`. -/
theorem free_subst (md : ShapeMd) (K D : Lambda.LMonoTy) :
    (withTyParams (freeShape tvK tvT md)).mapTys (Lambda.LMonoTy.subst (preludeSubst K D)) [] =
      freeShape K D md := by
  erw [freeShape_mapTys, subst_tvK, subst_tvT]

/-- Substituting `K` and `D` for the type parameters in `MapHeap.Alloc` gives `allocShape K D`. -/
theorem alloc_subst (md : AllocMd) (K D : Lambda.LMonoTy) :
    (withTyParams (allocShape tvK tvT md)).mapTys (Lambda.LMonoTy.subst (preludeSubst K D)) [] =
      allocShape K D md := by
  erw [allocShape_mapTys, subst_tvK, subst_tvT]

/-! ## `MapHeap.Load` and `MapHeap.Store` meet their contracts

A procedure's input holds a value whose sort names its type, so the heap's type
`Map K (Option (Cell K D))` is ground at every entry (`ground_of_input`), which the map reads and
writes need. -/

/-- A value a declaration types at the type of the sort `s` is a value of `s` in the runtime
    factory. -/
theorem val_of_typed {f : Expression.Factory} {σ : CoreStore}
    {x : Expression.Ident} {w : Expression.Val} {s : Lambda.LSort}
    (hx : σ x = some w) (htc : w.tc = f.model.tcInterp)
    (hty : Hoare.Procedure.valueHasType s.toMonoTy w) :
    ∃ y : Lambda.SortDenote f.model.tcInterp s, σ x = some ⟨f.model.tcInterp, s, y⟩ := by
  obtain ⟨tc, s', val⟩ := w
  obtain rfl : s' = s := Lambda.LSort.toMonoTy_injective hty
  simp only at htc
  subst htc
  exact ⟨val, hx⟩

/-- An input of the type of the sort `s` holds a value of `s` at a well-formed entry satisfying the
    input typing. -/
theorem input_val {proc : Procedure} {ρ : Imperative.Env Expression}
    (hwf : WellFormedStore ρ.store ρ.factory)
    (hin : Hoare.Procedure.inputAsPredicate proc ρ) (x : Expression.Ident)
    (ty : Lambda.LMonoTy) (hx : (x, ty) ∈ proc.header.inputs.toList) (s : Lambda.LSort)
    (hs : s.toMonoTy = ty := by rfl) :
    ∃ y : Lambda.SortDenote ρ.factory.model.tcInterp s,
      ρ.store x = some ⟨ρ.factory.model.tcInterp, s, y⟩ := by
  obtain ⟨w, hw, hty⟩ := hin x _ hx
  exact val_of_typed hw (hwf x w hw) (hty.trans hs.symm)

/-- An output of the type of the sort `s` holds a value of `s` at a well-formed entry
    satisfying the output typing. -/
theorem output_val {proc : Procedure} {ρ : Imperative.Env Expression}
    (hwf : WellFormedStore ρ.store ρ.factory)
    (hout : Hoare.Procedure.outputAsPredicate proc ρ) (x : Expression.Ident)
    (ty : Lambda.LMonoTy) (hx : (x, ty) ∈ proc.header.outputs.toList) (s : Lambda.LSort)
    (hs : s.toMonoTy = ty := by rfl) :
    ∃ y : Lambda.SortDenote ρ.factory.model.tcInterp s,
      ρ.store x = some ⟨ρ.factory.model.tcInterp, s, y⟩ := by
  obtain ⟨w, hw, hty⟩ := hout x _ hx
  exact val_of_typed hw (hwf x w hw) (hty.trans hs.symm)

/-- The key and value types of a ground map type are ground. -/
theorem isGround_of_map {K V : Lambda.LMonoTy} (h : (keyMapTy K V).IsGround) :
    K.IsGround ∧ V.IsGround := by
  unfold Lambda.LMonoTy.IsGround at h ⊢
  simp only [keyMapTy, Lambda.LMonoTy.substTyVars, Lambda.LMonoTy.substTyVars.map,
    Lambda.LSort.toMonoTy, Lambda.LSort.toMonoTy.map, Lambda.LMonoTy.tcons.injEq,
    List.cons.injEq, true_and, and_true] at h
  exact h

/-- A ground type is the type its sort names. -/
theorem toMonoTy_of_ground {τ : Lambda.LMonoTy} (h : τ.IsGround) (vt : Lambda.TyVarVal) :
    (τ.substTyVars vt).toMonoTy = τ := by
  rw [h.substTyVars_eq vt Lambda.refTyVarVal]; exact h

/-- An input typed `τ` at an entry satisfying the input typing makes `τ` ground. -/
theorem ground_of_input {proc : Procedure} {ρ : Imperative.Env Expression}
    (hin : Hoare.Procedure.inputAsPredicate proc ρ) {x : Expression.Ident}
    {τ : Lambda.LMonoTy} (hx : (x, τ) ∈ proc.header.inputs.toList) : τ.IsGround := by
  obtain ⟨w, -, hty⟩ := hin x _ hx
  exact hty ▸ Lambda.LSort.toMonoTy_isGround _

/-- The clauses of `loadShape K D` type-check. -/
theorem loadShape_checks (K D : Lambda.LMonoTy) (md : ShapeMd) :
    Hoare.Procedure.contractChecksTyped (loadShape K D md) := by
  simp [Hoare.Procedure.contractChecksTyped, loadShape, ListMap.toList,
    guard, keySelectTy, keyMapTy, Lambda.LMonoTy.isArrow,
    cellTyAt, heapTyAt, Lambda.LMonoTy.arrow]

/-- The clauses of `storeShape K D` type-check. -/
theorem storeShape_checks (K D : Lambda.LMonoTy) (md : ShapeMd) :
    Hoare.Procedure.contractChecksTyped (storeShape K D md) := by
  simp [Hoare.Procedure.contractChecksTyped, storeShape, ListMap.toList,
    guard, keyUpdateTy, keySelectTy, keyMapTy,
    Lambda.LMonoTy.isArrow, cellTyAt, heapTyAt, Lambda.LMonoTy.arrow]

/-- The clauses of `freeShape K D` type-check. -/
theorem freeShape_checks (K D : Lambda.LMonoTy) (md : ShapeMd) :
    Hoare.Procedure.contractChecksTyped (freeShape K D md) := by
  simp [Hoare.Procedure.contractChecksTyped, freeShape, ListMap.toList,
    guard, keyUpdateTy, keySelectTy, keyMapTy,
    Lambda.LMonoTy.isArrow, cellTyAt, heapTyAt, Lambda.LMonoTy.arrow]

/-- The clauses of `allocShape K D` type-check. -/
theorem allocShape_checks (K D : Lambda.LMonoTy) (md : AllocMd) :
    Hoare.Procedure.contractChecksTyped (allocShape K D md) := by
  simp [Hoare.Procedure.contractChecksTyped, allocShape, hasFreeAt, ListMap.toList,
    guard, keyUpdateTy, keySelectTy, keyMapTy,
    Lambda.LMonoTy.isArrow, cellTyAt, heapTyAt, Lambda.LMonoTy.arrow]

/-- **`loadShape K D`'s body meets its total-correctness contract**: `x := h[a]` runs and ends
    with `x == h[a]`. -/
theorem loadShape_meets_contract_total (π : String → Option Procedure)
    (params : InitEnvWFParams) (K D : Lambda.LMonoTy) (md : ShapeMd)
    (F : Lambda.Factory CoreLParams) (A : Imperative.Env Expression → Prop) :
    HoareTotal.Triple π params
      (fun ρ => Hoare.Procedure.contractPre F (loadShape K D md) ρ ∧ A ρ)
      [Stmt.block "" (loadBodyAt K D md) #[]]
      (Hoare.Procedure.contractPost F (loadShape K D md)) (factory := F) := by
  refine HoareTotal.block π params ?_
    (Imperative.Logic.Hoare.postWF_of_definedVars_nil _ rfl)
  refine HoareTotal.of_storeWF_pre π params ?_
  have hmh : (hId, heapTyAt K D) ∈ (loadShape K D md).header.inputs.toList := by
    simp [loadShape, ListMap.toList]
  have hma : (aId, K) ∈ (loadShape K D md).header.inputs.toList := by
    simp [loadShape, ListMap.toList]
  refine HoareTotal.set π params xId _ _ _ _
    (fun ρ ⟨⟨⟨_, _, _, hin, hout, _⟩, _⟩, hwf⟩ _ => ?_)
    (fun ρ σ' w ⟨⟨⟨_, hfac, _, hin, _, _⟩, _⟩, hwf⟩ hev hup => ?_)
  · have hG := ground_of_input hin hmh
    obtain ⟨hK, hV⟩ := isGround_of_map hG
    obtain ⟨k, hk⟩ := input_val hwf hin aId _ hma (K.substTyVars ρ.factory.tyVarVal)
      (toMonoTy_of_ground hK _)
    obtain ⟨m, hm⟩ := input_val hwf hin hId _ hmh ((heapTyAt K D).substTyVars ρ.factory.tyVarVal)
      (toMonoTy_of_ground hG _)
    obtain ⟨j, hj⟩ := output_val hwf hout xId (cellTyAt K D)
      (by simp [loadShape, ListMap.toList])
      ((cellTyAt K D).substTyVars ρ.factory.tyVarVal) (toMonoTy_of_ground hV _)
    exact ⟨_, eval_select (V := cellTyAt K D) hK hV (eval_fvar _ hm rfl)
      (eval_fvar _ hk rfl), valueOfStoredTy_ground (V := cellTyAt K D) hV hj _⟩
  · have hG := ground_of_input hin hmh
    obtain ⟨hK, hV⟩ := isGround_of_map hG
    obtain ⟨k, hk⟩ := input_val hwf hin aId _ hma (K.substTyVars ρ.factory.tyVarVal)
      (toMonoTy_of_ground hK _)
    obtain ⟨m, hm⟩ := input_val hwf hin hId _ hmh ((heapTyAt K D).substTyVars ρ.factory.tyVarVal)
      (toMonoTy_of_ground hG _)
    obtain rfl := Option.some.inj (hev.symm.trans
      (eval_select (V := cellTyAt K D) hK hV (eval_fvar _ hm rfl) (eval_fvar _ hk rfl)))
    obtain ⟨_, hnew, hrest⟩ := hup
    intro label check hmem _ _
    refine .inl ⟨hfac, ?_⟩
    change Expression.eval ρ.factory σ' check.expr = some (HasBool.ttVal ρ.factory)
    have hpost : check.expr = .eq valueLoc (cvAt K D xId) (rdAt K D hId (keyVarE K aId)) := by
      simp only [ListMap.toList, loadShape, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
        or_false] at hmem
      obtain ⟨-, rfl⟩ := hmem; rfl
    rw [hpost]
    exact eval_eq_true _ (eval_fvar _ hnew rfl)
      (eval_select (V := cellTyAt K D) hK hV
        (eval_fvar _ ((hrest hId (by ids_ne)).trans hm) rfl)
        (eval_fvar _ ((hrest aId (by ids_ne)).trans hk) rfl))

/-- **`storeShape K D`'s body meets its total-correctness contract**: `h := h[a := v]` runs and ends
    with `h == old(h)[a := v]`. -/
theorem storeShape_meets_contract_total (π : String → Option Procedure)
    (params : InitEnvWFParams) (K D : Lambda.LMonoTy) (md : ShapeMd)
    (F : Lambda.Factory CoreLParams) (A : Imperative.Env Expression → Prop) :
    HoareTotal.Triple π params
      (fun ρ => Hoare.Procedure.contractPre F (storeShape K D md) ρ ∧ A ρ)
      [Stmt.block "" (storeBodyAt K D md) #[]]
      (Hoare.Procedure.contractPost F (storeShape K D md)) (factory := F) := by
  refine HoareTotal.block π params ?_
    (Imperative.Logic.Hoare.postWF_of_definedVars_nil _ rfl)
  refine HoareTotal.of_storeWF_pre π params ?_
  have hmh : (hId, heapTyAt K D) ∈ (storeShape K D md).header.inputs.toList := by
    simp [storeShape, ListMap.toList]
  have hma : (aId, K) ∈ (storeShape K D md).header.inputs.toList := by
    simp [storeShape, ListMap.toList]
  have hmv : (vId, cellTyAt K D) ∈ (storeShape K D md).header.inputs.toList := by
    simp [storeShape, ListMap.toList]
  refine HoareTotal.set π params hId _ _ _ _
    (fun ρ ⟨⟨⟨_, _, _, hin, _, _⟩, _⟩, hwf⟩ _ => ?_)
    (fun ρ σ' w ⟨⟨⟨_, hfac, hold, hin, _, _⟩, _⟩, hwf⟩ hev hup => ?_)
  · have hG := ground_of_input hin hmh
    obtain ⟨hK, hV⟩ := isGround_of_map hG
    obtain ⟨k, hk⟩ := input_val hwf hin aId _ hma (K.substTyVars ρ.factory.tyVarVal)
      (toMonoTy_of_ground hK _)
    obtain ⟨b, hb⟩ := input_val hwf hin vId _ hmv ((cellTyAt K D).substTyVars ρ.factory.tyVarVal)
      (toMonoTy_of_ground hV _)
    obtain ⟨m, hm⟩ := input_val hwf hin hId _ hmh ((heapTyAt K D).substTyVars ρ.factory.tyVarVal)
      (toMonoTy_of_ground hG _)
    exact ⟨_, eval_update (V := cellTyAt K D) hK hV (eval_fvar _ hm rfl)
      (eval_fvar _ hk rfl) (eval_fvar _ hb rfl),
      valueOfStoredTy_ground (V := heapTyAt K D) hG hm _⟩
  · have hG := ground_of_input hin hmh
    obtain ⟨hK, hV⟩ := isGround_of_map hG
    obtain ⟨k, hk⟩ := input_val hwf hin aId _ hma (K.substTyVars ρ.factory.tyVarVal)
      (toMonoTy_of_ground hK _)
    obtain ⟨b, hb⟩ := input_val hwf hin vId _ hmv ((cellTyAt K D).substTyVars ρ.factory.tyVarVal)
      (toMonoTy_of_ground hV _)
    obtain ⟨m, hm⟩ := input_val hwf hin hId _ hmh ((heapTyAt K D).substTyVars ρ.factory.tyVarVal)
      (toMonoTy_of_ground hG _)
    -- On entry, `old h` holds the map `h` holds.
    have hmold : ρ.store hOldId =
        some (keyMapVal ρ.factory (K.substTyVars ρ.factory.tyVarVal)
          ((cellTyAt K D).substTyVars ρ.factory.tyVarVal) m) :=
      (hold hId (by simp [storeShape, Procedure.Header.getInoutParams,
        getInoutParams, ListMap.keys, List.filter, aId, hId, vId])).trans hm
    obtain rfl := Option.some.inj (hev.symm.trans (eval_update (V := cellTyAt K D) hK hV
      (eval_fvar _ hm rfl) (eval_fvar _ hk rfl) (eval_fvar _ hb rfl)))
    obtain ⟨_, hnew, hrest⟩ := hup
    intro label check hmem _ _
    refine .inl ⟨hfac, ?_⟩
    change Expression.eval ρ.factory σ' check.expr = some (HasBool.ttVal ρ.factory)
    have hpost : check.expr =
        .eq valueLoc (mvAt K D hId) (wrAt K D hOldId (keyVarE K aId) (cvAt K D vId)) := by
      simp only [ListMap.toList, storeShape, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
        or_false] at hmem
      obtain ⟨-, rfl⟩ := hmem; rfl
    rw [hpost]
    exact eval_eq_true _ (eval_fvar _ hnew rfl)
      (eval_update (V := cellTyAt K D) hK hV
        (eval_fvar _ ((hrest hOldId (by ids_ne)).trans hmold) rfl)
        (eval_fvar _ ((hrest aId (by ids_ne)).trans hk) rfl)
        (eval_fvar _ ((hrest vId (by ids_ne)).trans hb) rfl))

/-- **`freeShape K D`'s body meets its total-correctness contract**: `h := h[a := None()]` runs and
    ends with `h == old(h)[a := None()]`. -/
theorem freeShape_meets_contract_total (π : String → Option Procedure)
    (params : InitEnvWFParams) (K D : Lambda.LMonoTy) (md : ShapeMd)
    (F : Lambda.Factory CoreLParams) (A : Imperative.Env Expression → Prop) :
    HoareTotal.Triple π params
      (fun ρ => Hoare.Procedure.contractPre F (freeShape K D md) ρ ∧ A ρ)
      [Stmt.block "" (freeBodyAt K D md) #[]]
      (Hoare.Procedure.contractPost F (freeShape K D md)) (factory := F) := by
  refine HoareTotal.block π params ?_
    (Imperative.Logic.Hoare.postWF_of_definedVars_nil _ rfl)
  refine HoareTotal.of_storeWF_pre π params ?_
  have hmh : (hId, heapTyAt K D) ∈ (freeShape K D md).header.inputs.toList := by
    simp [freeShape, ListMap.toList]
  have hma : (aId, K) ∈ (freeShape K D md).header.inputs.toList := by
    simp [freeShape, ListMap.toList]
  refine HoareTotal.set π params hId _ _ _ _
    (fun ρ ⟨⟨⟨_, _, _, hin, _, _⟩, _⟩, hwf⟩ _ => ?_)
    (fun ρ σ' w ⟨⟨⟨_, hfac, hold, hin, _, _⟩, _⟩, hwf⟩ hev hup => ?_)
  · have hG := ground_of_input hin hmh
    obtain ⟨hK, hV⟩ := isGround_of_map hG
    obtain ⟨k, hk⟩ := input_val hwf hin aId _ hma (K.substTyVars ρ.factory.tyVarVal)
      (toMonoTy_of_ground hK _)
    obtain ⟨m, hm⟩ := input_val hwf hin hId _ hmh ((heapTyAt K D).substTyVars ρ.factory.tyVarVal)
      (toMonoTy_of_ground hG _)
    exact ⟨_, eval_update (V := cellTyAt K D) hK hV (eval_fvar _ hm rfl)
      (eval_fvar _ hk rfl) (eval_op "None" hV _),
      valueOfStoredTy_ground (V := heapTyAt K D) hG hm _⟩
  · have hG := ground_of_input hin hmh
    obtain ⟨hK, hV⟩ := isGround_of_map hG
    obtain ⟨k, hk⟩ := input_val hwf hin aId _ hma (K.substTyVars ρ.factory.tyVarVal)
      (toMonoTy_of_ground hK _)
    obtain ⟨m, hm⟩ := input_val hwf hin hId _ hmh ((heapTyAt K D).substTyVars ρ.factory.tyVarVal)
      (toMonoTy_of_ground hG _)
    -- On entry, `old h` holds the map `h` holds.
    have hmold : ρ.store hOldId =
        some (keyMapVal ρ.factory (K.substTyVars ρ.factory.tyVarVal)
          ((cellTyAt K D).substTyVars ρ.factory.tyVarVal) m) :=
      (hold hId (by simp [freeShape, Procedure.Header.getInoutParams,
        getInoutParams, ListMap.keys, List.filter, aId, hId])).trans hm
    obtain rfl := Option.some.inj (hev.symm.trans (eval_update (V := cellTyAt K D) hK hV
      (eval_fvar _ hm rfl) (eval_fvar _ hk rfl) (eval_op "None" hV _)))
    obtain ⟨_, hnew, hrest⟩ := hup
    intro label check hmem _ _
    refine .inl ⟨hfac, ?_⟩
    change Expression.eval ρ.factory σ' check.expr = some (HasBool.ttVal ρ.factory)
    have hpost : check.expr =
        .eq valueLoc (mvAt K D hId) (wrAt K D hOldId (keyVarE K aId) (noneEAt K D)) := by
      simp only [ListMap.toList, freeShape, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
        or_false] at hmem
      obtain ⟨-, rfl⟩ := hmem; rfl
    rw [hpost]
    exact eval_eq_true _ (eval_fvar _ hnew rfl)
      (eval_update (V := cellTyAt K D) hK hV
        (eval_fvar _ ((hrest hOldId (by ids_ne)).trans hmold) rfl)
        (eval_fvar _ ((hrest aId (by ids_ne)).trans hk) rfl) (eval_op "None" hV _))

/-- A value that may be assigned to a variable holding a value of the sort `s` is a value of
    `s`. -/
theorem val_of_valueOfStoredTy {f : Expression.Factory} {σ : CoreStore} {x : Expression.Ident}
    {s : Lambda.LSort} {y : Lambda.SortDenote f.model.tcInterp s} {w : Expression.Val}
    (hx : σ x = some ⟨f.model.tcInterp, s, y⟩)
    (h : HasVal.valueOfStoredTy (P := Expression) f σ x w) :
    ∃ j : Lambda.SortDenote f.model.tcInterp s, w = ⟨f.model.tcInterp, s, j⟩ := by
  obtain ⟨prev, ty, hp, hpty, hwty⟩ := h
  rw [hx] at hp
  cases hp
  have hs := (ty_eq_of_valueOfTy hpty).symm.trans (ty_eq_of_valueOfTy hwty)
  simp only [Lambda.LTy.forAll.injEq, true_and] at hs
  obtain ⟨tc, s', j⟩ := w
  obtain rfl : s' = s := (Lambda.LSort.toMonoTy_injective hs).symm
  obtain rfl : tc = f.model.tcInterp := hwty.1
  exact ⟨j, rfl⟩

/-- What `MapHeap.Alloc`'s body keeps of its entry store, at addresses of type `K` and data of
    type `D`: the heap type is ground, the runtime factory is over `F`, `h` and `old h` hold the
    same map, `v` holds a cell and `a` an address. -/
abbrev AllocInv (K D : Lambda.LMonoTy) (F : Lambda.Factory CoreLParams)
    (ρ : Imperative.Env Expression) : Prop :=
  (heapTyAt K D).IsGround ∧ ρ.factory.factory = F ∧
    ∃ (m : Lambda.SortDenote ρ.factory.model.tcInterp (K.substTyVars ρ.factory.tyVarVal) →
        Lambda.SortDenote ρ.factory.model.tcInterp
          ((cellTyAt K D).substTyVars ρ.factory.tyVarVal))
      (b : Lambda.SortDenote ρ.factory.model.tcInterp
        ((cellTyAt K D).substTyVars ρ.factory.tyVarVal))
      (k : Lambda.SortDenote ρ.factory.model.tcInterp (K.substTyVars ρ.factory.tyVarVal)),
      ρ.store hId = some (keyMapVal ρ.factory (K.substTyVars ρ.factory.tyVarVal)
        ((cellTyAt K D).substTyVars ρ.factory.tyVarVal) m) ∧
      ρ.store hOldId = some (keyMapVal ρ.factory (K.substTyVars ρ.factory.tyVarVal)
        ((cellTyAt K D).substTyVars ρ.factory.tyVarVal) m) ∧
      ρ.store vId = some ⟨ρ.factory.model.tcInterp,
        (cellTyAt K D).substTyVars ρ.factory.tyVarVal, b⟩ ∧
      ρ.store aId = some ⟨ρ.factory.model.tcInterp, K.substTyVars ρ.factory.tyVarVal, k⟩

/-- **`allocShape K D`'s body meets its total-correctness contract**: from every entry with a
    free cell (`hasFree`), every run of `havoc a; assume h[a] == None(); h := h[a := v]` whose
    `assume` holds ends with `old(h)[a] == None()` and `h == old(h)[a := v]`. The proof does not
    use `hasFree`: on an entry with no free cell no run's `assume` holds, so the triple holds
    vacuously there. -/
theorem allocShape_meets_contract_total (π : String → Option Procedure)
    (params : InitEnvWFParams) (K D : Lambda.LMonoTy) (md : AllocMd)
    (F : Lambda.Factory CoreLParams) (A : Imperative.Env Expression → Prop) :
    HoareTotal.Triple π params
      (fun ρ => Hoare.Procedure.contractPre F (allocShape K D md) ρ ∧ A ρ)
      [Stmt.block "" (allocBodyAt K D md) #[]]
      (Hoare.Procedure.contractPost F (allocShape K D md)) (factory := F) := by
  refine HoareTotal.block π params ?_
    (Imperative.Logic.Hoare.postWF_of_definedVars_nil _ rfl)
  refine HoareTotal.of_storeWF_pre π params ?_
  have hmh : (hId, heapTyAt K D) ∈ (allocShape K D md).header.inputs.toList := by
    simp [allocShape, ListMap.toList]
  have hmv : (vId, cellTyAt K D) ∈ (allocShape K D md).header.inputs.toList := by
    simp [allocShape, ListMap.toList]
  have hma : (aId, K) ∈ (allocShape K D md).header.outputs.toList := by
    simp [allocShape, ListMap.toList]
  change HoareTotal.Triple π params _ ([_] ++ ([_] ++ [_])) _ (factory := F)
  refine HoareTotal.seq π params (Mid := AllocInv K D F) ?_ ?_
    (by simp [Block.exitsCoveredByBlocks, Stmt.exitsCoveredByBlocks])
  · -- `havoc a` keeps every entry fact but the value of `a`, which stays an address.
    refine HoareTotal.havoc π params aId _ _ _
      (fun ρ ⟨⟨⟨_, _, _, hin, hout, _⟩, _⟩, hwf⟩ _ => ?_)
      (fun ρ σ' w ⟨⟨⟨_, hfac, hold, hin, hout, _⟩, _⟩, hwf⟩ hup hty => ?_)
    · obtain ⟨hK, -⟩ := isGround_of_map (ground_of_input hin hmh)
      obtain ⟨k, hk⟩ := output_val hwf hout aId _ hma (K.substTyVars ρ.factory.tyVarVal)
        (toMonoTy_of_ground hK _)
      exact ⟨_, valueOfStoredTy_ground hK hk k⟩
    · have hG := ground_of_input hin hmh
      obtain ⟨hK, hV⟩ := isGround_of_map hG
      obtain ⟨k, hk⟩ := output_val hwf hout aId _ hma (K.substTyVars ρ.factory.tyVarVal)
        (toMonoTy_of_ground hK _)
      obtain ⟨j, rfl⟩ := val_of_valueOfStoredTy hk hty
      obtain ⟨b, hb⟩ := input_val hwf hin vId _ hmv
        ((cellTyAt K D).substTyVars ρ.factory.tyVarVal) (toMonoTy_of_ground hV _)
      obtain ⟨m, hm⟩ := input_val hwf hin hId _ hmh
        ((heapTyAt K D).substTyVars ρ.factory.tyVarVal) (toMonoTy_of_ground hG _)
      have hmold : ρ.store hOldId =
          some (keyMapVal ρ.factory (K.substTyVars ρ.factory.tyVarVal)
            ((cellTyAt K D).substTyVars ρ.factory.tyVarVal) m) :=
        (hold hId (by simp [allocShape, Procedure.Header.getInoutParams,
          getInoutParams, ListMap.keys, List.filter, aId, hId, vId])).trans hm
      obtain ⟨_, hnew, hrest⟩ := hup
      exact ⟨hG, hfac, m, b, j, (hrest hId (by ids_ne)).trans hm,
        (hrest hOldId (by ids_ne)).trans hmold, (hrest vId (by ids_ne)).trans hb, hnew⟩
  refine HoareTotal.seq π params
    (Mid := fun ρ => AllocInv K D F ρ ∧
      Expression.eval ρ.factory ρ.store (unallocAt K D hId) = some (HasBool.ttVal ρ.factory))
    ?_ ?_ (by simp [Block.exitsCoveredByBlocks, Stmt.exitsCoveredByBlocks])
  · -- `assume h[a] == None()` adds that the cell at `a` is unallocated.
    exact HoareTotal.assume_eval π params _ _ _ _ _ (fun _ h => h.2.1)
      (fun _ h hev => ⟨h, hev⟩)
  · -- `h := h[a := v]` writes `v` at the unallocated cell.
    refine HoareTotal.set π params hId _ _ _ _
      (fun ρ ⟨⟨hG, _, m, b, k, hm, _, hb, hk⟩, _⟩ _ => ?_)
      (fun ρ σ' w ⟨⟨hG, hfac, m, b, k, hm, hmold, hb, hk⟩, hfresh⟩ hev hup => ?_)
    · obtain ⟨hK, hV⟩ := isGround_of_map hG
      exact ⟨_, eval_update (V := cellTyAt K D) hK hV (eval_fvar _ hm rfl)
        (eval_fvar _ hk rfl) (eval_fvar _ hb rfl),
        valueOfStoredTy_ground (V := heapTyAt K D) hG hm _⟩
    · obtain ⟨hK, hV⟩ := isGround_of_map hG
      obtain rfl := Option.some.inj (hev.symm.trans (eval_update (V := cellTyAt K D) hK hV
        (eval_fvar _ hm rfl) (eval_fvar _ hk rfl) (eval_fvar _ hb rfl)))
      -- Before the write, the cell at `a` holds `None()`.
      have hnone := (eval_eq_tt_iff _ (eval_select (V := cellTyAt K D) hK hV (eval_fvar _ hm rfl)
        (eval_fvar _ hk rfl)) (eval_op "None" hV ρ.store) rfl).1 hfresh
      obtain ⟨_, hnew, hrest⟩ := hup
      have hold' := (hrest hOldId (by ids_ne)).trans hmold
      have ha' := (hrest aId (by ids_ne)).trans hk
      intro label check hmem _ _
      refine .inl ⟨hfac, ?_⟩
      change Expression.eval ρ.factory σ' check.expr = some (HasBool.ttVal ρ.factory)
      simp only [ListMap.toList, allocShape, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
        or_false] at hmem
      rcases hmem with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact eval_eq_true _ ((eval_select (V := cellTyAt K D) hK hV (eval_fvar _ hold' rfl)
          (eval_fvar _ ha' rfl)).trans (congrArg some hnone)) (eval_op "None" hV σ')
      · exact eval_eq_true _ (eval_fvar _ hnew rfl)
          (eval_update (V := cellTyAt K D) hK hV (eval_fvar _ hold' rfl) (eval_fvar _ ha' rfl)
            (eval_fvar _ ((hrest vId (by ids_ne)).trans hb) rfl))

/-! ## Programs holding the prelude's procedures -/

/-- What the results about `MapHeap.Load` and `MapHeap.Store` need of the program `p`, the gate
    parameters `params` and the functions `factory` the procedures see: `p`'s procedures named
    `MapHeap.Load` and `MapHeap.Store` are the prelude's, with the metadata `loadMd` and `storeMd`;
    both see `factory`, which has the functions a heap command needs; no axiom precedes them; and
    `params` reserves no prefix and declares every function. -/
structure PreludeProcs (p : Program) (params : InitEnvWFParams)
    (factory : Lambda.Factory CoreLParams) where
  /-- The metadata of `MapHeap.Load`. -/
  loadMd : ShapeMd
  /-- The metadata of `MapHeap.Store`. -/
  storeMd : ShapeMd
  /-- `MapHeap.Load` is `loadShape` at its type parameter `T`. -/
  load_find : p.findProcByString? "MapHeap.Load" = some (withTyParams (loadShape tvK tvT loadMd))
  /-- `MapHeap.Store` is `storeShape` at its type parameter `T`. -/
  store_find : p.findProcByString? "MapHeap.Store" = some (withTyParams
    (storeShape tvK tvT storeMd))
  /-- `MapHeap.Load` sees `factory`. -/
  load_factory : p.factoryBeforeProcedure "MapHeap.Load" = factory
  /-- `MapHeap.Store` sees `factory`. -/
  store_factory : p.factoryBeforeProcedure "MapHeap.Store" = factory
  /-- `factory` has the functions a heap command needs. -/
  heapFactory : HeapFactory factory
  /-- No axiom precedes `MapHeap.Load`. -/
  load_noAxioms : (p.declsBeforeProcedure "MapHeap.Load").all fun d =>
    match d with
    | .ax _ _ | .distinct _ _ _ => false
    | _ => true
  /-- No axiom precedes `MapHeap.Store`. -/
  store_noAxioms : (p.declsBeforeProcedure "MapHeap.Store").all fun d =>
    match d with
    | .ax _ _ | .distinct _ _ _ => false
    | _ => true
  /-- `params` reserves no identifier prefix. -/
  noPrefixIdents : params.prefixIdents = []
  /-- `params` reserves no block-label prefix. -/
  noPrefixBlockLabels : params.prefixBlockLabels = []
  /-- `params` declares every function. -/
  declaredFuncs : ∀ f, params.declaredFuncs f = true

namespace PreludeProcs

variable {p : Program} {params : InitEnvWFParams} {factory : Lambda.Factory CoreLParams}
  (S : PreludeProcs p params factory)

include S in
/-- **`MapHeap.Load` meets its total-correctness contract**: at every type `K` of addresses and `T`
    of cell data,
    `x := h[a]` runs and ends with `x == h[a]`. -/
theorem load_meets_contract_total : Hoare.Procedure.contractTripleTotal p params "MapHeap.Load" :=
  ⟨_, S.load_find, Procedure.forall_instance_of_typeArgs_pair rfl (load_subst S.loadMd)
    fun K D => ⟨loadShape_checks K D _, loadShape_meets_contract_total _ _ K D _ _ _⟩⟩

include S in
/-- **`MapHeap.Store` meets its total-correctness contract**: at every type `K` of addresses and `T`
    of cell data,
    `h := h[a := v]` runs and ends with `h == old(h)[a := v]`. -/
theorem store_meets_contract_total : Hoare.Procedure.contractTripleTotal p params "MapHeap.Store" :=
  ⟨_, S.store_find, Procedure.forall_instance_of_typeArgs_pair rfl (store_subst S.storeMd)
    fun K D => ⟨storeShape_checks K D _, storeShape_meets_contract_total _ _ K D _ _ _⟩⟩

/-- A call to `MapHeap.Load` at the types `K` and `D` runs `loadShape K D`. -/
theorem load_inst {K D : Lambda.LMonoTy} {tyArgs : Option (List Expression.Ty)} {proc : Procedure}
    (htyArgs : tyArgs.getD [] = [.forAll [] K, .forAll [] D]) :
    Calls.typeInstantiatedCallee p.findProcByString? "MapHeap.Load" tyArgs = some proc ↔
      proc = loadShape K D S.loadMd := by
  have h := Procedure.typeInstantiatedCallee_of_typeArgs_pair S.load_find rfl rfl
    (load_subst S.loadMd) K D
  rw [Procedure.typeInstantiatedCallee_eq_some_iff S.load_find] at h ⊢
  rw [htyArgs]
  rw [Option.getD_some] at h
  rw [h]
  exact ⟨fun h => (Option.some.inj h).symm, fun h => h ▸ rfl⟩

/-- A call to `MapHeap.Store` at the types `K` and `D` runs `storeShape K D`. -/
theorem store_inst {K D : Lambda.LMonoTy} {tyArgs : Option (List Expression.Ty)}
    {proc : Procedure} (htyArgs : tyArgs.getD [] = [.forAll [] K, .forAll [] D]) :
    Calls.typeInstantiatedCallee p.findProcByString? "MapHeap.Store" tyArgs = some proc ↔
      proc = storeShape K D S.storeMd := by
  have h := Procedure.typeInstantiatedCallee_of_typeArgs_pair S.store_find rfl rfl
    (store_subst S.storeMd) K D
  rw [Procedure.typeInstantiatedCallee_eq_some_iff S.store_find] at h ⊢
  rw [htyArgs]
  rw [Option.getD_some] at h
  rw [h]
  exact ⟨fun h => (Option.some.inj h).symm, fun h => h ▸ rfl⟩

end PreludeProcs

/-- What the results about all four of the prelude's procedures need of the program `p`, the
    gate parameters `params` and the functions `factory`: `PreludeProcs`, and the same of
    `MapHeap.Free` and `MapHeap.Alloc`, which are the prelude's, with the metadata `freeMd` and
    `allocMd`, see `factory`, and follow no axiom. -/
structure PreludeAllocFree (p : Program) (params : InitEnvWFParams)
    (factory : Lambda.Factory CoreLParams) extends PreludeProcs p params factory where
  /-- The metadata of `MapHeap.Free`. -/
  freeMd : ShapeMd
  /-- The metadata of `MapHeap.Alloc`. -/
  allocMd : AllocMd
  /-- `MapHeap.Free` is `freeShape` at its type parameter `T`. -/
  free_find : p.findProcByString? "MapHeap.Free" = some (withTyParams (freeShape tvK tvT freeMd))
  /-- `MapHeap.Alloc` is `allocShape` at its type parameter `T`. -/
  alloc_find : p.findProcByString? "MapHeap.Alloc" = some (withTyParams
    (allocShape tvK tvT allocMd))
  /-- `MapHeap.Free` sees `factory`. -/
  free_factory : p.factoryBeforeProcedure "MapHeap.Free" = factory
  /-- `MapHeap.Alloc` sees `factory`. -/
  alloc_factory : p.factoryBeforeProcedure "MapHeap.Alloc" = factory
  /-- No axiom precedes `MapHeap.Free`. -/
  free_noAxioms : (p.declsBeforeProcedure "MapHeap.Free").all fun d =>
    match d with
    | .ax _ _ | .distinct _ _ _ => false
    | _ => true
  /-- No axiom precedes `MapHeap.Alloc`. -/
  alloc_noAxioms : (p.declsBeforeProcedure "MapHeap.Alloc").all fun d =>
    match d with
    | .ax _ _ | .distinct _ _ _ => false
    | _ => true

namespace PreludeAllocFree

variable {p : Program} {params : InitEnvWFParams} {factory : Lambda.Factory CoreLParams}
  (S : PreludeAllocFree p params factory)

include S in
/-- **`MapHeap.Free` meets its total-correctness contract**: at every type `K` of addresses and `T`
    of cell data,
    `h := h[a := None()]` runs and ends with `h == old(h)[a := None()]`. -/
theorem free_meets_contract_total :
    Hoare.Procedure.contractTripleTotal p params "MapHeap.Free" :=
  ⟨_, S.free_find, Procedure.forall_instance_of_typeArgs_pair rfl (free_subst S.freeMd)
    fun K D => ⟨freeShape_checks K D _, freeShape_meets_contract_total _ _ K D _ _ _⟩⟩

include S in
/-- **`MapHeap.Alloc` meets its total-correctness contract**: at every type `K` of addresses and `T`
    of cell data,
    from every entry with a free cell (`hasFree`), every run of
    `havoc a; assume h[a] == None(); h := h[a := v]` whose `assume` holds ends with
    `old(h)[a] == None()` and `h == old(h)[a := v]`. -/
theorem alloc_meets_contract_total :
    Hoare.Procedure.contractTripleTotal p params "MapHeap.Alloc" :=
  ⟨_, S.alloc_find, Procedure.forall_instance_of_typeArgs_pair rfl (alloc_subst S.allocMd)
    fun K D => ⟨allocShape_checks K D _, allocShape_meets_contract_total _ _ K D _ _ _⟩⟩

end PreludeAllocFree

/-! ## Calls

A call to `MapHeap.Load` or `MapHeap.Store` at the addresses of `α` and a ground type `D` of cell
data is a local action
(`SeparationTotal.LocalTriple`) on the heap `HeapAt (cellHeap α D hD) hId`:
`HoareTotal.Procedure.call_of_contract` gives it as a total triple from the callee's contract,
and its premises about every run of the callee's body, a single assignment, come from
`Hoare.Procedure.bodyFrame_of_assign` (through `bodyFrameFrom_of_bodyFrame`),
`bodyOutputsTyped_of_assign` and
`HoareTotal.Procedure.assignBody_run`. -/

/-- The sort of a cell's value with addresses of type `K` and data of type `D` under the runtime
    factory `f`. -/
abbrev cellSort (K D : Lambda.LMonoTy) (f : Expression.Factory) : Lambda.LSort :=
  (cellTyAt K D).substTyVars f.tyVarVal

/-- The cell value `y`, with addresses of type `K` and data of type `D`, under the runtime factory
    `f`. -/
abbrev cellVal (K D : Lambda.LMonoTy) (f : Expression.Factory)
    (y : Lambda.SortDenote f.model.tcInterp (cellSort K D f)) : Expression.Val :=
  ⟨f.model.tcInterp, cellSort K D f, y⟩

/-- The sort of an address of type `K` under the runtime factory `f`. -/
abbrev keySort (K : Lambda.LMonoTy) (f : Expression.Factory) : Lambda.LSort :=
  K.substTyVars f.tyVarVal

/-- The heap map `m`, with addresses of type `K` and data of type `D`, under the runtime
    factory `f`. -/
abbrev heapVal (K D : Lambda.LMonoTy) (f : Expression.Factory)
    (m : Lambda.SortDenote f.model.tcInterp (keySort K f) →
      Lambda.SortDenote f.model.tcInterp (cellSort K D f)) : Expression.Val :=
  keyMapVal f (keySort K f) (cellSort K D f) m

/-- The address `k` of type `K` under the runtime factory `f`. -/
abbrev keyVal (K : Lambda.LMonoTy) (f : Expression.Factory)
    (k : Lambda.SortDenote f.model.tcInterp (keySort K f)) : Expression.Val :=
  ⟨f.model.tcInterp, keySort K f, k⟩

/-- The arguments of `call MapHeap.Load(a, h, out x)`, for data of type `D`. -/
abbrev loadArgs (K D : Lambda.LMonoTy) (a x : Expression.Ident) : List (CallArg Expression) :=
  [.inArg (keyVarE K a), .inArg (mvAt K D hId), .outArg x]

/-- The arguments of `call MapHeap.Store(a, w, inout h)`, for data of type `D`. -/
abbrev storeArgs (K D : Lambda.LMonoTy) (a w : Expression.Ident) : List (CallArg Expression) :=
  [.inArg (keyVarE K a), .inArg (cvAt K D w), .inoutArg hId]

/-- The stores before and after a body agree outside the outputs the frame allows. -/
theorem storeFrame_at {proc : Procedure} {σ σ' : CoreStore}
    (h : Hoare.Procedure.storeFrame proc σ σ') {k : Expression.Ident}
    (hk : k ∉ ListMap.keys proc.header.outputs) : σ' k = σ k :=
  (h [k] (fun _ ha hb => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; subst ha; exact hk hb)
    k k (by simp)).symm

/-- Two values of the same sort that an equality evaluating to `true` compares are equal. -/
theorem eq_of_eval_eq_true {f : Expression.Factory} {σ : CoreStore}
    {m : ExpressionMetadata} {e₁ e₂ : Expression.Expr} {v₁ v₂ : Expression.Val}
    (h : Expression.eval f σ (.eq m e₁ e₂) = some (HasBool.ttVal f))
    (h₁ : Expression.eval f σ e₁ = some v₁) (h₂ : Expression.eval f σ e₂ = some v₂)
    (hs : v₁.sort = v₂.sort) : v₁ = v₂ :=
  Classical.byContradiction fun hne => by
    rw [eval_eq_false f h₁ h₂ hs hne] at h
    exact HasBool.ttVal_ne_ffVal f (Option.some.inj h).symm

/-- A typing annotates a list of occurrences it gives every type of. -/
private theorem annotates_of_forall {Γ : VarTyping Expression}
    {occs : List (Expression.Ident × Expression.Ty)}
    (h : ∀ p ∈ occs, Γ p.1 = some p.2) : Γ.annotates occs :=
  fun _ _ hm => h _ hm

/-! ### `MapHeap.Load` -/

/-- The callee entry store of a call to `MapHeap.Load` with argument values `va`, `vh` and `vx`. -/
abbrev loadEntry (K D : Lambda.LMonoTy) (md : ShapeMd) (va vh vx : Expression.Val) : CoreStore :=
  Calls.callEntryStore (loadShape K D md) [va, vh] [vx]

/-- `MapHeap.Load`'s input formals are `a` and `h`. -/
theorem loadShape_inputParams (K D : Lambda.LMonoTy) (md : ShapeMd) :
    ProcedureHeader.inputParams (P := Expression) (loadShape K D md).header = [aId, hId] := by
  rfl
/-- `MapHeap.Load`'s output-only formal is `x`. -/
theorem loadShape_outOnly (K D : Lambda.LMonoTy) (md : ShapeMd) :
    Calls.outputOnlyParams (P := Expression) (loadShape K D md).header = [xId] := by
  rfl
/-- `MapHeap.Load` has no inout formals. -/
theorem loadShape_inout (K D : Lambda.LMonoTy) (md : ShapeMd) :
    Calls.inoutParams (P := Expression) (loadShape K D md).header = [] := by
  rfl
/-- `MapHeap.Load`'s output formals, as a call reads them back, are `[x]`. -/
theorem loadShape_outputParams (K D : Lambda.LMonoTy) (md : ShapeMd) :
    ProcedureHeader.outputParams (P := Expression) (loadShape K D md).header = [xId] := by
  rfl
/-- `MapHeap.Load`'s only output is `x`, a cell. -/
theorem loadShape_outputs (K D : Lambda.LMonoTy) (md : ShapeMd) :
    (loadShape K D md).header.outputs.toList = [(xId, cellTyAt K D)] := rfl
/-- The body of `MapHeap.Load` is `loadBodyAt`. -/
theorem loadShape_body (K D : Lambda.LMonoTy) (md : ShapeMd) :
    (loadShape K D md).body = .structured (loadBodyAt K D md) false := rfl

/-- `loadEntry` binds `a`, `h` and `x` to the argument values, and nothing else. -/
theorem loadEntry_eq (K D : Lambda.LMonoTy) (md : ShapeMd) (va vh vx : Expression.Val)
    (k : Expression.Ident) :
    loadEntry K D md va vh vx k =
      if k = xId then some vx else if k = hId then some vh else if k = aId then some va
      else none := by
  simp only [loadEntry, Calls.callEntryStore, loadShape_inputParams, loadShape_outOnly,
    loadShape_inout, Calls.bindPositional, Calls.withOldSnapshotsV, List.find?_nil,
    Calls.storeUpdate]

/-- `loadEntry` binds `a` to the address. -/
theorem loadEntry_a (K D : Lambda.LMonoTy) (md : ShapeMd) (va vh vx : Expression.Val) :
    loadEntry K D md va vh vx aId = some va := by rw [loadEntry_eq]; simp [aId, hId, xId]
/-- `loadEntry` binds `h` to the map. -/
theorem loadEntry_h (K D : Lambda.LMonoTy) (md : ShapeMd) (va vh vx : Expression.Val) :
    loadEntry K D md va vh vx hId = some vh := by rw [loadEntry_eq]; simp [hId, xId]
/-- `loadEntry` binds `x` to the caller's value. -/
theorem loadEntry_x (K D : Lambda.LMonoTy) (md : ShapeMd) (va vh vx : Expression.Val) :
    loadEntry K D md va vh vx xId = some vx := by rw [loadEntry_eq]; simp

/-- Every call to `MapHeap.Load` enters `loadEntry` of the values of its arguments. -/
theorem load_callEntry_inv {K D : Lambda.LMonoTy} {md : ShapeMd} {fac : Expression.Factory}
    {σ σAO : CoreStore} {a x : Expression.Ident}
    (h : CallEntry fac σ (loadShape K D md) (loadArgs K D a x) σAO) :
    ∃ va vh vx, Expression.eval fac σ (keyVarE K a) = some va ∧
      Expression.eval fac σ (mvAt K D hId) = some vh ∧ σ x = some vx ∧
      σAO = loadEntry K D md va vh vx := by
  obtain ⟨ivs, ovs, hev, hrd, hinit⟩ := h
  obtain ⟨-, -, rfl⟩ := Calls.callEntryStore_of_initCallFrame _ _ _ _ hinit
  cases hev with
  | eval_some _ hva hev =>
    cases hev with
    | eval_some _ hvh hev =>
      cases hev
      cases hrd with
      | read_some hvx _ hrd => cases hrd; exact ⟨_, _, _, hva, hvh, hvx, rfl⟩

/-- A call to `MapHeap.Load` enters `loadEntry` of the values of its arguments. -/
theorem load_callEntry {K D : Lambda.LMonoTy} {md : ShapeMd} {fac : Expression.Factory}
    {σ : CoreStore} {a x : Expression.Ident} {va vh vx : Expression.Val}
    (hva : Expression.eval fac σ (keyVarE K a) = some va) (hdefa : (σ a).isSome)
    (hvh : Expression.eval fac σ (mvAt K D hId) = some vh) (hdefh : (σ hId).isSome)
    (hvx : σ x = some vx) (hvxv : HasVal.value fac vx) :
    CallEntry fac σ (loadShape K D md) (loadArgs K D a x) (loadEntry K D md va vh vx) := by
  refine ⟨[va, vh], [vx], .eval_some ?_ hva (.eval_some ?_ hvh .eval_none),
    .read_some hvx hvxv .read_none, ?_⟩
  · intro y hy
    simp only [HasFvars.getFvars, Lambda.LExpr.LExpr.getVars, Lambda.LocShape.children_identifier, Lambda.LocShape.vars_identifier, List.attach_nil, List.flatMap_nil, List.append_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hy
    subst hy; exact hdefa
  · intro y hy
    simp only [HasFvars.getFvars, Lambda.LExpr.LExpr.getVars, Lambda.LocShape.children_identifier, Lambda.LocShape.vars_identifier, List.attach_nil, List.flatMap_nil, List.append_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hy
    subst hy; exact hdefh
  · exact Calls.initCallFrame_callEntryStore _ _ _ (by rw [loadShape_inputParams]; rfl)
      (by rw [loadShape_outOnly]; rfl) (by rw [loadShape_inputParams, loadShape_outOnly]; ids_ne)

/-- A call to `MapHeap.Load` from a store holding the address `ia`, the map `m` and the cell `j`
    enters `loadEntry` of them. -/
theorem load_entry_vals {K D : Lambda.LMonoTy} {md : ShapeMd} {ρ₀ : Imperative.Env Expression}
    {σAO : CoreStore} {a x : Expression.Ident}
    {m : Lambda.SortDenote ρ₀.factory.model.tcInterp (keySort K ρ₀.factory) →
      Lambda.SortDenote ρ₀.factory.model.tcInterp (cellSort K D ρ₀.factory)}
    {ia : Lambda.SortDenote ρ₀.factory.model.tcInterp (keySort K ρ₀.factory)}
    {j : Lambda.SortDenote ρ₀.factory.model.tcInterp (cellSort K D ρ₀.factory)}
    (hh : ρ₀.store hId = some (heapVal K D ρ₀.factory m))
    (ha : ρ₀.store a = some (keyVal K ρ₀.factory ia))
    (hj : ρ₀.store x = some (cellVal K D ρ₀.factory j))
    (hce : CallEntry ρ₀.factory ρ₀.store (loadShape K D md) (loadArgs K D a x) σAO) :
    σAO = loadEntry K D md (keyVal K ρ₀.factory ia) (heapVal K D ρ₀.factory m)
      (cellVal K D ρ₀.factory j) := by
  obtain ⟨va, vh, vx, hva, hvh, hvx, rfl⟩ := load_callEntry_inv hce
  rw [eval_fvar _ ha rfl] at hva
  rw [eval_fvar _ hh rfl] at hvh
  rw [hj] at hvx
  cases hva; cases hvh; cases hvx; rfl

/-- The typing of `MapHeap.Load`'s entry store. -/
abbrev loadTyping (K D : Lambda.LMonoTy) : VarTyping Expression :=
  fun n => if n = aId then some (.forAll [] K)
    else if n = hId then some (.forAll [] (heapTyAt K D))
    else if n = xId then some (.forAll [] (cellTyAt K D)) else none

/-- `MapHeap.Load` checks `h[a] != None()` on entry. -/
theorem loadShape_pre_expr (K D : Lambda.LMonoTy) (md : ShapeMd) :
    ∀ lc ∈ (loadShape K D md).spec.preconditions.toList, lc.2.expr = alAt K D hId (keyVarE K aId) :=
      by
  intro lc hlc
  simp only [loadShape, ListMap.toList, List.mem_singleton] at hlc
  subst hlc; rfl

/-- `MapHeap.Load` ensures `x == h[a]`. -/
theorem loadShape_post_expr (K D : Lambda.LMonoTy) (md : ShapeMd) :
    ∀ lc ∈ (loadShape K D md).spec.postconditions.toList,
      lc.2.expr = .eq valueLoc (cvAt K D xId) (rdAt K D hId (keyVarE K aId)) := by
  intro lc hlc
  simp only [loadShape, ListMap.toList, List.mem_singleton] at hlc
  subst hlc; rfl

/-! ### `MapHeap.Store` -/

/-- The callee entry store of a call to `MapHeap.Store` with argument values `va`, `vb` and `vh`. -/
abbrev storeEntry (K D : Lambda.LMonoTy) (md : ShapeMd) (va vb vh : Expression.Val) :
    CoreStore :=
  Calls.callEntryStore (storeShape K D md) [va, vb, vh] []

/-- `MapHeap.Store`'s input formals are `a`, `v` and `h`. -/
theorem storeShape_inputParams (K D : Lambda.LMonoTy) (md : ShapeMd) :
    ProcedureHeader.inputParams (P := Expression) (storeShape K D md).header = [aId, vId, hId] := by
  rfl
/-- `MapHeap.Store` has no output-only formals. -/
theorem storeShape_outOnly (K D : Lambda.LMonoTy) (md : ShapeMd) :
    Calls.outputOnlyParams (P := Expression) (storeShape K D md).header = [] := by
  rfl
/-- `MapHeap.Store`'s inout formal is `h`. -/
theorem storeShape_inout (K D : Lambda.LMonoTy) (md : ShapeMd) :
    Calls.inoutParams (P := Expression) (storeShape K D md).header = [hId] := by
  rfl
/-- `MapHeap.Store`'s output formals, as a call reads them back, are `[h]`. -/
theorem storeShape_outputParams (K D : Lambda.LMonoTy) (md : ShapeMd) :
    ProcedureHeader.outputParams (P := Expression) (storeShape K D md).header = [hId] := by
  rfl
/-- `MapHeap.Store`'s only output is its inout `h`, a heap. -/
theorem storeShape_outputs (K D : Lambda.LMonoTy) (md : ShapeMd) :
    (storeShape K D md).header.outputs.toList = [(hId, heapTyAt K D)] := rfl
/-- The body of `MapHeap.Store` is `storeBodyAt`. -/
theorem storeShape_body (K D : Lambda.LMonoTy) (md : ShapeMd) :
    (storeShape K D md).body = .structured (storeBodyAt K D md) false := rfl

/-- `MapHeap.Store` checks `h[a] != None()` on entry. -/
theorem storeShape_pre_expr (K D : Lambda.LMonoTy) (md : ShapeMd) :
    ∀ lc ∈ (storeShape K D md).spec.preconditions.toList,
      lc.2.expr = alAt K D hId (keyVarE K aId) := by
  intro lc hlc
  simp only [storeShape, ListMap.toList, List.mem_singleton] at hlc
  subst hlc; rfl

/-- `MapHeap.Store` ensures `h == old(h)[a := v]`. -/
theorem storeShape_post_expr (K D : Lambda.LMonoTy) (md : ShapeMd) :
    ∀ lc ∈ (storeShape K D md).spec.postconditions.toList,
      lc.2.expr = .eq valueLoc (mvAt K D hId) (wrAt K D hOldId (keyVarE K aId) (cvAt K D vId)) := by
  intro lc hlc
  simp only [storeShape, ListMap.toList, List.mem_singleton] at hlc
  subst hlc; rfl

/-- `storeEntry` binds `a`, `v`, `h` and `old h` to the argument values, and nothing else. -/
theorem storeEntry_eq (K D : Lambda.LMonoTy) (md : ShapeMd) (va vb vh : Expression.Val)
    (k : Expression.Ident) :
    storeEntry K D md va vb vh k =
      if k = hOldId then some vh else if k = hId then some vh else if k = vId then some vb
      else if k = aId then some va else none := by
  simp only [storeEntry, Calls.callEntryStore, storeShape_inputParams, storeShape_outOnly,
    storeShape_inout, Calls.bindPositional, Calls.withOldSnapshotsV, List.find?_cons,
    List.find?_nil, Calls.storeUpdate]
  by_cases ho : k = hOldId
  · subst ho; rfl
  · have : (HasOldIdent.mkOld hId == k) = false := by
      simp only [beq_eq_false_iff_ne]; exact Ne.symm ho
    simp only [this, ho, ite_false]

/-- `storeEntry` binds `a` to the address. -/
theorem storeEntry_a (K D : Lambda.LMonoTy) (md : ShapeMd) (va vb vh : Expression.Val) :
    storeEntry K D md va vb vh aId = some va := by
  rw [storeEntry_eq]; simp [aId, vId, hId, hOldId, CoreIdent.mkOld, CoreIdent.oldStr]
/-- `storeEntry` binds `v` to the value written. -/
theorem storeEntry_v (K D : Lambda.LMonoTy) (md : ShapeMd) (va vb vh : Expression.Val) :
    storeEntry K D md va vb vh vId = some vb := by
  rw [storeEntry_eq]; simp [vId, hId, hOldId, CoreIdent.mkOld, CoreIdent.oldStr]
/-- `storeEntry` binds `h` to the map. -/
theorem storeEntry_h (K D : Lambda.LMonoTy) (md : ShapeMd) (va vb vh : Expression.Val) :
    storeEntry K D md va vb vh hId = some vh := by rw [storeEntry_eq]; simp [hId, hOldId]
/-- `storeEntry` binds `old h` to the map. -/
theorem storeEntry_old (K D : Lambda.LMonoTy) (md : ShapeMd) (va vb vh : Expression.Val) :
    storeEntry K D md va vb vh hOldId = some vh := by rw [storeEntry_eq]; simp

/-- A call to `MapHeap.Store` from a store holding the address `ia`, the cell `b` and the map `m`
    enters `storeEntry` of them. -/
theorem store_entry_vals {K D : Lambda.LMonoTy} {md : ShapeMd} {ρ₀ : Imperative.Env Expression}
    {σAO : CoreStore} {a w : Expression.Ident}
    {m : Lambda.SortDenote ρ₀.factory.model.tcInterp (keySort K ρ₀.factory) →
      Lambda.SortDenote ρ₀.factory.model.tcInterp (cellSort K D ρ₀.factory)}
    {ia : Lambda.SortDenote ρ₀.factory.model.tcInterp (keySort K ρ₀.factory)}
    {b : Lambda.SortDenote ρ₀.factory.model.tcInterp (cellSort K D ρ₀.factory)}
    (hh : ρ₀.store hId = some (heapVal K D ρ₀.factory m))
    (ha : ρ₀.store a = some (keyVal K ρ₀.factory ia))
    (hb : ρ₀.store w = some (cellVal K D ρ₀.factory b))
    (hce : CallEntry ρ₀.factory ρ₀.store (storeShape K D md) (storeArgs K D a w) σAO) :
    σAO = storeEntry K D md (keyVal K ρ₀.factory ia) (cellVal K D ρ₀.factory b)
      (heapVal K D ρ₀.factory m) := by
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
        obtain rfl := Option.some.inj (hva.symm.trans (eval_fvar _ ha rfl))
        obtain rfl := Option.some.inj (hvb.symm.trans (eval_fvar _ hb rfl))
        obtain rfl := Option.some.inj (hvh.symm.trans (eval_fvar _ hh rfl))
        rfl

/-- A call to `MapHeap.Store` enters `storeEntry` of the values of its arguments. -/
theorem store_callEntry {K D : Lambda.LMonoTy} {md : ShapeMd} {ρ₀ : Imperative.Env Expression}
    {a w : Expression.Ident}
    {m : Lambda.SortDenote ρ₀.factory.model.tcInterp (keySort K ρ₀.factory) →
      Lambda.SortDenote ρ₀.factory.model.tcInterp (cellSort K D ρ₀.factory)}
    {ia : Lambda.SortDenote ρ₀.factory.model.tcInterp (keySort K ρ₀.factory)}
    {b : Lambda.SortDenote ρ₀.factory.model.tcInterp (cellSort K D ρ₀.factory)}
    (hh : ρ₀.store hId = some (heapVal K D ρ₀.factory m))
    (ha : ρ₀.store a = some (keyVal K ρ₀.factory ia))
    (hb : ρ₀.store w = some (cellVal K D ρ₀.factory b)) :
    CallEntry ρ₀.factory ρ₀.store (storeShape K D md) (storeArgs K D a w)
      (storeEntry K D md (keyVal K ρ₀.factory ia) (cellVal K D ρ₀.factory b)
        (heapVal K D ρ₀.factory m)) := by
  refine ⟨[_, _, _], [], .eval_some ?_ (eval_fvar _ ha rfl)
    (.eval_some ?_ (eval_fvar _ hb rfl) (.eval_some ?_ (eval_fvar _ hh rfl)
      .eval_none)), .read_none, ?_⟩
  · intro y hy
    simp only [HasFvars.getFvars, Lambda.LExpr.LExpr.getVars, Lambda.LocShape.children_identifier, Lambda.LocShape.vars_identifier, List.attach_nil, List.flatMap_nil, List.append_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hy
    subst hy; simp [ha]
  · intro y hy
    simp only [HasFvars.getFvars, Lambda.LExpr.LExpr.getVars, Lambda.LocShape.children_identifier, Lambda.LocShape.vars_identifier, List.attach_nil, List.flatMap_nil, List.append_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hy
    subst hy; simp [hb]
  · intro y hy
    simp only [HasFvars.getFvars, HasFvar.mkFvar, Lambda.LExpr.LExpr.getVars, Lambda.LocShape.children_identifier, Lambda.LocShape.vars_identifier, List.attach_nil, List.flatMap_nil, List.append_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hy
    subst hy; simp [hh]
  · exact Calls.initCallFrame_callEntryStore _ _ _ (by rw [storeShape_inputParams]; rfl)
      (by rw [storeShape_outOnly]; rfl)
      (by rw [storeShape_inputParams, storeShape_outOnly]; simp [aId, vId, hId])

/-- The typing of `MapHeap.Store`'s entry store. -/
abbrev storeTyping (K D : Lambda.LMonoTy) : VarTyping Expression :=
  fun n => if n = aId then some (.forAll [] K)
    else if n = vId then some (.forAll [] (cellTyAt K D))
    else if n = hId then some (.forAll [] (heapTyAt K D))
    else if n = hOldId then some (.forAll [] (heapTyAt K D)) else none

/-! ### Calls in programs holding the prelude's procedures -/

namespace PreludeProcs

variable {p : Program} {params : InitEnvWFParams} {factory : Lambda.Factory CoreLParams}
  (S : PreludeProcs p params factory)

include S in
/-- The gate of `MapHeap.Load`'s body holds at its entry store, whose values are an address,
    a heap and a cell. -/
theorem load_blockWF {K D : Lambda.LMonoTy} (hK : K.IsGround) (hD : D.IsGround) {md : ShapeMd}
    {f : Expression.Factory} (hfac : f.factory = factory)
    (ia : Lambda.SortDenote f.model.tcInterp (keySort K f)) (m : Lambda.SortDenote f.model.tcInterp
      (keySort K f) →
      Lambda.SortDenote f.model.tcInterp (cellSort K D f))
    (j : Lambda.SortDenote f.model.tcInterp (cellSort K D f)) :
    BlockInitEnvWF params [Stmt.block "" (loadBodyAt K D md) #[]]
      ⟨loadEntry K D md (keyVal K f ia) (heapVal K D f m) (cellVal K D f j), f⟩ := by
  have hdef : (fun n => (loadEntry K D md (keyVal K f ia) (heapVal K D f m)
    (cellVal K D f j) n).isSome) =
      (fun n => decide (n = xId ∨ n = hId ∨ n = aId)) := by
    funext n
    rw [loadEntry_eq]
    by_cases hx : n = xId <;> by_cases hh : n = hId <;> by_cases ha : n = aId <;> simp_all
  have hdecl : params.declaredFuncs = fun _ => true := funext S.declaredFuncs
  refine BlockInitEnvWF.of_defUseOk (ρ := ⟨_, f⟩)
    (coreEvaluator_WellFormedSemanticEval _ (hfac ▸ S.heapFactory.boolNot))
    (fun n w hn => ?_) (fun n hn => ?_) (fun _ _ p hp => by simp [S.noPrefixIdents] at hp)
    (fun _ _ p hp => by simp [S.noPrefixIdents] at hp)
    (fun _ _ p hp => by simp [S.noPrefixBlockLabels] at hp)
    (by
      show Block.defUseWellFormed (fun n => (loadEntry K D md (keyVal K f ia) (heapVal K D f m)
        (cellVal K D f j) n).isSome) params.declaredFuncs [Stmt.block "" (loadBodyAt K D md) #[]] =
          true
      rw [hdef, hdecl]
      simp [Block.defUseWellFormed, Stmt.defUseWellFormed, rdAt, mvAt, keyVarE,
        HasVarsImp.readVars, HasVarsImp.modifiedVars, HasVarsImp.definedVars, HasOpsImp.getOps,
        CmdExt.readVars, CmdExt.modifiedVars, CmdExt.definedVars, CmdExt.getOps, Cmd.getVars,
        Cmd.modifiedVars, Cmd.definedVars, Cmd.getOps, ExprOrNondet.getVars, HasFvars.getFvars,
        xId, hId, aId])
    (fun _ _ => S.declaredFuncs _) (fun _ _ => S.declaredFuncs _) (fun ty hty => ?_)
    ⟨loadTyping K D, fun x ty hx => ?_, ?_⟩ (fun e he => ?_)
  · change loadEntry K D md _ _ _ n = some w at hn
    rw [loadEntry_eq] at hn
    split at hn
    · cases hn; rfl
    · split at hn
      · cases hn; rfl
      · split at hn
        · cases hn; rfl
        · cases hn
  · cases hn
  · cases hty
  · show ∃ w, loadEntry K D md _ _ _ x = some w ∧ _
    simp only [loadEntry_eq]
    by_cases ha : x = aId
    · subst ha; simp only [loadTyping, ite_true, Option.some.injEq] at hx; subst hx
      exact ⟨keyVal K f ia, by simp [aId, hId, xId], rfl,
        congrArg some (toMonoTy_of_ground hK _).symm⟩
    · by_cases hh : x = hId
      · subst hh; simp only [loadTyping, ha, ite_true, ite_false, Option.some.injEq] at hx
        subst hx
        exact ⟨heapVal K D f m, by simp [hId, xId], rfl,
          congrArg some (toMonoTy_of_ground (heapTyAt_isGround hK hD) _).symm⟩
      · by_cases hx' : x = xId
        · subst hx'; simp only [loadTyping, ha, hh, ite_true, ite_false, Option.some.injEq] at hx
          subst hx
          exact ⟨cellVal K D f j, by simp [xId], rfl,
            congrArg some (toMonoTy_of_ground (cellTyAt_isGround hK hD) _).symm⟩
        · simp [loadTyping, ha, hh, hx'] at hx
  · refine ⟨⟨annotates_of_forall ?_, trivial⟩, trivial⟩
    intro q hq
    simp only [HasTypedVarsImp.typedReadVars, CmdExt.typedReadVars, Cmd.getTypedVars,
      ExprOrNondet.getTypedVars, HasFvars.getTypedFvars, Expression.typedFvars,
      Lambda.LExpr.freeVars_read_identifier, Lambda.LExpr.freeVars_app, Lambda.LExpr.freeVars_op,
      List.filterMap_cons, List.filterMap_nil,
      Option.map_some, List.nil_append, List.cons_append, List.mem_cons,
      List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> simp [loadTyping, aId, hId]
  · cases he

include S in
/-- **A call to `MapHeap.Load` is a local action**, under partial correctness: from a fragment
    that allocates the cell at the address `a` holds, `call MapHeap.Load(a, h, out x)` at the
    ground type `D` has its precondition hold, and a call that finishes leaves the heap alone,
    `x` holding what the fragment holds at that cell. `load_call_local` adds that the call
    runs. -/
theorem load_call_local_partial {α : AddrKind} {D : Lambda.LMonoTy} (hD : D.IsGround)
  {a x : Expression.Ident}
    (hxh : x ≠ hId) {tyArgs : Option (List Expression.Ty)}
    (htyArgs : tyArgs.getD [] = [.forAll [] α.K, .forAll [] D]) {md : MetaData Expression}
      {P Q : HAssn α.A}
    (haddr : ∀ ρ H, P ρ H → ∃ ia, ρ.store a = some (α.addrVal ρ.factory ia) ∧ H ia ≠ none)
    (hx : ∀ ρ H, P ρ H → ∃ j, ρ.store x = some (cellVal α.K D ρ.factory j))
    (hpost : ∀ ρ H ia c σ', P ρ H → ρ.store a = some (α.addrVal ρ.factory ia) → H ia = some c →
      UpdateState Expression ρ.store x c σ' → Q { ρ with store := σ' } H) :
    Separation.LocalTriple p.findProcByString? params (HeapAt (cellHeap α D hD) hId) factory
      P [Statement.call "MapHeap.Load" tyArgs (loadArgs α.K D a x) md] Q := by
  have hK := α.keyGround
  have hV := cellTyAt_isGround α.keyGround hD
  have hG := heapTyAt_isGround α.keyGround hD
  intro H Hf
  rw [← S.load_factory]
  refine Hoare.Procedure.call_of_contract p params "MapHeap.Load" _ md _ _
    (Hoare.Procedure.contractTriple_of_contractTripleTotal S.load_meets_contract_total)
    ?_ ?_ ?_ (fun _ _ _ _ _ _ _ =>
      Specification.axiomsBeforeProcedureDecl_of_noAxioms S.load_noAxioms _) ?_
  · -- Every run of `MapHeap.Load`'s body writes only `x`.
    intro proc hlk
    obtain rfl := (S.load_inst htyArgs).1 hlk
    refine Hoare.Procedure.bodyFrameFrom_of_bodyFrame params ?_
    exact Hoare.Procedure.bodyFrame_of_assign _ (loadShape_body α.K D _) (by
      rw [show ListMap.keys (loadShape α.K D S.loadMd).header.outputs = [xId] from by rfl]
      exact List.mem_singleton_self _)
  · -- Every run of `MapHeap.Load`'s body leaves `x` holding a cell.
    intro proc hlk
    obtain rfl := (S.load_inst htyArgs).1 hlk
    refine Hoare.Procedure.bodyOutputsTyped_of_assign _ (loadShape_body α.K D _)
      (loadShape_outputs α.K D _) fun σ fac w _ hin hev => ?_
    obtain ⟨wa, hwa, htca⟩ := Lambda.LExpr.denoteEval_defines hev aId
      (by simp)
    obtain ⟨wh, hwh, htch⟩ := Lambda.LExpr.denoteEval_defines hev hId
      (by simp)
    obtain ⟨wa', hwa', htya⟩ := hin aId α.K (by simp [loadShape, ListMap.toList])
    obtain ⟨wh', hwh', htyh⟩ := hin hId (heapTyAt α.K D) (by simp [loadShape, ListMap.toList])
    change σ aId = _ at hwa'
    change σ hId = _ at hwh'
    rw [hwa] at hwa'; cases hwa'
    rw [hwh] at hwh'; cases hwh'
    obtain ⟨ia, hia⟩ := val_of_typed (f := fac) (s := α.K.substTyVars fac.tyVarVal) hwa htca
      (htya.trans (toMonoTy_of_ground α.keyGround _).symm)
    obtain ⟨m, hm⟩ := val_of_typed (f := fac) (s := (heapTyAt α.K D).substTyVars fac.tyVarVal) hwh
      htch (htyh.trans (toMonoTy_of_ground hG _).symm)
    obtain rfl := Option.some.inj (hev.symm.trans
      (eval_select (V := cellTyAt α.K D) hK hV (eval_fvar _ hm rfl) (eval_fvar _ hia rfl)))
    exact toMonoTy_of_ground hV _
  · -- At the callee entry, `MapHeap.Load`'s precondition holds, as do the input and output typing
    -- and the gate of its body.
    intro ρ₀ proc σAO ⟨hfac, ⟨m, hh, hsel⟩, hext, hp⟩ _ hlk hce
    have hfc := hfac.trans S.load_factory
    obtain rfl := (S.load_inst htyArgs).1 hlk
    obtain ⟨ia, ha, hown⟩ := haddr ρ₀ H hp
    obtain ⟨j, hj⟩ := hx ρ₀ H hp
    obtain rfl := load_entry_vals hh ha hj hce
    rw [loadShape_body]
    simp only [Imperative.Body.isOpaque, Bool.false_eq_true, ↓reduceIte]
    refine ⟨⟨fun l c hmem world => .inl ⟨hfac, ?_⟩, hfac,
      fun id hid => ?_, fun id ty hmem => ?_, fun id ty hmem => ?_,
      Core.CallEntry.domIn_entryScope hce⟩,
      S.load_blockWF α.keyGround hD hfc (α.key ρ₀.factory ia) m j⟩
    · change Expression.eval ρ₀.factory (loadEntry α.K D _ _ _ _) c.expr = some (HasBool.ttVal _)
      rw [loadShape_pre_expr _ _ _ _ hmem]
      exact (eval_owned_cell (κ := cellHeap α D hD) (m := valueLoc)
        (ρ := ⟨loadEntry α.K D S.loadMd (α.addrVal ρ₀.factory ia) (heapVal α.K D ρ₀.factory m)
          (cellVal α.K D ρ₀.factory j), ρ₀.factory⟩)
        S.heapFactory hfc (loadEntry_h α.K D S.loadMd (α.addrVal ρ₀.factory ia) _
          (cellVal α.K D ρ₀.factory j))
        hsel hext (eval_fvar _ (loadEntry_a α.K D S.loadMd _ (heapVal α.K D ρ₀.factory m)
          (cellVal α.K D ρ₀.factory j)) rfl) hown).2.2
    · rw [show ListMap.keys
      (loadShape α.K D S.loadMd).header.getInoutParams = [] from by rfl] at hid
      cases hid
    · rw [show (loadShape α.K D S.loadMd).header.inputs.toList =
        [(aId, α.K), (hId, heapTyAt α.K D)] from by rfl] at hmem
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨_, loadEntry_a α.K D S.loadMd (α.addrVal ρ₀.factory ia)
          (heapVal α.K D ρ₀.factory m) (cellVal α.K D ρ₀.factory j),
          toMonoTy_of_ground hK _⟩
      · exact ⟨_, loadEntry_h α.K D S.loadMd (α.addrVal ρ₀.factory ia)
          (heapVal α.K D ρ₀.factory m) (cellVal α.K D ρ₀.factory j),
          toMonoTy_of_ground hG _⟩
    · rw [loadShape_outputs, List.mem_singleton, Prod.mk.injEq] at hmem
      obtain ⟨rfl, rfl⟩ := hmem
      exact ⟨_, loadEntry_x α.K D S.loadMd (α.addrVal ρ₀.factory ia)
        (heapVal α.K D ρ₀.factory m) (cellVal α.K D ρ₀.factory j),
        toMonoTy_of_ground hV _⟩
  · -- The write-back puts what `MapHeap.Load` read into `x`.
    intro ρ₀ proc ρ' σ' σAO ⟨hfac, ⟨m, hh, hsel⟩, hext, hp⟩ _ hlk hpostC hout hρ' hce hfr hcx
    obtain ⟨σρ, fρ⟩ := ρ'
    simp only at hρ'
    subst hρ'
    have hfc := hfac.trans S.load_factory
    obtain rfl := (S.load_inst htyArgs).1 hlk
    obtain ⟨ia, ha, hown⟩ := haddr ρ₀ H hp
    obtain ⟨j, hj⟩ := hx ρ₀ H hp
    obtain rfl := load_entry_vals hh ha hj hce
    have hkeys : ListMap.keys (loadShape α.K D S.loadMd).header.outputs = [xId] := by rfl
    have ha' : σρ aId = some (α.addrVal ρ₀.factory ia) :=
      (storeFrame_at hfr (k := aId) (by rw [hkeys]; ids_ne)).trans
        (loadEntry_a α.K D S.loadMd _ _ _)
    have hh' : σρ hId = some (heapVal α.K D ρ₀.factory m) :=
      (storeFrame_at hfr (k := hId) (by rw [hkeys]; ids_ne)).trans
        (loadEntry_h α.K D S.loadMd _ _ _)
    rcases hpostC "read" _ (List.mem_singleton_self _) rfl ⟨fun _ => False⟩ with
      ⟨_, hex⟩ | ⟨hne, _⟩
    · change Expression.eval ρ₀.factory σρ _ = some (HasBool.ttVal ρ₀.factory) at hex
      rw [loadShape_post_expr _ _ _ _ (List.mem_singleton_self _)] at hex
      obtain ⟨w, hw, hwtc⟩ := Lambda.LExpr.denoteEval_defines hex xId
        (by simp)
      obtain ⟨w', hw', hwty⟩ := hout xId (cellTyAt α.K D) (by rw [loadShape_outputs]; simp)
      cases hw'.symm.trans hw
      -- `x` holds what `MapHeap.Load` read, the cell the owned fragment holds at `ia`.
      obtain ⟨hrd, ⟨y, hy⟩, -⟩ := eval_owned_cell (κ := cellHeap α D hD) (m := valueLoc)
        (ρ := ⟨σρ, ρ₀.factory⟩) S.heapFactory hfc hh' hsel hext
        (eval_fvar _ ha' rfl) hown
      obtain rfl := eq_of_eval_eq_true hex (eval_fvar _ hw hwtc) (hrd.trans hy)
        (Lambda.LSort.toMonoTy_injective (t := cellSort α.K D ρ₀.factory)
          (hwty.trans (toMonoTy_of_ground hV _).symm))
      obtain ⟨_, vals, hRV, hUpd, -⟩ := hcx
      rw [loadShape_outputParams] at hRV
      cases hRV with
      | read_some hy' _ hRV2 =>
        cases hRV2
        cases hy'.symm.trans hw
        cases hUpd with
        | update_some hu hUpd2 =>
          cases hUpd2
          have hu' := hu
          obtain ⟨_, _, hrest⟩ := hu
          refine ⟨hfac, H, fun _ hk => hk, ⟨m, (hrest hId hxh).trans hh, ?_⟩,
            hpost ρ₀ H ia _ σ' hp ha hy hu'⟩
          rw [Strata.Util.Heap.overwrite_self hext]; exact hsel
    · exact absurd hfac hne

include S in
/-- **A call to `MapHeap.Load` is a local action**: from a fragment that allocates the cell at the
    address `a` holds, `call MapHeap.Load(a, h,
      out x)` at the addresses of `α` and the ground type `D` runs and leaves the
    heap alone, and `x` holds what the fragment holds at that cell. -/
theorem load_call_local {α : AddrKind} {D : Lambda.LMonoTy} (hD : D.IsGround)
  {a x : Expression.Ident}
    (hxh : x ≠ hId) {tyArgs : Option (List Expression.Ty)}
    (htyArgs : tyArgs.getD [] = [.forAll [] α.K, .forAll [] D]) {md : MetaData Expression}
      {P Q : HAssn α.A}
    (haddr : ∀ ρ H, P ρ H → ∃ ia, ρ.store a = some (α.addrVal ρ.factory ia) ∧ H ia ≠ none)
    (hx : ∀ ρ H, P ρ H → ∃ j, ρ.store x = some (cellVal α.K D ρ.factory j))
    (hpost : ∀ ρ H ia c σ', P ρ H → ρ.store a = some (α.addrVal ρ.factory ia) → H ia = some c →
      UpdateState Expression ρ.store x c σ' → Q { ρ with store := σ' } H) :
    SeparationTotal.LocalTriple p.findProcByString? params (HeapAt (cellHeap α D hD) hId) factory
      P [Statement.call "MapHeap.Load" tyArgs (loadArgs α.K D a x) md] Q := by
  have hK := α.keyGround
  have hV := cellTyAt_isGround α.keyGround hD
  intro H Hf
  have hpart := S.load_call_local_partial hD hxh htyArgs (md := md) haddr hx hpost H Hf
  rw [← S.load_factory] at hpart ⊢
  refine HoareTotal.cmd _ params _ _ _ (fun ρ₀ hpre _ => ?_) hpart
  -- The call runs: it enters `MapHeap.Load`, whose body runs, and writes back into `x`.
  obtain ⟨hfac, ⟨m, hh, hsel⟩, hext, hp⟩ := hpre
  obtain ⟨ia, ha, -⟩ := haddr ρ₀ H hp
  obtain ⟨j, hj⟩ := hx ρ₀ H hp
  have hce := load_callEntry (K := α.K) (D := D) (md := S.loadMd) (eval_fvar _ ha rfl)
    (by simp [ha])
    (eval_fvar _ hh rfl) (by simp [hh]) hj rfl
  obtain ⟨σEnd, evs, hb⟩ : ∃ σEnd evs, CoreBodyExecE p.findProcByString?
      (loadShape α.K D S.loadMd).body ⟨loadEntry α.K D S.loadMd (α.addrVal ρ₀.factory ia)
        (heapVal α.K D ρ₀.factory m) (cellVal α.K D ρ₀.factory j), ρ₀.factory⟩ σEnd evs := by
    rw [loadShape_body]
    exact HoareTotal.Procedure.assignBody_run
      (eval_select (V := cellTyAt α.K D) hK hV (eval_fvar _ (loadEntry_h α.K D S.loadMd _ _ _) rfl)
        (eval_fvar _ (loadEntry_a α.K D S.loadMd _ _ _) rfl))
      (valueOfStoredTy_ground (V := cellTyAt α.K D) hV (loadEntry_x α.K D S.loadMd _ _ _) _)
  have hb' := hb
  rw [loadShape_body] at hb'
  obtain ⟨w, hev, -, hwEnd, -⟩ := Hoare.Procedure.assignBody_run_inv hb'
  obtain rfl := Option.some.inj (hev.symm.trans
    (eval_select (V := cellTyAt α.K D) hK hV (eval_fvar _ (loadEntry_h α.K D S.loadMd _ _ _) rfl)
      (eval_fvar _ (loadEntry_a α.K D S.loadMd _ _ _) rfl)))
  refine ⟨SemanticStore.update ρ₀.store x
      (cellVal α.K D ρ₀.factory (selectInterp ρ₀.factory.model _ _ m (α.key ρ₀.factory ia))), _,
    .call_sem ((S.load_inst htyArgs).2 rfl) (by rw [loadShape_body]; rfl) hce hb
      ⟨by simp [CallArg.getLhs],
        [cellVal α.K D ρ₀.factory (selectInterp ρ₀.factory.model _ _ m (α.key ρ₀.factory ia))], ?_,
          ?_, ?_⟩⟩
  · rw [loadShape_outputParams]; exact .read_some hwEnd rfl .read_none
  · exact .update_some (UpdateState.of_update hj) .update_none
  · exact .cons (valueOfStoredTy_ground (V := cellTyAt α.K D) hV hj _) .nil

include S in
/-- The gate of `MapHeap.Store`'s body holds at its entry store. -/
theorem store_blockWF {K D : Lambda.LMonoTy} (hK : K.IsGround) (hD : D.IsGround) {md : ShapeMd}
    {f : Expression.Factory} (hfac : f.factory = factory)
    (ia : Lambda.SortDenote f.model.tcInterp (keySort K f)) (b : Lambda.SortDenote f.model.tcInterp
      (cellSort K D f))
    (m : Lambda.SortDenote f.model.tcInterp (keySort K f) →
      Lambda.SortDenote f.model.tcInterp (cellSort K D f)) :
    BlockInitEnvWF params [Stmt.block "" (storeBodyAt K D md) #[]]
      ⟨storeEntry K D md (keyVal K f ia) (cellVal K D f b) (heapVal K D f m), f⟩ := by
  have hdef : (fun n => (storeEntry K D md (keyVal K f ia) (cellVal K D f b)
    (heapVal K D f m) n).isSome) =
      (fun n => decide (n = hOldId ∨ n = hId ∨ n = vId ∨ n = aId)) := by
    funext n
    rw [storeEntry_eq]
    by_cases ho : n = hOldId <;> by_cases hh : n = hId <;> by_cases hv : n = vId <;>
      by_cases ha : n = aId <;> simp_all
  have hdecl : params.declaredFuncs = fun _ => true := funext S.declaredFuncs
  refine BlockInitEnvWF.of_defUseOk (ρ := ⟨_, f⟩)
    (coreEvaluator_WellFormedSemanticEval _ (hfac ▸ S.heapFactory.boolNot))
    (fun n w hn => ?_) (fun n hn => ?_) (fun _ _ p hp => by simp [S.noPrefixIdents] at hp)
    (fun _ _ p hp => by simp [S.noPrefixIdents] at hp)
    (fun _ _ p hp => by simp [S.noPrefixBlockLabels] at hp)
    (by
      show Block.defUseWellFormed (fun n => (storeEntry K D md (keyVal K f ia) (cellVal K D f b)
        (heapVal K D f m) n).isSome) params.declaredFuncs
        [Stmt.block "" (storeBodyAt K D md) #[]] = true
      rw [hdef, hdecl]
      simp [Block.defUseWellFormed, Stmt.defUseWellFormed, wrAt, cvAt, mvAt, keyVarE,
        HasVarsImp.readVars, HasVarsImp.modifiedVars, HasVarsImp.definedVars, HasOpsImp.getOps,
        CmdExt.readVars, CmdExt.modifiedVars, CmdExt.definedVars, CmdExt.getOps, Cmd.getVars,
        Cmd.modifiedVars, Cmd.definedVars, Cmd.getOps, ExprOrNondet.getVars, HasFvars.getFvars,
        hOldId, hId, vId, aId])
    (fun _ _ => S.declaredFuncs _) (fun _ _ => S.declaredFuncs _) (fun ty hty => ?_)
    ⟨storeTyping K D, fun x ty hx => ?_, ?_⟩ (fun e he => ?_)
  · change storeEntry K D md _ _ _ n = some w at hn
    rw [storeEntry_eq] at hn
    repeat (first | (split at hn; · cases hn; rfl) | cases hn)
  · cases hn
  · cases hty
  · show ∃ w, storeEntry K D md _ _ _ x = some w ∧ _
    by_cases ha : x = aId
    · subst ha; simp only [storeTyping, ite_true, Option.some.injEq] at hx; subst hx
      exact ⟨keyVal K f ia, storeEntry_a _ _ _ _ _ _, rfl,
        congrArg some (toMonoTy_of_ground hK _).symm⟩
    · by_cases hv : x = vId
      · subst hv; simp only [storeTyping, ha, ite_true, ite_false, Option.some.injEq] at hx
        subst hx
        exact ⟨cellVal K D f b, storeEntry_v _ _ _ _ _ _, rfl,
          congrArg some (toMonoTy_of_ground (cellTyAt_isGround hK hD) _).symm⟩
      · by_cases hh : x = hId
        · subst hh; simp only [storeTyping, ha, hv, ite_true, ite_false, Option.some.injEq] at hx
          subst hx
          exact ⟨heapVal K D f m, storeEntry_h _ _ _ _ _ _, rfl,
            congrArg some (toMonoTy_of_ground (heapTyAt_isGround hK hD) _).symm⟩
        · by_cases ho : x = hOldId
          · subst ho
            simp only [storeTyping, ha, hv, hh, ite_true, ite_false, Option.some.injEq] at hx
            subst hx
            exact ⟨heapVal K D f m, storeEntry_old _ _ _ _ _ _, rfl,
              congrArg some (toMonoTy_of_ground (heapTyAt_isGround hK hD) _).symm⟩
          · simp [storeTyping, ha, hv, hh, ho] at hx
  · refine ⟨⟨annotates_of_forall ?_, trivial⟩, trivial⟩
    intro q hq
    simp only [HasTypedVarsImp.typedReadVars, CmdExt.typedReadVars, Cmd.getTypedVars,
      ExprOrNondet.getTypedVars, HasFvars.getTypedFvars, Expression.typedFvars,
      Lambda.LExpr.freeVars_read_identifier, Lambda.LExpr.freeVars_app, Lambda.LExpr.freeVars_op,
      List.filterMap_cons, List.filterMap_nil,
      Option.map_some, List.nil_append, List.cons_append, List.mem_cons,
      List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> simp [storeTyping, aId, hId, vId]
  · cases he

include S in
/-- **A call to `MapHeap.Store` is a local action**, under partial correctness: from a fragment
    that allocates the cell at the address `a` holds, `call MapHeap.Store(a, w, inout h)` at the
    ground type `D` has its precondition hold, and a call that finishes sets that cell of the
    heap to the value `w` holds, the fragment then holding that value's cell there.
    `store_call_local` adds that the call runs. -/
theorem store_call_local_partial {α : AddrKind} {D : Lambda.LMonoTy} (hD : D.IsGround)
  {a w : Expression.Ident}
    {tyArgs : Option (List Expression.Ty)} (htyArgs : tyArgs.getD [] = [.forAll [] α.K,
      .forAll [] D])
    {md : MetaData Expression} {P Q : HAssn α.A}
    (haddr : ∀ ρ H, P ρ H → ∃ ia, ρ.store a = some (α.addrVal ρ.factory ia) ∧ H ia ≠ none)
    (hval : ∀ ρ H, P ρ H → ∃ b, ρ.store w = some (cellVal α.K D ρ.factory b))
    (hpost : ∀ ρ H ia b σ' u, P ρ H → ρ.store a = some (α.addrVal ρ.factory ia) →
      ρ.store w = some (cellVal α.K D ρ.factory b) → UpdateState Expression ρ.store hId u σ' →
      Q { ρ with store := σ' }
        (H.write ia (cellOf ((cellHeap α D hD).unalloc ρ.factory) b))) :
    Separation.LocalTriple p.findProcByString? params (HeapAt (cellHeap α D hD) hId) factory
      P [Statement.call "MapHeap.Store" tyArgs (storeArgs α.K D a w) md] Q := by
  have hK := α.keyGround
  have hV := cellTyAt_isGround α.keyGround hD
  have hG := heapTyAt_isGround α.keyGround hD
  intro H Hf
  rw [← S.store_factory]
  refine Hoare.Procedure.call_of_contract p params "MapHeap.Store" _ md _ _
    (Hoare.Procedure.contractTriple_of_contractTripleTotal S.store_meets_contract_total)
    ?_ ?_ ?_ (fun _ _ _ _ _ _ _ =>
      Specification.axiomsBeforeProcedureDecl_of_noAxioms S.store_noAxioms _) ?_
  · -- Every run of `MapHeap.Store`'s body writes only `h`.
    intro proc hlk
    obtain rfl := (S.store_inst htyArgs).1 hlk
    refine Hoare.Procedure.bodyFrameFrom_of_bodyFrame params ?_
    exact Hoare.Procedure.bodyFrame_of_assign _ (storeShape_body α.K D _) (by
      rw [show ListMap.keys (storeShape α.K D S.storeMd).header.outputs = [hId] from by rfl]
      exact List.mem_singleton_self _)
  · -- Every run of `MapHeap.Store`'s body leaves `h` holding a heap.
    intro proc hlk
    obtain rfl := (S.store_inst htyArgs).1 hlk
    refine Hoare.Procedure.bodyOutputsTyped_of_assign _ (storeShape_body α.K D _)
      (storeShape_outputs α.K D _) fun σ fac u _ hin hev => ?_
    obtain ⟨wa, hwa, htca⟩ := Lambda.LExpr.denoteEval_defines hev aId
      (by simp)
    obtain ⟨wb, hwb, htcb⟩ := Lambda.LExpr.denoteEval_defines hev vId
      (by simp)
    obtain ⟨wh, hwh, htch⟩ := Lambda.LExpr.denoteEval_defines hev hId
      (by simp)
    obtain ⟨wa', hwa', htya⟩ := hin aId α.K (by simp [storeShape, ListMap.toList])
    obtain ⟨wb', hwb', htyb⟩ := hin vId (cellTyAt α.K D) (by simp [storeShape, ListMap.toList])
    obtain ⟨wh', hwh', htyh⟩ := hin hId (heapTyAt α.K D) (by simp [storeShape, ListMap.toList])
    change σ aId = _ at hwa'
    change σ vId = _ at hwb'
    change σ hId = _ at hwh'
    rw [hwa] at hwa'; cases hwa'
    rw [hwb] at hwb'; cases hwb'
    rw [hwh] at hwh'; cases hwh'
    obtain ⟨ia, hia⟩ := val_of_typed (f := fac) (s := α.K.substTyVars fac.tyVarVal) hwa htca
      (htya.trans (toMonoTy_of_ground α.keyGround _).symm)
    obtain ⟨b, hb⟩ := val_of_typed (f := fac) (s := cellSort α.K D fac) hwb htcb
      (htyb.trans (toMonoTy_of_ground hV _).symm)
    obtain ⟨m, hm⟩ := val_of_typed (f := fac) (s := (heapTyAt α.K D).substTyVars fac.tyVarVal) hwh
      htch (htyh.trans (toMonoTy_of_ground hG _).symm)
    obtain rfl := Option.some.inj (hev.symm.trans (eval_update (V := cellTyAt α.K D) hK hV
      (eval_fvar _ hm rfl) (eval_fvar _ hia rfl) (eval_fvar _ hb rfl)))
    exact toMonoTy_of_ground hG _
  · -- At the callee entry, `MapHeap.Store`'s precondition holds, as do the input and output typing
    -- and the gate of its body.
    intro ρ₀ proc σAO ⟨hfac, ⟨m, hh, hsel⟩, hext, hp⟩ _ hlk hce
    have hfc := hfac.trans S.store_factory
    obtain rfl := (S.store_inst htyArgs).1 hlk
    obtain ⟨ia, ha, hown⟩ := haddr ρ₀ H hp
    obtain ⟨b, hb⟩ := hval ρ₀ H hp
    obtain rfl := store_entry_vals hh ha hb hce
    rw [storeShape_body]
    simp only [Imperative.Body.isOpaque, Bool.false_eq_true, ↓reduceIte]
    refine ⟨⟨fun l c hmem world => .inl ⟨hfac, ?_⟩, hfac,
      fun id hid => ?_, fun id ty hmem => ?_, fun id ty hmem => ?_,
      Core.CallEntry.domIn_entryScope hce⟩,
      S.store_blockWF α.keyGround hD hfc (α.key ρ₀.factory ia) b m⟩
    · change Expression.eval ρ₀.factory (storeEntry α.K D _ _ _ _) c.expr = some (HasBool.ttVal _)
      rw [storeShape_pre_expr _ _ _ _ hmem]
      exact (eval_owned_cell (κ := cellHeap α D hD) (m := valueLoc)
        (ρ := ⟨storeEntry α.K D S.storeMd (α.addrVal ρ₀.factory ia) (cellVal α.K D ρ₀.factory b)
          (heapVal α.K D ρ₀.factory m), ρ₀.factory⟩)
        S.heapFactory hfc (storeEntry_h α.K D S.storeMd (α.addrVal ρ₀.factory ia)
          (cellVal α.K D ρ₀.factory b) _) hsel hext
        (eval_fvar _ (storeEntry_a α.K D S.storeMd _ (cellVal α.K D ρ₀.factory b)
          (heapVal α.K D ρ₀.factory m)) rfl)
        hown).2.2
    · rw [show ListMap.keys (storeShape α.K D S.storeMd).header.getInoutParams = [hId] from by rfl]
        at hid
      rw [List.mem_singleton] at hid
      subst hid
      exact (storeEntry_old α.K D S.storeMd (α.addrVal ρ₀.factory ia)
        (cellVal α.K D ρ₀.factory b) _).trans
        (storeEntry_h α.K D S.storeMd (α.addrVal ρ₀.factory ia) (cellVal α.K D ρ₀.factory b) _).symm
    · rw [show (storeShape α.K D S.storeMd).header.inputs.toList =
        [(aId, α.K), (vId, cellTyAt α.K D), (hId, heapTyAt α.K D)] from by rfl] at hmem
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨_, storeEntry_a α.K D S.storeMd (α.addrVal ρ₀.factory ia)
        (cellVal α.K D ρ₀.factory b)
          (heapVal α.K D ρ₀.factory m), toMonoTy_of_ground hK _⟩
      · exact ⟨_, storeEntry_v α.K D S.storeMd (α.addrVal ρ₀.factory ia)
        (cellVal α.K D ρ₀.factory b)
          (heapVal α.K D ρ₀.factory m), toMonoTy_of_ground hV _⟩
      · exact ⟨_, storeEntry_h α.K D S.storeMd (α.addrVal ρ₀.factory ia)
        (cellVal α.K D ρ₀.factory b)
          (heapVal α.K D ρ₀.factory m), toMonoTy_of_ground hG _⟩
    · rw [storeShape_outputs, List.mem_singleton, Prod.mk.injEq] at hmem
      obtain ⟨rfl, rfl⟩ := hmem
      exact ⟨_, storeEntry_h α.K D S.storeMd (α.addrVal ρ₀.factory ia) (cellVal α.K D ρ₀.factory b)
          (heapVal α.K D ρ₀.factory m), toMonoTy_of_ground hG _⟩
  · -- The write-back puts the written map into `h`.
    intro ρ₀ proc ρ' σ' σAO ⟨hfac, ⟨m, hh, hsel⟩, hext, hp⟩ _ hlk hpostC hout hρ' hce hfr hcx
    obtain ⟨σρ, fρ⟩ := ρ'
    simp only at hρ'
    subst hρ'
    have hfc := hfac.trans S.store_factory
    obtain rfl := (S.store_inst htyArgs).1 hlk
    obtain ⟨ia, ha, hown⟩ := haddr ρ₀ H hp
    obtain ⟨b, hb⟩ := hval ρ₀ H hp
    obtain rfl := store_entry_vals hh ha hb hce
    have hkeys : ListMap.keys (storeShape α.K D S.storeMd).header.outputs = [hId] := by rfl
    have ha' : σρ aId = some (α.addrVal ρ₀.factory ia) :=
      (storeFrame_at hfr (k := aId) (by rw [hkeys]; ids_ne)).trans
        (storeEntry_a α.K D S.storeMd _ _ _)
    have hb' : σρ vId = some (cellVal α.K D ρ₀.factory b) :=
      (storeFrame_at hfr (k := vId) (by rw [hkeys]; ids_ne)).trans
        (storeEntry_v α.K D S.storeMd _ _ _)
    have hold' : σρ hOldId = some (heapVal α.K D ρ₀.factory m) :=
      (storeFrame_at hfr (k := hOldId) (by rw [hkeys]; ids_ne)).trans
        (storeEntry_old α.K D S.storeMd _ _ _)
    rcases hpostC "written" _ (List.mem_singleton_self _) rfl ⟨fun _ => False⟩ with
      ⟨_, hex⟩ | ⟨hne, _⟩
    · change Expression.eval ρ₀.factory σρ _ = some (HasBool.ttVal ρ₀.factory) at hex
      rw [storeShape_post_expr _ _ _ _ (List.mem_singleton_self _)] at hex
      obtain ⟨u, hu, hutc⟩ := Lambda.LExpr.denoteEval_defines hex hId
        (by simp)
      obtain ⟨u', hu', huty⟩ := hout hId (heapTyAt α.K D) (by rw [storeShape_outputs]; simp)
      cases hu'.symm.trans hu
      obtain ⟨m₂, hm₂⟩ := val_of_typed (s := (heapTyAt α.K D).substTyVars ρ₀.factory.tyVarVal) hu
        hutc (huty.trans (toMonoTy_of_ground hG _).symm)
      have hwr := eval_update (m := valueLoc) (m₁ := valueLoc)
        (m₂ := valueLoc) (m₃ := valueLoc) (e := mvAt α.K D hOldId) (k := keyVarE α.K aId)
        (x := cvAt α.K D vId) (V := cellTyAt α.K D) hK hV (eval_fvar _ hold' rfl)
          (eval_fvar _ ha' rfl)
        (eval_fvar _ hb' rfl)
      have heq := eq_of_eval_eq_true hex (eval_fvar _ hm₂ rfl) hwr rfl
      rw [heq] at hm₂
      obtain ⟨_, vals, hRV, hUpd, -⟩ := hcx
      rw [storeShape_outputParams] at hRV
      cases hRV with
      | read_some hy' _ hRV2 =>
        cases hRV2
        cases hy'.symm.trans hm₂
        cases hUpd with
        | update_some hupd hUpd2 =>
          cases hUpd2
          have hupd' := hupd
          obtain ⟨_, hnew, _⟩ := hupd
          refine ⟨hfac, H.write ia (cellOf ((cellHeap α D hD).unalloc ρ₀.factory) b),
            fun k hk => ?_, ⟨_, hnew, funext fun k => ?_⟩, hpost ρ₀ H ia b σ' _ hp ha hb hupd'⟩
          · unfold Strata.Util.Heap.write
            rw [ite_eq_right (fun (hka : k = ia) => absurd (hka ▸ hk) hown)]; exact hk
          · rw [Strata.Util.Heap.overwrite_write hext hown, ← hsel]
            show cellOf _ (selectInterp _ _ _ _ _) = _
            classical
            rw [select_update _ (hfc ▸ S.heapFactory.update)]
            unfold Strata.Util.Heap.write heapOf
            by_cases hka : k = ia
            · simp only [hka, ↓reduceIte]
            · have hkey : α.key ρ₀.factory k ≠ α.key ρ₀.factory ia :=
                fun h => hka (α.key_inj _ h)
              simp only [hka, hkey, ↓reduceIte]
    · exact absurd hfac hne

include S in
/-- **A call to `MapHeap.Store` is a local action**: from a fragment that allocates the cell at the
    address `a` holds, `call MapHeap.Store(a, w,
      inout h)` at the addresses of `α` and the ground type `D` runs and sets that
    cell of the heap to the value `w` holds, and the fragment then holds that value's cell there. -/
theorem store_call_local {α : AddrKind} {D : Lambda.LMonoTy} (hD : D.IsGround)
  {a w : Expression.Ident}
    {tyArgs : Option (List Expression.Ty)} (htyArgs : tyArgs.getD [] = [.forAll [] α.K,
      .forAll [] D])
    {md : MetaData Expression} {P Q : HAssn α.A}
    (haddr : ∀ ρ H, P ρ H → ∃ ia, ρ.store a = some (α.addrVal ρ.factory ia) ∧ H ia ≠ none)
    (hval : ∀ ρ H, P ρ H → ∃ b, ρ.store w = some (cellVal α.K D ρ.factory b))
    (hpost : ∀ ρ H ia b σ' u, P ρ H → ρ.store a = some (α.addrVal ρ.factory ia) →
      ρ.store w = some (cellVal α.K D ρ.factory b) → UpdateState Expression ρ.store hId u σ' →
      Q { ρ with store := σ' }
        (H.write ia (cellOf ((cellHeap α D hD).unalloc ρ.factory) b))) :
    SeparationTotal.LocalTriple p.findProcByString? params (HeapAt (cellHeap α D hD) hId) factory
      P [Statement.call "MapHeap.Store" tyArgs (storeArgs α.K D a w) md] Q := by
  have hK := α.keyGround
  have hV := cellTyAt_isGround α.keyGround hD
  have hG := heapTyAt_isGround α.keyGround hD
  intro H Hf
  have hpart := S.store_call_local_partial hD htyArgs (md := md) haddr hval hpost H Hf
  rw [← S.store_factory] at hpart ⊢
  refine HoareTotal.cmd _ params _ _ _ (fun ρ₀ hpre _ => ?_) hpart
  -- The call runs: it enters `MapHeap.Store`, whose body runs, and writes back into `h`.
  obtain ⟨hfac, ⟨m, hh, hsel⟩, hext, hp⟩ := hpre
  obtain ⟨ia, ha, -⟩ := haddr ρ₀ H hp
  obtain ⟨b, hb⟩ := hval ρ₀ H hp
  have hce := store_callEntry (md := S.storeMd) hh ha hb
  obtain ⟨σEnd, evs, hbr⟩ : ∃ σEnd evs, CoreBodyExecE p.findProcByString?
      (storeShape α.K D S.storeMd).body ⟨storeEntry α.K D S.storeMd (α.addrVal ρ₀.factory ia)
        (cellVal α.K D ρ₀.factory b) (heapVal α.K D ρ₀.factory m), ρ₀.factory⟩ σEnd evs := by
    rw [storeShape_body]
    exact HoareTotal.Procedure.assignBody_run
      (eval_update (V := cellTyAt α.K D) hK hV (eval_fvar _
        (storeEntry_h α.K D S.storeMd _ _ _) rfl)
        (eval_fvar _ (storeEntry_a α.K D S.storeMd _ _ _) rfl)
        (eval_fvar _ (storeEntry_v α.K D S.storeMd _ _ _) rfl))
      (valueOfStoredTy_ground (V := heapTyAt α.K D) hG (storeEntry_h α.K D S.storeMd _ _ _) _)
  have hbr' := hbr
  rw [storeShape_body] at hbr'
  obtain ⟨u, hev, -, huEnd, -⟩ := Hoare.Procedure.assignBody_run_inv hbr'
  obtain rfl := Option.some.inj (hev.symm.trans
    (eval_update (V := cellTyAt α.K D) hK hV (eval_fvar _ (storeEntry_h α.K D S.storeMd _ _ _) rfl)
      (eval_fvar _ (storeEntry_a α.K D S.storeMd _ _ _) rfl)
      (eval_fvar _ (storeEntry_v α.K D S.storeMd _ _ _) rfl)))
  refine ⟨SemanticStore.update ρ₀.store hId
      (heapVal α.K D ρ₀.factory (updateInterp ρ₀.factory.model _ _ m (α.key ρ₀.factory ia) b)), _,
    .call_sem ((S.store_inst htyArgs).2 rfl) (by rw [storeShape_body]; rfl) hce hbr
      ⟨by simp [CallArg.getLhs],
        [heapVal α.K D ρ₀.factory (updateInterp ρ₀.factory.model _ _ m (α.key ρ₀.factory ia) b)],
          ?_, ?_, ?_⟩⟩
  · rw [storeShape_outputParams]; exact .read_some huEnd rfl .read_none
  · exact .update_some (UpdateState.of_update hh) .update_none
  · exact .cons (valueOfStoredTy_ground (V := heapTyAt α.K D) hG hh _) .nil

end PreludeProcs

end Core.Logic.SeparationUsingMapHeapPrelude

end -- public section
