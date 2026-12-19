/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.HeapApi
public import Strata.Languages.Core.Factory
import Strata.DL.Lambda.LExprWF
import all Strata.DL.Lambda.FactoryProps

/-! # Footprint observations in the split representation

Rewrite `Locs` observations — membership, subset, and footprint equality — into
pointwise formulas over the constructors' characteristic functions, and materialize
constructed footprint tables at their program points so no table-valued lambda
reaches the solver. -/

namespace Core.Heap.Footprint
public section
open Lambda

/-- A Core map lookup `m[k]`. -/
private def mkSelect (m k : Expr) : Expr := LExpr.mkApp heapLoc mapSelectOp [m, k]

private def same (a b : Expr) : Expr := .eq heapLoc a b

private def unallocated (observer : String) (state object : Expr) : Expr :=
  LExpr.mkApp heapLoc boolNotOp [mkCall observer [state, object]]

private def call? (e : Expr) : Option (String × List Expr) :=
  match getLFuncCall e with
  | (.op _ id _, args) => some (id.name, args)
  | _ => none

/-- Each argument of a recognized function call is smaller than the whole call expression. -/
private theorem callArgsSmaller {e : Expr} {op : String} {args : List Expr}
    (h : call? e = some (op, args)) : ∀ a ∈ args, a.sizeOf < e.sizeOf := by
  unfold call? at h
  split at h
  · rename_i heq
    cases h
    exact getLFuncCall_smaller heq
  · cases h

def member (l o k : Expr) : Expr :=
  match _hcall : call? l with
  | some ("Locs.none", []) => .false heapLoc
  | some ("Locs.at", [p, j]) => allOf [same p o, same j k]
  | some ("Locs.object", [p]) => same o p
  | some ("Locs.objs", [s, j]) => allOf [same j k, mkSelect s o]
  | some ("Locs.union", [a, b]) => anyOf [member a o k, member b o k]
  | some ("Locs.unallocated", [h]) => unallocated Op.allocated.name h o
  | some ("Locs.unallocatedAt", [h, j]) => allOf [same k j, unallocated Op.allocated.name h o]
  | some (allocUnallocatedAt, [a, j]) => allOf [same k j, unallocated allocAllocated a o]
  | some (allocUnallocated, [a]) => unallocated allocAllocated a o
  | _ => mkCall "Locs.mem" [l, o, k]
termination_by l.sizeOf
decreasing_by all_goals exact callArgsSmaller _hcall _ (by simp)

/-- Compile inclusion against the concrete membership predicate, introducing only
    indices not already fixed by a footprint constructor. -/
private def subset (a b : Expr) : Expr :=
  if a == b then .true heapLoc else
  let implies (x y : Expr) := LExpr.mkApp heapLoc boolImpliesOp [x, y]
  let all (n : String) (t : LMonoTy) (body : Expr) :=
    LExpr.quant heapLoc .all n (some t) (LExpr.noTrigger heapLoc) body
  match _hcall : call? a with
  | some ("Locs.none", []) => .true heapLoc
  | some ("Locs.at", [o, k]) => member b o k
  | some ("Locs.union", [l, r]) => allOf [subset l b, subset r b]
  | some ("Locs.object", [o]) =>
    match call? b with
    | some ("Locs.object", [q]) => same o q
    | _ => all "k" fieldIdTy (member (LExpr.liftBVars 1 b) (LExpr.liftBVars 1 o) (.bvar heapLoc 0))
  | some ("Locs.objs", [s, k]) =>
    let o := LExpr.bvar heapLoc 0
    all "o" refTy (implies (mkSelect (LExpr.liftBVars 1 s) o)
      (member (LExpr.liftBVars 1 b) o (LExpr.liftBVars 1 k)))
  | _ =>
    let o := LExpr.bvar heapLoc 1
    let k := LExpr.bvar heapLoc 0
    all "o" refTy (all "k" fieldIdTy (implies (member (LExpr.liftBVars 2 a) o k)
      (member (LExpr.liftBVars 2 b) o k)))
termination_by a.sizeOf
decreasing_by all_goals exact callArgsSmaller _hcall _ (by simp)

inductive Cell where
  | object (o : Expr)
  | atLocation (o k : Expr)

def finite (l : Expr) : Option (List Cell) :=
  match _hcall : call? l with
  | some ("Locs.none", []) => some []
  | some ("Locs.at", [o, k]) => some [.atLocation o k]
  | some ("Locs.object", [o]) => some [.object o]
  | some ("Locs.union", [a, b]) => do return (← finite a) ++ (← finite b)
  | _ => none
termination_by l.sizeOf
decreasing_by all_goals exact callArgsSmaller _hcall _ (by simp)

/-- At a fixed object, the mask either permits the whole row or permits a finite
    collection of field IDs. `fields` records the condition under which each ID is
    allowed. Other masks use the general pointwise frame. All expressions
    and the object are in the caller's binder context. -/
structure RowMask where
  whole : List Expr := []
  fields : List (Expr × Expr) := []
  deriving Inhabited

def rowMask? (l o : Expr) : Option RowMask :=
  match _hcall : call? l with
  | some ("Locs.none", []) => some {}
  | some ("Locs.object", [p]) => some { whole := [same o p] }
  | some ("Locs.at", [p,k]) => some { fields := [(same o p, k)] }
  | some ("Locs.objs", [m,k]) => some { fields := [(mkSelect m o, k)] }
  | some ("Locs.unallocated", [h]) => some { whole := [unallocated Op.allocated.name h o] }
  | some (allocUnallocated, [a]) => some { whole := [unallocated allocAllocated a o] }
  | some ("Locs.unallocatedAt", [h,k]) =>
    some { fields := [(unallocated Op.allocated.name h o, k)] }
  | some (allocUnallocatedAt, [a,k]) => some { fields := [(unallocated allocAllocated a o, k)] }
  | some ("Locs.union", [a,b]) => do
    let left ← rowMask? a o
    let right ← rowMask? b o
    return { whole := left.whole ++ right.whole, fields := left.fields ++ right.fields }
  | _ => none
termination_by l.sizeOf
decreasing_by all_goals exact callArgsSmaller _hcall _ (by simp)

/-- Equality of two unallocated masks is equality of their allocation memberships.
    Field IDs are inhabited, so testing the mask at one field observes each object’s membership. -/
private def unallocatedState? (e : Expr) : Option (String × Expr) :=
  match call? e with
  | some ("Locs.unallocated", [h]) => some (Op.allocated.name, h)
  | some (allocUnallocated, [a]) => some (allocAllocated, a)
  | _ => none

/-- Two inventories are the same when they agree on every reference. Lift the
    state expressions under the fresh reference binder. -/
private def sameInventory (opA : String) (a : Expr) (opB : String) (b : Expr) : Expr :=
  let o := LExpr.bvar heapLoc 0
  let live (op : String) (state : Expr) := mkCall op [LExpr.liftBVars 1 state, o]
  .quant heapLoc .all "o" (some refTy) (LExpr.noTrigger heapLoc) (same (live opA a) (live opB b))

private def isConstructor (e : Expr) : Bool :=
  match call? e with
  | some ("Locs.none", []) | some ("Locs.object", [_]) | some ("Locs.at", [_, _])
  | some ("Locs.objs", [_, _]) | some ("Locs.union", [_, _])
  | some (allocUnallocated, [_]) | some (allocUnallocatedAt, [_, _])
  | some ("Locs.unallocated", [_]) | some ("Locs.unallocatedAt", [_, _]) => true
  | _ => false

/-- A footprint constructor built from total operations only: a partial client
    function inside it could not be evaluated early. -/
private def totalConstructor (e : Expr) : Bool :=
  isConstructor e && (LExpr.getOps e).all (fun op =>
    ["Locs.none", "Locs.object", "Locs.at", "Locs.objs", "Locs.union", "Ref.null", "Field.id",
     "Locs.unallocated", "Locs.unallocatedAt", allocUnallocated, allocUnallocatedAt
    ].contains op.name)

/-- Compare footprints by their members. Source extensionality makes this equivalence valid in both
    polarities. The binders range over locations, never over heap inventories. -/
private def sameMembers (a b : Expr) : Expr :=
  let o := LExpr.bvar heapLoc 1
  let k := LExpr.bvar heapLoc 0
  let atLocation (e : Expr) := member (LExpr.liftBVars 2 e) o k
  .quant heapLoc .all "o" (some refTy) (LExpr.noTrigger heapLoc)
    (.quant heapLoc .all "k" (some fieldIdTy) (LExpr.noTrigger heapLoc)
      (same (atLocation a) (atLocation b)))

/-- Initialize a footprint table by its cells at this program point. The constructor's
    characteristic function witnesses existence, and pointwise equality fixes the whole table.
    This avoids lifting its lambda into a solver axiom over every possible constructor input. -/
private def initTable (cmd : Command) : List Command := Id.run do
  let .cmd (.init x ty (.det rhs) md) := cmd | return [cmd]
  unless ty.toMonoType? == some locsTy && totalConstructor rhs &&
      !(LExpr.freeVars rhs).any (fun (v, _) => v == x) do return [cmd]
  let table := LExpr.read heapLoc x (some locsTy)
  return [.cmd (.init x ty .nondet md),
    .cmd (.assume (genName ["footprint", x.name]) (sameMembers table rhs) md)]

/-- Initialize any constructed footprint table at the command that uses it (the
    split maps this over every lowered command; a call is the case that needs it).
    Hoist only constructors over total operations: evaluating a partial client function
    early could move its precondition outside a guard. Never hoist out of a binder. -/
def materialize (cmd : Command) : StateM Nat (List Command) := do
  if let initial@(_ :: _ :: _) := initTable cmd then return initial
  let md := (Imperative.Stmt.cmd cmd).getMetaData
  let extract (e : Expr) : StateM Nat (Expr × List Command) :=
    LExpr.Traversal.applyOnceDFSM .preorder (fun sub => do
      if sub matches .quant .. | .abs .. then return (some sub, [])
      unless totalConstructor sub do return (none, [])
      let n ← get
      set (n + 1)
      -- The `$__` part keeps the name apart from every heap component
      -- `$__heap#<heap>#<field>`: no client heap name starts with `$__`.
      let x : CoreIdent := ⟨genName ["$__table", toString n], ()⟩
      let table := LExpr.read heapLoc x (some locsTy)
      let init := initTable (.cmd (.init x (.forAll [] locsTy) (.det sub) md))
      return (some table, init)) e
  let transform (e : Expr) : StateM (Nat × List Command) Expr := do
    let (n, before) ← get
    let ((e, cmds), next) := (extract e).run n
    set (next, before ++ cmds)
    return e
  let (cmd, next, before) := (Command.mapExprM transform cmd).run (← get, [])
  set next
  return before ++ [cmd]

/-- Rewrite an observation after its subterms have been lowered. Builders remain available
    for static effect analysis and for clients that pass a location set as a value. -/
def rewrite (e : Expr) : Expr := Id.run do
  if let .eq _ a b := e then
    if totalConstructor a && a.beqIgnoringMetadataFast b then return .true heapLoc
    if let some (opA, hA) := unallocatedState? a then
      if let some (opB, hB) := unallocatedState? b then
        return sameInventory opA hA opB hB
    if isConstructor a || isConstructor b then
      return sameMembers a b
  -- `grows` is pointwise inclusion. Mutual inclusion is pointwise equality, which
  -- gives the solver one reference witness shared by both membership observations.
  if let (.op _ op _, [left,right]) := getLFuncCall e then
    if op == (@boolAndFunc CoreLParams).name then
      if let some (g, [a,b]) := call? left then
        if let some (g', [b',a']) := call? right then
          if g == g' && a.beqIgnoringMetadataFast a' && b.beqIgnoringMetadataFast b' then
            if g == "Heap.grows" then return sameInventory Op.allocated.name a Op.allocated.name b
            if g == allocGrows then return sameInventory allocAllocated a allocAllocated b
  return match call? e with
  | some ("Locs.union", [a, b]) =>
    if a == b || call? b == some ("Locs.none", []) then a
    else if call? a == some ("Locs.none", []) then b
    else e
  | some ("Locs.mem", [l, o, k]) => member l o k
  | some ("Locs.subset", [a, b]) => subset a b
  | _ => e

end
end Core.Heap.Footprint
