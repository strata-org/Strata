/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.HeapLowering.Footprint
public import Strata.Transform.CoreTransform
import StrataDDM.Integration.Lean.HashCommands -- shake: keep
import Strata.Languages.Core.DDMTransform.Grammar
import Strata.Languages.Core.DDMTransform.Translate
meta import Strata.Languages.Core.HeapApi -- the `#guard` on `translateEmbedded`

/-! # Shared allocation-table helpers

The allocation table and footprint characteristic functions shared by the heap
representations, with the inlined allocation-site commands and the CFG hoisting of
their temporaries. The optional per-field pass builds on these helpers.
-/

namespace Core.Heap.Allocation
public section
open Lambda Imperative

/-- The allocation-table and footprint theory, as a self-contained block. Production
    consumes nothing from it: its NAMES feed only the drift `#guard` that pins
    `PerField.perFieldPrelude`'s literal (which bakes in dropping the block's own
    copies). The emitted definitions come from `ConcreteHeapSupport.supportDeclsBase`,
    where the allocation table is a Core `Map`, while this standalone proof copy keeps
    the arrow-table form (with its own `$__heap.store`) the Lean mirror proves over;
    the per-field pass further adjusts the support declarations (`splitSource` widens
    `$__heap.Alloc.grows` by the equal-components case). The bodies here are
    exercised by `StrataTest/Transform/HeapAllocationProof.lean` only. -/
private def allocationDDM : StrataDDM.Program :=
#strata
program Core;
// Forward declarations: the block type-checks standalone under the stock checker
// (HeapAllocationProof), where the elaboration registers no heap vocabulary.
type Tag;
type Ref;
const |Ref.null| : Ref;
function |Ref.tag|(r : Ref) : Tag;
function |$__heap.store|<K, V>(table : K -> V, i : K, value : V) : K -> V
{ fun k : K => if k == i then value else table(k) }
datatype $__heapAlloc () { |$__heap.MkAlloc|(members : Ref -> bool) };
function |$__heap.Alloc.allocated|(a : $__heapAlloc, r : Ref) : bool {
  r != Ref.null && (|$__heapAlloc..members!|(a))(r)
}
function |$__heap.Alloc.freshFor|(a : $__heapAlloc, t : Tag, r : Ref) : bool {
  r != Ref.null && Ref.tag(r) == t && !(|$__heapAlloc..members!|(a))(r)
}
function |$__heap.Alloc.mark|(a : $__heapAlloc, r : Ref) : $__heapAlloc {
  |$__heap.MkAlloc|(|$__heap.store|(|$__heapAlloc..members!|(a), r, true))
}
function |$__heap.Alloc.grows|(a0 : $__heapAlloc, a1 : $__heapAlloc) : bool {
  a0 == a1 ||
    (forall o : Ref :: |$__heap.Alloc.allocated|(a0,o) ==> |$__heap.Alloc.allocated|(a1,o))
}
// Ref.null is always unallocated, regardless of the membership either allocated set stores.
function |$__heap.Alloc.allocatesExactly|(a0 : $__heapAlloc, a1 : $__heapAlloc, r : Ref) : bool {
  r != Ref.null && !(|$__heapAlloc..members!|(a0))(r) &&
    |$__heap.store|(|$__heapAlloc..members!|(a1), Ref.null, false) ==
      |$__heap.store|(|$__heap.store|(|$__heapAlloc..members!|(a0), Ref.null, false), r, true)
}
type FieldId;
datatype Locs () { |$__heap.mkFootprint|(bits : Ref -> FieldId -> bool) };
function |Locs.mem|(L : Locs, o : Ref, k : FieldId) : bool {
  ((Locs..bits!(L))(o))(k)
}
function |Locs.none|() : Locs {
  |$__heap.mkFootprint|(fun o : Ref => fun k : FieldId => false)
}
function |Locs.at|(p : Ref, j : FieldId) : Locs {
  |$__heap.mkFootprint|(fun o : Ref => fun k : FieldId => o == p && k == j)
}
function |Locs.object|(p : Ref) : Locs {
  |$__heap.mkFootprint|(fun o : Ref => fun k : FieldId => o == p)
}
function |Locs.objs|(s : Map Ref bool, j : FieldId) : Locs {
  |$__heap.mkFootprint|(fun o : Ref => fun k : FieldId => s[o] && k == j)
}
function |Locs.union|(A : Locs, B : Locs) : Locs {
  |$__heap.mkFootprint|(fun o : Ref => fun k : FieldId => Locs.mem(A,o,k) || Locs.mem(B,o,k))
}
function |$__heap.Alloc.unallocated|(a : $__heapAlloc) : Locs {
  |$__heap.mkFootprint|(fun o : Ref => fun k : FieldId => !|$__heap.Alloc.allocated|(a,o))
}
function |$__heap.Alloc.unallocatedAt|(a : $__heapAlloc, j : FieldId) : Locs {
  |$__heap.mkFootprint|(fun o : Ref => fun k : FieldId => !|$__heap.Alloc.allocated|(a,o) && k == j)
}
#end

def allocationCore : List Decl := (translateEmbedded allocationDDM).1.decls

#guard (translateEmbedded allocationDDM).2.isEmpty

/-- The local name for one role at an inlined allocation site. -/
private def freshLocal (ordinal : Nat) (role : String) : CoreIdent :=
  ⟨genName ["new", toString ordinal, role], ()⟩

/-- Save the input tag before changing either output. Every source allocation
    result is a possible nondeterministic choice and marks exactly its own cell. -/
def chooseFresh (h : CoreIdent) (t : Expr) (r : CoreIdent) (md : MetaData Expression)
    (ordinal : Nat) (allocOf : Expr → Expr) (setAlloc : Expr → Expr → Expr) : List Command :=
  let tag := freshLocal ordinal "tag"
  let var (v : CoreIdent) : Expr := .read heapLoc v none
  let alloc := allocOf (var h)
  [.cmd (.init tag (.forAll [] tagTy) (.det t) md),
   .cmd (.set r .nondet md),
   .cmd (.assume (freshLocal ordinal "fresh").name
     (mkCall allocFreshFor [alloc, var tag, var r]) md),
   .cmd (.set h (.det (setAlloc (var h) (mkCall allocMark [alloc, var r]))) md)]

/-- Read a generated `Map` table: a Core `Map` select. -/
def tableRead (table key : Expr) : Expr := mkCall "select" [table, key]

/-- Write one key of a generated `Map` table: a Core `Map` update.
    (`allocationDDM` above keeps its own arrow-table `$__heap.store` for the
    standalone proof fixture; production tables are Core `Map`s.) -/
def tableWrite (table key value : Expr) : Expr :=
  mkCall "update" [table, key, value]

private def isLoopTemporary (x : CoreIdent) : Bool :=
  match x.name.splitOn NameMangling.monoDelim with
  | ["$__heap", "new", n, role] => n.toNat?.isSome && role == "tag"
  | ["$__heap", "$__table", n] => n.toNat?.isSome
  | ["$__heap", "crossRead", _, _, _] => true
  | _ => false

/-- Declare lowering temporaries outside CFG cycles. Their original initializers
    become assignments at the original program point, preserving tag evaluation,
    cross-reads and a separate nondeterministic choice on every visit to the block. -/
def hoistFreshInits (g : DetCFG) : DetCFG := Id.run do
  let cyclic := Imperative.CFG.cycleLabelsWith g.succMap g.labels
  if cyclic.isEmpty then return g
  let mut decls := #[]
  let mut blocks := #[]
  for (label, block) in g.blocks do
    if !cyclic.contains label then
      blocks := blocks.push (label, block)
      continue
    let mut cmds := #[]
    for cmd in block.cmds do
      if let .cmd (.init x ty value md) := cmd then
        if isLoopTemporary x then
          decls := decls.push (.cmd (.init x ty .nondet md))
          cmds := cmds.push (.cmd (.set x value md))
          continue
      cmds := cmds.push cmd
    blocks := blocks.push (label, { block with cmds := cmds.toList })
  return Transform.declareAtEntry { g with blocks := blocks.toList } decls.toList
    (genName ["entry"])

end
end Core.Heap.Allocation
