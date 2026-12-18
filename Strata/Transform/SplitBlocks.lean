/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Program
public import StrataDDM.Util.Graph.Tarjan

/-! # Splitting procedure blocks and recursive function blocks

Two Core-to-Core passes that split a block of declarations that may refer to each other in any
order into the strongly connected components of its references, each placed after the components
it refers to, all within the span of the original block. No other declaration moves.

- `Program.splitProcBlocks` splits each procedure block (a run of consecutive procedures with one
  block tag, `Procedure.blockField`) by the calls between its members: a component of two or more
  procedures becomes a procedure block tagged with its first member's name, and a component of one
  procedure becomes a procedure outside any block (a procedure may call itself).
- `Program.splitFuncBlocks` splits each recursive function block (`Decl.recFuncBlock`) by the
  references between its members' expressions: a component of two or more functions, or of one
  function that refers to itself, becomes a recursive function block, and a component of one
  function that does not refer to itself becomes a plain function (`Decl.func`) with no recursion
  mark and no termination measure. The axioms attached to the block are later declarations,
  which do not move, so they stay after its last part.

A block whose members form one component is left unchanged, and so is a block in which two
members have the same name. -/

public section

namespace Core
namespace SplitBlocks

/-- The strongly connected components of the graph on the nodes `0, …, n - 1` with an edge from
    each node `i` to each node of `succ i` below `n`, by Tarjan's algorithm. A component comes
    after every component it has an edge to, and lists its nodes in increasing order. -/
def sccsCalleesFirst (n : Nat) (succ : Nat → List Nat) : List (List Nat) :=
  let edges := (List.range n).flatMap fun i => ((succ i).filter (· < n)).map fun j => (j, i)
  (StrataDDM.OutGraph.tarjan (StrataDDM.OutGraph.ofEdges! n edges)).toList.map
    fun c => c.toList.map (·.val)

/-- The components of `sccsCalleesFirst n succ`, when they cover each node once and there are
    several; `none` otherwise. -/
def splitOrder? (n : Nat) (succ : Nat → List Nat) : Option (List (List Nat)) :=
  let comps := sccsCalleesFirst n succ
  if comps.length > 1 && comps.flatten.isPerm (List.range n) then some comps else none

/-- The position of each name of `names`, the first one for a repeated name. -/
def positions (names : List String) : Std.HashMap String Nat :=
  names.zipIdx.foldl (fun m (n, i) => if m.contains n then m else m.insert n i) {}

/-! ## Procedure blocks -/

/-- The procedure `d` with its block tag set to `tag`, or removed for `none`. -/
def retag (tag : Option String) : Decl → Decl
  | .proc q md =>
    let md := md.eraseAllElems Procedure.blockField
    .proc q (match tag with
      | some t => md.pushElem Procedure.blockField (.msg t)
      | none => md)
  | d => d

/-- The procedures of the component `c` of the run `run`, in the order of `c`: a procedure block
    tagged with its first member's name for two or more procedures, a procedure outside any block
    for one. -/
def procPart (run : List Decl) (c : List Nat) : List Decl :=
  let ds := c.filterMap (run[·]?)
  let tag := if ds.length > 1 then ds.head?.map (·.name.name) else none
  ds.map (retag tag)

/-- The procedures of the procedure block `run` split by the calls between them, callees first.
    The run is unchanged when its members form one component or two of them have one name. -/
def splitProcRun (run : List Decl) : List Decl :=
  let names := run.map (·.name.name)
  let pos := positions names
  let succ := fun i => match run[i]? with
    | some (.proc q _) => q.callSites.filterMap fun cs => pos.get? cs.procName
    | _ => []
  if names.Nodup then
    match splitOrder? run.length succ with
    | some comps => comps.flatMap (procPart run)
    | none => run
  else run

/-- `splitProcRun` applied to every procedure block of `ds`. -/
def splitProcBlocksIn : List Decl → List Decl
  | [] => []
  | d :: ds =>
    match d.procBlockTag? with
    | none => d :: splitProcBlocksIn ds
    | some t =>
      splitProcRun (d :: ds.takeWhile (·.procBlockTag? == some t)) ++
        splitProcBlocksIn (ds.dropWhile (·.procBlockTag? == some t))
termination_by ds => ds.length
decreasing_by
  all_goals first
    | exact Nat.lt_succ_self _
    | exact Nat.lt_succ_of_le (List.dropWhile_suffix _).length_le

/-! ## Recursive function blocks -/

/-- The names of the functions `f`'s expressions mention. -/
def funcRefs (f : Function) : List String :=
  f.exprs.flatMap fun e => (Lambda.LExpr.getOps e).map (·.name)

/-- The declaration of the component `fs` of a recursive function block with metadata `md`: a
    recursive function block for two or more functions, or for one function that mentions itself,
    and a plain function, with no recursion mark and no measure, otherwise. -/
def funcPart (md : Imperative.MetaData Expression) : List Function → Decl
  | [f] =>
    if (funcRefs f).contains f.name.name then .recFuncBlock [f] md
    else .func { f with isRecursive := false, measure := none } md
  | fs => .recFuncBlock fs md

/-- The recursive function block `fs` with metadata `md` split by the references between its
    members, callees first. The block is unchanged when its members form one component or two of
    them have one name. -/
def splitFuncBlock (fs : List Function) (md : Imperative.MetaData Expression) : List Decl :=
  let names := fs.map (·.name.name)
  let pos := positions names
  let succ := fun i => match fs[i]? with
    | some f => (funcRefs f).filterMap pos.get?
    | none => []
  if names.Nodup then
    match splitOrder? fs.length succ with
    | some comps => comps.map fun c => funcPart md (c.filterMap (fs[·]?))
    | none => [.recFuncBlock fs md]
  else [.recFuncBlock fs md]

/-- The declaration `d` split by `splitFuncBlock` when it is a recursive function block, and
    `d` itself otherwise. -/
def splitFuncDecl : Decl → List Decl
  | .recFuncBlock fs md => splitFuncBlock fs md
  | d => [d]

/-- `splitFuncBlock` applied to every recursive function block of `ds`. -/
def splitFuncBlocksIn (ds : List Decl) : List Decl :=
  ds.flatMap splitFuncDecl

end SplitBlocks

/-- **Split every procedure block of `p`** into the strongly connected components of the calls
    between its members, callees first, within the block's span (`SplitBlocks.splitProcRun`). -/
def Program.splitProcBlocks (p : Program) : Program :=
  { p with decls := SplitBlocks.splitProcBlocksIn p.decls }

/-- **Split every recursive function block of `p`** into the strongly connected components of
    the references between its members, callees first, within the block's span
    (`SplitBlocks.splitFuncBlock`). -/
def Program.splitFuncBlocks (p : Program) : Program :=
  { p with decls := SplitBlocks.splitFuncBlocksIn p.decls }

end Core

end -- public section
