/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Imperative.BasicBlock
import Std.Data.HashSet

/-! # CFG traversal and reachability (generic)

Successor/predecessor construction, reachability, depth-first ordering, and cycle
detection over a `CFG String (BasicBlock String CmdT P)`, generic in the command
type `CmdT`. These read only `blk.transfer`, so they are command-agnostic; `CmdT`
only shapes the input `CFG`. They do not depend on dominance, so any CFG analysis
that needs plain graph traversal can use them. Names are in the `Imperative.CFG`
namespace, so a function taking the CFG first can be called as `cfg.succMap`. -/

namespace Imperative
namespace CFG

public section

variable {P : PureExpr} {CmdT : Type}

/-- Predecessor map of labelled blocks, given each block's successors: for each
label, the labels that jump to it, most recent first, a label once per edge.
Every block label and every successor is a key. -/
def predMapWith {B : Type} (succs : B → List String) (blocks : List (String × B)) :
    Std.HashMap String (List String) := Id.run do
  let mut m : Std.HashMap String (List String) := {}
  for (l, _) in blocks do
    if !m.contains l then m := m.insert l []
  for (l, blk) in blocks do
    for s in succs blk do
      let cur := m.getD s []
      m := m.insert s (l :: cur)
  return m

/-- Successor map of labelled blocks, given each block's successors. Assumes
unique labels: for a repeated label, the last block wins. -/
def succMapWith {B : Type} (succs : B → List String) (blocks : List (String × B)) :
    Std.HashMap String (List String) :=
  blocks.foldl (fun m (l, blk) => m.insert l (succs blk)) {}

/-- Predecessor map: for each label, the labels that jump to it. Every block
label and every transfer target is a key, so the keys are exactly the labels
only when every target names a block. -/
def predMap (cfg : CFG String (BasicBlock String CmdT P)) :
    Std.HashMap String (List String) :=
  predMapWith (·.transfer.targets) cfg.blocks

/-- Successor map: each label ↦ its transfer successors. Assumes unique labels:
for a repeated label, the last block wins. -/
def succMap (cfg : CFG String (BasicBlock String CmdT P)) :
    Std.HashMap String (List String) :=
  succMapWith (·.transfer.targets) cfg.blocks

/-- A run of `g` can jump from the block labeled `u` to the label `v`: `v` is a branch target of
the block `u` names. -/
@[expose] def Jump (g : CFG String (BasicBlock String CmdT P)) (u v : String) : Prop :=
  ∃ b, g.blocks.lookup u = some b ∧ v ∈ b.transfer.targets

/-- The labels reachable in one or more steps from `start`, using a successor map
`succs` and a breadth-first search bound `fuel`. A search of at least the node
count reaches every such label. -/
def reachableSetFromSuccsWith (succs : Std.HashMap String (List String))
    (fuel : Nat) (start : String) : Std.HashSet String := Id.run do
  let seed := succs.getD start []
  let mut visited : Std.HashSet String := Std.HashSet.ofList seed
  let mut frontier : List String := seed
  for _ in [0:fuel] do
    let mut next : List String := []
    for l in frontier do
      for s in succs.getD l [] do
        if !visited.contains s then
          visited := visited.insert s
          next := s :: next
    frontier := next
  return visited

/-- Labels reachable from `cfg.entry` by following transfer successors, the
entry included. -/
def reachableLabels (cfg : CFG String (BasicBlock String CmdT P)) : Std.HashSet String :=
  (reachableSetFromSuccsWith cfg.succMap cfg.blocks.length cfg.entry).insert cfg.entry

/-- Is `l` reachable from `cfg.entry`? -/
def isReachable (cfg : CFG String (BasicBlock String CmdT P)) (l : String) : Bool :=
  cfg.reachableLabels.contains l

/-- Number of nodes plus twice the number of edges of the successor map `succs`.
Bounds the pops of a traversal that visits each node once and pushes each edge
at most once. -/
def succMapSize (succs : Std.HashMap String (List String)) : Nat :=
  succs.fold (init := 0) fun acc _ ss => acc + 1 + 2 * ss.length

/-- Given fuel, a work stack, a visited set and the result so far, runs the depth-first search of
`reversePostorderFrom` for at most that many steps (one per pop) and returns the result, each node
prepended as it finishes. The work stack holds `(label, finished?)`: a node's finish marker sits
below its children. A node already visited when popped is skipped. -/
def reversePostorderGo (succs : Std.HashMap String (List String)) :
    Nat → List (String × Bool) → Std.HashSet String → List String → List String
  | 0, _, _, rpo => rpo
  | _ + 1, [], _, rpo => rpo
  | fuel + 1, (l, true) :: rest, visited, rpo =>
    reversePostorderGo succs fuel rest visited (l :: rpo)
  | fuel + 1, (l, false) :: rest, visited, rpo =>
    if visited.contains l then
      reversePostorderGo succs fuel rest visited rpo
    else
      let visited := visited.insert l
      let kids := (succs.getD l []).filter fun s => succs.contains s && !visited.contains s
      reversePostorderGo succs fuel (kids.map (·, false) ++ (l, true) :: rest) visited rpo

/-- A reverse postorder of the nodes of `succs` reachable from `roots`: an
iterative depth-first search from each root in turn (`reversePostorderGo`),
prepending each node when it finishes. Only keys of `succs` are visited; a
successor that is not a key is not a node. Each node is expanded once, so the
result lists each key reachable from a root exactly once. Each step pops a root,
an entry pushed along an edge, or a node's finish marker, so
`roots.length + succMapSize succs + 1` steps drain the stack.
The search also orders components: if `w` and `r` are both listed, `w` reaches
`r`, and `r` does not reach `w`, then some node that reaches `w` and that `w`
reaches comes before `r`; so on a graph without cycles every listed node comes
before its successors.
`Strata.DL.Imperative.CFGProps` proves the first two facts for a single root, and
`Strata.DL.Imperative.CFGCyclesProps` proves them for several roots, with the order
(`reversePostorderFrom_nodup_mem`, `reversePostorderFrom_order`). -/
def reversePostorderFrom (succs : Std.HashMap String (List String))
    (roots : List String) : List String :=
  reversePostorderGo succs (roots.length + succMapSize succs + 1)
    ((roots.filter succs.contains).map (·, false)) {} []

/-- The nodes that `start` reaches in the graph `succs`, `start` included: the nodes of the
depth-first search from `start`. A successor that is not a key of `succs` is not a node, so it
is not included; a `start` that is not a key gives `{start}`. -/
def reachableFrom (succs : Std.HashMap String (List String)) (start : String) :
    Std.HashSet String :=
  (Std.HashSet.ofList (reversePostorderFrom succs [start])).insert start

namespace Kosaraju

/-- The reversed edges of `succs` out of the nodes of `rpo`: `l` is a predecessor of `s` in the
result when `l ∈ rpo` and `s` is a successor of `l`. -/
@[expose] def predsOf (succs : Std.HashMap String (List String)) (rpo : List String) :
    Std.HashMap String (List String) :=
  rpo.foldl (fun m l => (succs.getD l []).foldl (fun m s => m.insert s (l :: m.getD s [])) m) ∅

/-- One push of the flood: assign `p` and put it on the work list, unless it is assigned
already. The state is the assigned set and the work list. -/
@[expose] def pushStep (st : Std.HashSet String × List String) (p : String) :
    Std.HashSet String × List String :=
  if (!st.1.contains p) = true then (st.1.insert p, p :: st.2) else (st.1, st.2)

/-- The flood of one component over the reversed edges `preds`, for at most `fuel` steps: pop a
node off the work list, add it to the component, and push its unassigned predecessors. The
state is the assigned set, the component so far, and the work list. -/
@[expose] def floodGo (preds : Std.HashMap String (List String)) :
    Nat → Std.HashSet String × List String × List String →
      Std.HashSet String × List String × List String
  | 0, st => st
  | _ + 1, (a, c, []) => (a, c, [])
  | n + 1, (a, c, u :: rest) =>
    let r := (preds.getD u []).foldl pushStep (a, rest)
    floodGo preds n (r.1, u :: c, r.2)

/-- Mark the node `u` of the component `comp` when it lies on a cycle: when the component has
at least two nodes, or `u` has a self-loop. -/
@[expose] def markStep (succs : Std.HashMap String (List String)) (comp : List String)
    (oc : Std.HashSet String) (u : String) : Std.HashSet String :=
  if ((match comp with | _ :: _ :: _ => true | _ => false) || (succs.getD u []).contains u) = true
  then oc.insert u else oc

/-- One step of the outer loop, at `root`: unless `root` is assigned, flood its component and
mark the component's nodes that lie on a cycle. The state is the assigned set and the marked
set. -/
@[expose] def rootStep (succs preds : Std.HashMap String (List String)) (fuel : Nat)
    (st : Std.HashSet String × Std.HashSet String) (root : String) :
    Std.HashSet String × Std.HashSet String :=
  if st.1.contains root = true then st
  else
    let f := floodGo preds fuel (st.1.insert root, [], [root])
    (f.1, f.2.1.foldl (markStep succs f.2.1) st.2)

end Kosaraju

/-- The labels that lie on a cycle: the nodes reached from the roots `labels` that lie on a
cycle of two or more nodes or have a self-loop. Computed for all of them at once, in time
linear in the size of `succs`, with Kosaraju's algorithm: a reverse postorder `rpo` of the
search from `labels` (`reversePostorderFrom`); the reversed edges out of the nodes of `rpo`
(`Kosaraju.predsOf`); then, for each node of `rpo` in order that no earlier flood assigned, a
flood over the reversed edges that collects its strongly connected component
(`Kosaraju.rootStep`), whose nodes are on a cycle iff the component has two or more nodes or
the node has a self-loop. Each flood pops each node at most once, so
`labels.length + succMapSize succs + 1` steps are enough. -/
def cycleLabelsWith (succs : Std.HashMap String (List String)) (labels : List String) :
    Std.HashSet String :=
  let fuel := labels.length + succMapSize succs + 1
  let rpo := reversePostorderFrom succs labels
  (rpo.foldl (Kosaraju.rootStep succs (Kosaraju.predsOf succs rpo) fuel) (∅, ∅)).2

end -- public section

end CFG
end Imperative
