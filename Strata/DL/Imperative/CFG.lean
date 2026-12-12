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
`Strata.DL.Imperative.CFGProps` proves the first two facts for a single root;
the case of several roots and the order are not proved. -/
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

/-- The labels that lie on a cycle: those reachable from the roots `labels` that
can leave and return to themselves. Computed for all labels at once, in time
linear in the size of `succs`, with Kosaraju's algorithm: a reverse postorder
(`reversePostorderFrom`), then a pass over the reversed edges, in that order,
collecting each strongly connected component. A label lies on a cycle iff its
component has at least two labels or it has a self-loop. -/
def cycleLabelsWith (succs : Std.HashMap String (List String)) (labels : List String) :
    Std.HashSet String := Id.run do
  let fuel := labels.length + succMapSize succs + 1
  let rpo := reversePostorderFrom succs labels
  -- Reversed edges between visited nodes.
  let mut preds : Std.HashMap String (List String) := {}
  for l in rpo do
    for s in succs.getD l [] do
      preds := preds.insert s (l :: preds.getD s [])
  -- In reverse postorder, flood each unassigned node's component over the
  -- reversed edges.
  let mut assigned : Std.HashSet String := {}
  let mut onCyc : Std.HashSet String := {}
  for root in rpo do
    if assigned.contains root then continue
    assigned := assigned.insert root
    let mut comp : List String := []
    let mut work : List String := [root]
    for _ in [0:fuel] do
      match work with
      | [] => break
      | u :: rest =>
        work := rest
        comp := u :: comp
        for p in preds.getD u [] do
          if !assigned.contains p then
            assigned := assigned.insert p
            work := p :: work
    let multi := match comp with
      | _ :: _ :: _ => true
      | _ => false
    for u in comp do
      if multi || (succs.getD u []).contains u then
        onCyc := onCyc.insert u
  return onCyc

end -- public section

end CFG
end Imperative
