/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Imperative.CFG
public import Strata.DL.Imperative.CFGProps
public import Strata.Util.Name
import Std.Data.HashSet

/-! # CFG dominator analysis (generic)

Dominator computation over a `CFG String (BasicBlock String CmdT P)`, generic in
the command type `CmdT`. The analysis reads only `blk.transfer`, so it is
command-agnostic; `CmdT` only shapes the input `CFG`. The generic graph
traversal it builds on (`predMap`, `succMap`, `reversePostorderFrom`) lives in
`Strata.DL.Imperative.CFG`; this file adds only the dominance layer. The entry
points (`computeIdoms`, `dominatorsOfIdoms`, `computeDominators`, and the
post-dominator analysis `computePostIdoms`) are in `Imperative.CFG`, so they
read as `cfg.computeDominators`; so is `idomsFrom` (the algorithm on any
successor and predecessor maps). The other helpers are in
`Imperative.CFG.Dom`. The loops of a header are `naturalLoop`, from its back edges
(`backEdges`).
The dominator map numbers the dominator tree, so `dominates` answers a query from
the numbers in constant time; `computeIdomsDag` is the one-pass computation for
acyclic graphs. `CFGDominatorsTest` compares them with the textbook fixpoint on
random graphs.

`computeDominators` computes true dominance. In a CFG whose labels are unique and
include the entry, for a label `b` that the entry reaches,
`dominates computeDominators a b = true` exactly when every walk from the entry
to `b` visits `a`: `computeDominators_correct` (in
`Strata.DL.Imperative.CFGDominatorsCorrect`) proves it, and `domSound` proves
`DomSound`, the direction the CFG type checker relies on. The proof has two
parts. `computeIdomsCorrect_holds` (in `Strata.DL.Imperative.CFGDominatorsProps`)
proves `ComputeIdomsCorrectFor` for every graph: for a reachable `b`, the
immediate-dominator chain of `b` in `computeIdoms` lists exactly the labels that
every walk from the entry to `b` visits. The fixpoint `idomsFrom` seeds each
update with the node's current immediate dominator, where Cooper, Harvey and
Kennedy's update starts from its first processed predecessor; `idomsFrom_correct`
proves the result exact within the pass limit (the length of the reverse
postorder, plus one) all the same. `dominatorsOfIdoms_dominates_iff` then proves
that the numbering of `dominatorsOfIdoms` answers `dominates a b` for a reachable
`b` with the ancestor relation of that tree. The differential test
`CFGDominatorsTest` also compares `computeDominators` with the textbook
set-dataflow fixpoint on the blocks the entry reaches, in many random graphs
(irreducible ones, with self-loops, unreachable blocks and an entry that is a
loop header, included), and
`CFGIdomsFromTest.lean` tests `idomsFrom` on an irreducible graph and against
dominance computed from its definition, on pseudo-random graphs and their
reversals.

The checks `checkDomScoped` and `checkInitsIncomparable` query `computeDominators`, so they
decide true dominance.

Proof debt. That `computePostIdoms` computes post-dominance is unproved.
Target: rung 4 (Lean proof): `computePostIdoms` computes post-dominance.
Fallback: the differential test of `computePostIdoms` in `SymExecCFGTest`. -/

namespace Imperative
namespace CFG
namespace Dom

public section


/-- Move `x` up its immediate-dominator chain, at most `fuel` steps, while its reverse-postorder
number exceeds `bound`. -/
def climb (idom : Std.HashMap String String) (rpoNum : Std.HashMap String Nat) :
    Nat → String → Nat → String
  | 0, x, _ => x
  | fuel + 1, x, bound =>
    if rpoNum.getD x 0 > bound then climb idom rpoNum fuel (idom.getD x x) bound else x

/-- The finger walk of `idomIntersect`: at most `rounds` rounds, each climb at most `fuel` steps. -/
def intersectGo (idom : Std.HashMap String String) (rpoNum : Std.HashMap String Nat)
    (fuel : Nat) : Nat → String → String → String
  | 0, f1, _ => f1
  | rounds + 1, f1, f2 =>
    if f1 == f2 then f1
    else
      let f1' := climb idom rpoNum fuel f1 (rpoNum.getD f2 0)
      let f2' := climb idom rpoNum fuel f2 (rpoNum.getD f1' 0)
      intersectGo idom rpoNum fuel rounds f1' f2'

/-- Walk two nodes up their immediate-dominator chains to their common ancestor,
using reverse-postorder numbers as the "finger" (a node with a larger RPO number
is deeper, so it is advanced up via `idom` until the fingers meet). `idom` must
already be defined for every node on both chains; `rpoNum` gives each node's
index in the reverse-postorder. Fuel-bounded by the node count on each inner
walk, so it is total. This is the Cooper-Harvey-Kennedy intersection. -/
def idomIntersect (idom : Std.HashMap String String)
    (rpoNum : Std.HashMap String Nat) (fuel : Nat) : String → String → String :=
  intersectGo idom rpoNum fuel fuel

/-- The dominators of every block, as the pre/post numbers of the dominator tree:
a reachable block maps to an interval, and `a` dominates `b` exactly when `a`'s
interval contains `b`'s. An unreachable block maps to the interval
`(n, 0)`, with `n` above every pre-number: it lies inside every interval and
contains only unreachable blocks, so every block dominates it. See
`dominatorsOfIdoms`. -/
abbrev DomMap := Std.HashMap String (Nat × Nat)

/-- Does `a` dominate `b` in the computed map? A label the map does not have is
dominated by nothing and dominates nothing. -/
def dominates (dom : DomMap) (a b : String) : Bool :=
  match dom.get? a, dom.get? b with
  | some (ia, oa), some (ib, ob) => ia ≤ ib && ob ≤ oa
  | _, _ => false

end -- public section

end Dom

public section

variable {P : PureExpr} {CmdT : Type}

/-- The common ancestor of an accumulated candidate (if any) and `p`. -/
def Dom.meet (idom : Std.HashMap String String) (rpoNum : Std.HashMap String Nat) (fuel : Nat)
    (acc : Option String) (p : String) : String :=
  match acc with
  | none => p
  | some cur => Dom.idomIntersect idom rpoNum fuel cur p

/-- The new immediate dominator of a node: the common ancestor, by `idomIntersect`, of its
current one (`start`) and of its predecessors that already have one. -/
def Dom.candidate (idom : Std.HashMap String String) (rpoNum : Std.HashMap String Nat)
    (fuel : Nat) (start : Option String) (ps : List String) : Option String :=
  ps.foldl (fun acc p =>
    if idom.contains p then some (Dom.meet idom rpoNum fuel acc p) else acc) start

/-- One step of a pass, at node `l`: unless `l` is `root`, it takes its candidate, and the flag
records a change. -/
def Dom.passStep (preds : Std.HashMap String (List String)) (root : String)
    (rpoNum : Std.HashMap String Nat) (fuel : Nat)
    (st : Std.HashMap String String × Bool) (l : String) : Std.HashMap String String × Bool :=
  if l == root then st
  else
    match Dom.candidate st.1 rpoNum fuel st.1[l]? (preds.getD l []) with
    | none => st -- no idom yet, and no predecessor has one
    | some ni => if st.1[l]? == some ni then st else (st.1.insert l ni, true)

/-- One pass of the fixpoint over `rpo`: each node other than `root` takes its candidate; the
flag says whether anything changed. -/
def Dom.pass (preds : Std.HashMap String (List String)) (root : String)
    (rpoNum : Std.HashMap String Nat) (fuel : Nat) (rpo : List String)
    (idom : Std.HashMap String String) : Std.HashMap String String × Bool :=
  rpo.foldl (Dom.passStep preds root rpoNum fuel) (idom, false)

/-- At most `n` passes, stopping after one that changes nothing. -/
def Dom.passes (preds : Std.HashMap String (List String)) (root : String)
    (rpoNum : Std.HashMap String Nat) (fuel : Nat) (rpo : List String) :
    Nat → Std.HashMap String String → Std.HashMap String String
  | 0, idom => idom
  | n + 1, idom =>
    let (idom', changed) := Dom.pass preds root rpoNum fuel rpo idom
    if changed then Dom.passes preds root rpoNum fuel rpo n idom' else idom'

/-- The immediate dominators of the nodes reachable from `root` in the graph whose successor
map is `succs` and whose predecessor map is `preds` (the same edges reversed), via the
Cooper-Harvey-Kennedy algorithm. Returns the reachable nodes in reverse postorder (`root`
first) and a map from each to its immediate dominator (`root` maps to itself). Unreachable
nodes are absent from both. Only keys of `succs` are nodes (`reversePostorderFrom`).

    The idoms are computed by a reverse-postorder fixpoint (`Dom.passes`): a node's
    new idom is the common idom-chain ancestor of its current idom and of its
    predecessors that already have one. (Cooper, Harvey and Kennedy seed from the
    first such predecessor instead; starting from the current idom means that once a
    node has an idom, each later update moves it to an ancestor or leaves it, which a
    proof of correctness needs.)
    In reverse postorder every dominator of a node precedes it, so walking the
    returned list visits each node after its parent in the dominator tree. -/
def idomsFrom (succs preds : Std.HashMap String (List String)) (root : String) :
    List String × Std.HashMap String String :=
  let rpo := reversePostorderFrom succs [root]
  let rpoNum : Std.HashMap String Nat := rpo.zipIdx.foldl (fun m (l, i) => m.insert l i) {}
  let fuel := rpo.length + 1
  (rpo, Dom.passes preds root rpoNum fuel rpo fuel (Std.HashMap.emptyWithCapacity.insert root root))

/-- The immediate dominators of an acyclic graph, from its nodes in topological
    order (entry first, every node after all its predecessors) and its
    predecessor map. The entry maps to itself; a node in `order` that is
    unreachable from the entry is absent.

    One pass suffices, since each node's predecessors are final when it is
    reached. A node's idom is the common ancestor, in the tree built so far, of
    its predecessors. To find a common ancestor in logarithmic time whatever the
    shape of the tree, each node keeps its depth and a skip pointer to an
    ancestor (the skew-binary jump pointers of Myers). The fixpoint of
    `idomsFrom` re-climbs a node's whole chain for each predecessor, which
    is quadratic for a join with many predecessors and a shallow idom.

    Contract: on an acyclic graph, each reachable node maps to its immediate
    dominator. Passification (`PassiveVCGen.passifyWith`) relies on it in two ways:
    the variables it reconciles at a join (written since the join's `since` bound) and
    the path facts it takes from a block's dominator need only some dominator, while
    its test of a variable declared below the join's dominator (`declaredBelow`) needs
    the immediate one. -/
def computeIdomsDag (order : List String) (preds : Std.HashMap String (List String))
    (entry : String) : Std.HashMap String String := Id.run do
  let fuel := 2 * order.length + 2
  let mut idom : Std.HashMap String String := Std.HashMap.emptyWithCapacity.insert entry entry
  let mut depth : Std.HashMap String Nat := Std.HashMap.emptyWithCapacity.insert entry 0
  let mut jump : Std.HashMap String String := Std.HashMap.emptyWithCapacity.insert entry entry
  for l in order do
    if l == entry then continue
    let mut cur : Option String := none
    for p in preds.getD l [] do
      if idom.contains p then
        match cur with
        | none => cur := some p
        | some c =>
          let mut a := c
          let mut b := p
          for _ in [0:fuel] do
            if a == b then break
            if depth.getD a 0 < depth.getD b 0 then
              let t := a; a := b; b := t
            if depth.getD a 0 > depth.getD b 0 then
              -- Bring the deeper one up to the other's depth: its skip pointer when
              -- that does not pass the depth, otherwise its parent.
              let j := jump.getD a a
              if depth.getD j 0 ≥ depth.getD b 0 then a := j else a := idom.getD a a
            else
              -- At one depth the skip pointers are at one depth too (a pointer's
              -- depth depends on the node's depth alone). Different targets mean
              -- the common ancestor is above them, so both jump; equal ones mean
              -- it is at or below them, so both take their parents.
              let ja := jump.getD a a
              let jb := jump.getD b b
              if ja != jb then
                a := ja
                b := jb
              else
                a := idom.getD a a
                b := idom.getD b b
          cur := some a
    if let some r := cur then
      let j := jump.getD r r
      let jj := jump.getD j j
      let dr := depth.getD r 0
      idom := idom.insert l r
      depth := depth.insert l (dr + 1)
      jump := jump.insert l
        (if dr - depth.getD j 0 == depth.getD j 0 - depth.getD jj 0 then jj else r)
  return idom

/-- The dominator tree of the reachable nodes (`idomsFrom` from the entry over the transfer
edges). Returns the reachable labels in reverse postorder (entry first) and a map from each
reachable label to its immediate dominator (the entry maps to itself). Unreachable labels are
absent from both. -/
def computeIdoms (cfg : CFG String (BasicBlock String CmdT P)) :
    List String × Std.HashMap String String :=
  idomsFrom cfg.succMap cfg.predMap cfg.entry

/-- The dominator map built from `idoms`, the reverse postorder and immediate
dominators that `computeIdoms cfg` returns: a depth-first numbering of the
dominator tree. A reachable block maps to its pre/post interval, so one block
dominates another exactly when its interval contains the other's (`Dom.dominates`);
an unreachable block maps to `(n, 0)` for `n` above every pre-number, so every
block dominates it. The map takes linear time and space, and answers a query in
constant time. -/
def dominatorsOfIdoms (cfg : CFG String (BasicBlock String CmdT P))
    (idoms : List String × Std.HashMap String String) : Dom.DomMap := Id.run do
  let (rpo, idom) := idoms
  let mut kids : Std.HashMap String (Array String) := {}
  for l in rpo do
    if l != cfg.entry then
      let p := idom.getD l cfg.entry
      kids := kids.insert p ((kids.getD p #[]).push l)
  let mut tin : Std.HashMap String Nat := Std.HashMap.ofList [(cfg.entry, 0)]
  let mut iv : Dom.DomMap := {}
  let mut stack : Array (String × Nat) := #[(cfg.entry, 0)]
  let mut clock := 1
  -- Each step pushes a child or pops a node, so 2 steps per block suffice.
  for _ in [0:2 * rpo.length + 2] do
    match stack.back? with
    | none => break
    | some (n, i) =>
      let ks := kids.getD n #[]
      if h : i < ks.size then
        stack := stack.pop.push (n, i + 1)
        tin := tin.insert ks[i] clock
        clock := clock + 1
        stack := stack.push (ks[i], 0)
      else
        iv := iv.insert n (tin.getD n 0, clock)
        clock := clock + 1
        stack := stack.pop
  for l in cfg.labels do
    if !iv.contains l then
      iv := iv.insert l (clock + 1, 0)
  return iv

/-- Dominator analysis via the Cooper-Harvey-Kennedy immediate-dominator
algorithm. Returns the dominator tree's interval map (`dominatorsOfIdoms`), whose
`dominates` computes dominance on the blocks the entry reaches
(`computeDominators_correct`, see the module header); a differential test also
compares it with the textbook
`dom(entry) = {entry}`, `dom(n) = {n} ∪ ⋂_{p ∈ preds(n)} dom(p)` fixpoint.

    Every block is in the domain, unreachable ones included. An unreachable
    non-entry block has no entry-to-`b` path, so the CHK fixpoint never assigns
    it an idom; it is mapped to an interval inside every other (see `Dom.DomMap`),
    so every block dominates it. This is the faithful reading of the dominance
    definition (for an unreachable `b` the set of entry-to-`b` paths is empty, so
    "on every such path" holds vacuously for every candidate). -/
def computeDominators (cfg : CFG String (BasicBlock String CmdT P)) : Dom.DomMap :=
  cfg.dominatorsOfIdoms cfg.computeIdoms

/-- The immediate post-dominator of each block of `cfg` from which a `finish` block is
reachable: `some l` when it is the block `l`, and `none` when it is the end of the procedure
(no other block lies on every path from the block to a `finish`). Blocks from which no
`finish` is reachable are absent.

The post-dominators are the dominators of the reversed graph from one added node (the end,
labelled by `Strata.Name.freshName`, distinct from every block label and branch target) that every
`finish` block jumps to: `idomsFrom` over the reversed edges, as `computeIdoms` over the
edges.

Unlike `computeDominators`, this is not proved to compute true post-dominance: no theorem states
that every path from a block to a `finish` passes through its immediate post-dominator. The
evidence is a differential test against the textbook set-dataflow fixpoint
(`StrataTest/Languages/Core/Tests/SymExecCFGTest.lean`). -/
def computePostIdoms (cfg : CFG String (BasicBlock String CmdT P)) :
    Std.HashMap String (Option String) := Id.run do
  let preds := cfg.predMap
  -- The keys of `preds` are every block label and every branch target.
  let exit := Strata.Name.freshName (.ofList preds.keys) "$__exit"
  let finishes := cfg.blocks.filterMap fun (l, b) =>
    match b.transfer with
    | .finish _ => some l
    | .condGoto .. | .nondetGoto .. => none
  -- Reversed edges: a block's successors are its predecessors, and the end's are the
  -- `finish` blocks.
  let rsuccs := preds.insert exit finishes
  let mut rpreds := cfg.succMap.insert exit []
  for l in finishes do
    rpreds := rpreds.insert l (exit :: rpreds.getD l [])
  let (_, idom) := idomsFrom rsuccs rpreds exit
  let mut out : Std.HashMap String (Option String) := {}
  for (l, _) in cfg.blocks do
    match idom.get? l with
    | some d => out := out.insert l (if d == exit then none else some d)
    | none => pure ()
  return out

/-- The back edges of `cfg`, by loop header: each edge `b → h` from a block `b` in `reachable`
to a block `h` that dominates it (`dom`, from `computeDominators`) makes `h` a loop header.
The headers come in the order of their first back edge in block order, each with the sources
of its back edges in block order. -/
def backEdges (dom : Dom.DomMap) (reachable : Std.HashSet String)
    (cfg : CFG String (BasicBlock String CmdT P)) : Array (String × Array String) := Id.run do
  let mut headers : Array String := #[]
  let mut srcs : Std.HashMap String (Array String) := {}
  for (b, blk) in cfg.blocks do
    if reachable.contains b then
      for t in blk.transfer.targets do
        if Dom.dominates dom t b then
          if !srcs.contains t then headers := headers.push t
          srcs := srcs.insert t ((srcs.getD t #[]).push b)
  return headers.map fun h => (h, srcs.getD h #[])

/-- One more than the number of edges of the predecessor map `preds`. Computed once per graph, it
bounds the steps of each search of `naturalLoop` with the number of back-edge sources. -/
def predEdges (preds : Std.HashMap String (List String)) : Nat :=
  preds.fold (init := 1) fun n _ ps => n + ps.length

/-- The natural loop of the header `h` whose back edges come from `srcs`: `h` and every block of
`reachable` from which a block of `srcs` is reachable without passing through `h`, found by a
backward search over the predecessor map `preds`. `edges` is `predEdges preds`, which the caller
computes once for all the headers of a graph. `naturalLoop_closed` (in `Imperative.CFGDominatorsProps`)
proves the closure. -/
def naturalLoop (preds : Std.HashMap String (List String)) (reachable : Std.HashSet String)
    (edges : Nat) (h : String) (srcs : List String) : Std.HashSet String := Id.run do
  -- Each step pops a block of `srcs` or an edge pushed by a block added before.
  let fuel := srcs.length + edges
  let mut loop : Std.HashSet String := Std.HashSet.emptyWithCapacity.insert h
  let mut work := srcs
  for _ in [0:fuel] do
    match work with
    | [] => break
    | b :: rest =>
      work := rest
      if !loop.contains b && reachable.contains b then
        loop := loop.insert b
        work := preds.getD b [] ++ work
  return loop

/-- The blocks in `reachable` that carry a `loopInvariant` but are not loop headers
(`backEdges`), in block order. A loop invariant means something only on a header. -/
def misplacedInvariants (dom : Dom.DomMap)
    (reachable : Std.HashSet String) (cfg : CFG String (BasicBlock String CmdT P)) :
    List String :=
  let headers : Std.HashSet String := .ofList ((backEdges dom reachable cfg).toList.map (·.1))
  cfg.blocks.filterMap fun (l, blk) =>
    if reachable.contains l && !headers.contains l && !blk.md.loopInvariantValues.isEmpty then
      some l
    else none

/-- The dominators `computeDominators` computes for `cfg` are sound: when they say that `h`
dominates `b`, every walk from the entry to `b` passes through `h`. `domSound` proves it for a
CFG whose labels are unique and include the entry. -/
@[expose] def DomSound (cfg : CFG String (BasicBlock String CmdT P)) : Prop :=
  ∀ h b ls, Walk (Edge cfg.succMap) cfg.entry b ls →
    Dom.dominates cfg.computeDominators h b = true → h ∈ ls

end -- public section

end CFG
end Imperative
