/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.DL.Imperative.CFGDominators

meta section

/-! # Tests for the dominator fixpoint `idomsFrom`

Pins the exact immediate-dominator maps that `idomsFrom` returns. The type checker's tests
compare dominator sets on small reducible CFGs; these cases add an irreducible graph that needs
three productive passes, an unreachable and a duplicate predecessor, and a self-loop. In each
`idomsFrom` case, every node's expected immediate dominator is its nearest strict dominator. The
`Dom.passes` and `Dom.pass` cases pin how many passes the irreducible graph needs and the change
flag; the `Dom.passStep` case pins that an update starts from the node's current immediate
dominator. A seeded differential test compares `idomsFrom` with dominance computed from its
definition, on pseudo-random graphs and on their reversals, one of them rooted at an added exit
node, as `computePostIdoms` roots its reversal. -/

namespace CFGIdomsFromTest
open Imperative.CFG

private def m (l : List (String × List String)) : Std.HashMap String (List String) := .ofList l

/-- The result of `idomsFrom` as `(node, immediate dominator)` pairs, in reverse postorder. -/
private def idomList (r : List String × Std.HashMap String String) : List (String × String) :=
  r.1.map fun l => (l, r.2.getD l "?")

-- A diamond, with `d`'s predecessors in both orders.
#guard idomList (idomsFrom (m [("a", ["b", "c"]), ("b", ["d"]), ("c", ["d"]), ("d", [])])
  (m [("b", ["a"]), ("c", ["a"]), ("d", ["b", "c"])]) "a")
  == [("a", "a"), ("c", "a"), ("b", "a"), ("d", "a")]
#guard idomList (idomsFrom (m [("a", ["b", "c"]), ("b", ["d"]), ("c", ["d"]), ("d", [])])
  (m [("b", ["a"]), ("c", ["a"]), ("d", ["c", "b"])]) "a")
  == [("a", "a"), ("c", "a"), ("b", "a"), ("d", "a")]

/-- Nested diamonds: `E → A, B`; `A → A1, A2 → K`; `K, B → J`. -/
private def nestedSuccs := m [("E", ["A", "B"]), ("A", ["A1", "A2"]), ("A1", ["K"]),
  ("A2", ["K"]), ("K", ["J"]), ("B", ["J"]), ("J", [])]
private def nestedPreds := m [("A", ["E"]), ("B", ["E"]), ("A1", ["A"]), ("A2", ["A"]),
  ("K", ["A1", "A2"]), ("J", ["K", "B"])]

#guard idomList (idomsFrom nestedSuccs nestedPreds "E")
  == [("E", "E"), ("B", "E"), ("A", "E"), ("A2", "A"), ("A1", "A"), ("K", "A"), ("J", "E")]

-- An unreachable predecessor `u` (it must not count), and a duplicate predecessor of `c` (`a`
-- twice) and a self-loop on `b`, which change nothing.
#guard idomList (idomsFrom (m [("r", ["a", "b"]), ("a", ["c"]), ("b", ["c", "b"]), ("u", ["c"]),
    ("c", [])]) (m [("a", ["r"]), ("b", ["r", "b"]), ("c", ["u", "a", "a", "b"])]) "r")
  == [("r", "r"), ("b", "r"), ("a", "r"), ("c", "r")]

/-- An irreducible graph (the cycle `c ⇄ d` is entered at both `c` and `d`), whose reverse
postorder from `a` is `a, b, d, c, e`. -/
private def ladderSuccs := m [("a", ["b", "e"]), ("b", ["d"]), ("c", ["d", "e"]), ("d", ["c"]),
  ("e", ["c"])]
private def ladderPreds := m [("b", ["a"]), ("d", ["b", "c"]), ("c", ["d", "e"]),
  ("e", ["a", "c"])]

#guard idomList (idomsFrom ladderSuccs ladderPreds "a")
  == [("a", "a"), ("b", "a"), ("d", "a"), ("c", "a"), ("e", "a")]

private def ladderRpo := ["a", "b", "d", "c", "e"]
private def ladderNum : Std.HashMap String Nat :=
  ladderRpo.zipIdx.foldl (fun acc (l, i) => acc.insert l i) {}
private def ladderSeed : Std.HashMap String String := (∅ : Std.HashMap String String).insert "a" "a"
private def ladderAfter (n : Nat) : List (String × String) :=
  let idom := Dom.passes ladderPreds "a" ladderNum 6 ladderRpo n ladderSeed
  ladderRpo.map fun l => (l, idom.getD l "?")

#guard reversePostorderFrom ladderSuccs ["a"] == ladderRpo
-- It takes three passes that change something: `d` and `c` first get `b` and `d`; `c` moves up
-- in pass 2, `d` in pass 3.
#guard ladderAfter 1 == [("a", "a"), ("b", "a"), ("d", "b"), ("c", "d"), ("e", "a")]
#guard ladderAfter 2 == [("a", "a"), ("b", "a"), ("d", "b"), ("c", "a"), ("e", "a")]
#guard ladderAfter 3 == [("a", "a"), ("b", "a"), ("d", "a"), ("c", "a"), ("e", "a")]
-- The change flag: set on the seed, clear on the fixpoint.
#guard (Dom.pass ladderPreds "a" ladderNum 6 ladderRpo ladderSeed).2
#guard !(Dom.pass ladderPreds "a" ladderNum 6 ladderRpo
  (Dom.passes ladderPreds "a" ladderNum 6 ladderRpo 6 ladderSeed)).2

-- On a hand-made state the fixpoint never reaches (`c`'s idom `e` is not an ancestor of its only
-- predecessor `d`), `passStep` starts the intersection from `c`'s current idom `e`, so meeting it
-- with `d` gives their common ancestor `a`.
private def handMade : Std.HashMap String String :=
  .ofList [("a", "a"), ("b", "a"), ("d", "b"), ("c", "e"), ("e", "a")]
#guard (Dom.passStep (m [("c", ["d"])]) "a" ladderNum 6 (handMade, false) "c").1.getD "c" "?"
  == "a"

/-! ## A seeded differential test

`a` dominates `v` when every walk from the root to `v` visits `a`: when `a = v`, or `v` is not
reachable once `a` is removed. For every pseudo-random graph below and its two reversals, and every
node `v`, `idomsFrom` maps `v` exactly when the root reaches it, and then the chain
`v, idom v, …, root` lists exactly the dominators of `v`; its reverse postorder lists the reachable
nodes once each, the root first, each node after its immediate dominator, and the source of each
edge from a reachable node before its target, unless the target reaches the source. -/

/-- The next state of a linear congruential generator. -/
private def next (s : Nat) : Nat := (s * 1103515245 + 12345) % 2147483648

/-- A number below `k` drawn from the state `s`, from its high bits. -/
private def draw (s k : Nat) : Nat := (s / 65536) % k

/-- A graph on the nodes `"0"`, …, `"n-1"`, for some `n` from 2 to 12, with one to three
successors per node (repeats and self-loops allowed), drawn from the seed `s`; and the next
seed. -/
private def randGraph (s : Nat) : List (String × List String) × Nat := Id.run do
  let mut s := next s
  let n := 2 + draw s 11
  let mut g := []
  for i in [0:n] do
    s := next s
    let mut ss := []
    for _ in [0:1 + draw s 3] do
      s := next s
      ss := toString (draw s n) :: ss
    g := g ++ [(toString i, ss)]
  return (g, s)

/-- The reversed graph: each node's predecessors in `g`. -/
private def reverse (g : List (String × List String)) : List (String × List String) :=
  g.map fun (v, _) => (v, g.filterMap fun (u, ss) => if v ∈ ss then some u else none)

/-- The nodes that a walk from `r` reaches without visiting `a`. -/
private def reachAvoiding (g : List (String × List String)) (r a : String) : List String :=
  Id.run do
    let mut seen := if r == a then [] else [r]
    for _ in g do
      for (u, ss) in g do
        if u ∈ seen then
          for v in ss do
            if v != a && v ∉ seen then seen := v :: seen
    return seen

/-- The chain of `v` in `idom`, at most `k` steps up. -/
private def chain (idom : Std.HashMap String String) (root : String) : Nat → String → List String
  | 0, v => [v]
  | k + 1, v => if v == root then [v] else v :: chain idom root k (idom.getD v v)

/-- Does `idomsFrom` on `g` from `r` meet the conditions of the section docstring above, and map the
root to itself? -/
private def agrees (g : List (String × List String)) (r : String) : Bool :=
  let (rpo, idom) := idomsFrom (m g) (m (reverse g)) r
  let nodes := g.map (·.1)
  let reach := reachAvoiding g r ""
  rpo.length == reach.length && reach.all (· ∈ rpo) && rpo.head? == some r &&
  rpo.all (fun v => v == r || rpo.idxOf (idom.getD v v) < rpo.idxOf v) &&
  g.all (fun (u, ss) => u ∉ reach || ss.all fun v =>
    u ∈ reachAvoiding g v "" || rpo.idxOf u < rpo.idxOf v) &&
  idom.size == reach.length && idom.getD r "" == r &&
  nodes.all fun v =>
    if v ∈ reach then
      let doms := nodes.filter fun a => a == v || v ∉ reachAvoiding g r a
      let c := chain idom r nodes.length v
      idom.contains v && c.length == doms.length && doms.all (· ∈ c)
    else !idom.contains v

/-- The root of the reversal of `g`: its last node with a predecessor other than itself, so that
the root of the reversal reaches another node; or, if there is none, its last node. -/
private def revRoot (g : List (String × List String)) : String :=
  match (reverse g).reverse.find? (fun (v, ps) => ps.any (· != v)) with
  | some (v, _) => v
  | none => toString (g.length - 1)

/-- The reversal of `g` with an added exit `"x"`, as `computePostIdoms` builds its reversal: the
successors of `"x"` stand for the finish blocks, here the nodes with remainder 2 modulo 3 and the
last node. Unlike finish blocks, these keep their own edges. -/
private def withExit (g : List (String × List String)) : List (String × List String) :=
  reverse g ++ [("x", (g.map (·.1)).filter fun v =>
    v.toNat! % 3 == 2 || v == toString (g.length - 1))]

/-- Checks `k` graphs drawn from the seed `s`: each from `"0"`, its reversal from `revRoot`, and
its reversal with an exit from `"x"`. -/
private def allAgree : Nat → Nat → Bool
  | 0, _ => true
  | k + 1, s =>
    let (g, s') := randGraph s
    agrees g "0" && agrees (reverse g) (revRoot g) && agrees (withExit g) "x" &&
      allAgree k s'

#guard allAgree 500 2026

end CFGIdomsFromTest

end
