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
dominator. -/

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

end CFGIdomsFromTest

end
