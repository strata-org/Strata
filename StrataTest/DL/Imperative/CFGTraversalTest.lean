/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.DL.Imperative.CFG

meta section

/-! # Tests for the depth-first search of `reversePostorderFrom`

Pins the exact order that `reversePostorderFrom` returns, which the dominator analysis uses to
number nodes, and so the choices the search makes. The expected values of the
`reversePostorderFrom` cases follow its rules: successors are visited in list order, a node already
visited when popped is skipped, roots and successors that are not keys are not nodes, and roots are
searched in list order. The `reversePostorderGo` cases pin how many steps the search takes, one per
pop: fewer steps cut it short. They do not pin the fuel `reversePostorderFrom` starts with, which is
a loose upper bound. -/

namespace CFGTraversalTest
open Imperative.CFG

private def m (l : List (String × List String)) : Std.HashMap String (List String) := .ofList l

-- A diamond: `b` is searched before `c`, so `c` finishes later and comes before `b`.
#guard reversePostorderFrom (m [("a", ["b", "c"]), ("b", ["d"]), ("c", ["d"]), ("d", [])]) ["a"]
  == ["a", "c", "b", "d"]
-- `c` is pushed twice (from `a` and from `b`); the one from `a` is popped last and skipped.
#guard reversePostorderFrom (m [("a", ["b", "c"]), ("b", ["c"]), ("c", ["b"])]) ["a"]
  == ["a", "b", "c"]
-- Several roots, searched in order; the root `zz` and the successor `x` are not keys.
#guard reversePostorderFrom (m [("a", ["x", "b"]), ("b", []), ("p", []), ("q", [])])
  ["p", "a", "zz", "q"] == ["q", "a", "b", "p"]
-- Root order, and a duplicate root.
#guard reversePostorderFrom (m [("p", []), ("q", [])]) ["p", "q"] == ["q", "p"]
#guard reversePostorderFrom (m [("p", []), ("q", [])]) ["q", "p"] == ["p", "q"]
#guard reversePostorderFrom (m [("p", []), ("q", [])]) ["p", "p"] == ["p"]
-- A root that an earlier root already reached is skipped.
#guard reversePostorderFrom (m [("a", ["b"]), ("b", [])]) ["a", "b"] == ["a", "b"]
-- A back edge to the root.
#guard reversePostorderFrom (m [("a", ["b"]), ("b", ["c"]), ("c", ["a", "b"])]) ["a"]
  == ["a", "b", "c"]
-- No roots, and no keys.
#guard reversePostorderFrom (m [("a", ["b"])]) [] == []
#guard reversePostorderFrom (m []) ["a"] == []
-- Step counts. Four steps drain `a → b` (expand `a`, expand `b`, finish `b`, finish `a`);
-- after three, only `b` has finished.
#guard reversePostorderGo (m [("a", ["b"]), ("b", [])]) 3 [("a", false)] {} [] == ["b"]
#guard reversePostorderGo (m [("a", ["b"]), ("b", [])]) 4 [("a", false)] {} [] == ["a", "b"]
-- Four steps also drain `a ⇄ b`: `b`'s kid `a` is already visited, so it is not pushed.
#guard reversePostorderGo (m [("a", ["b"]), ("b", ["a"])]) 4 [("a", false)] {} [] == ["a", "b"]
-- Two steps drain a self-loop: `d` is visited before its kids are filtered.
#guard reversePostorderGo (m [("d", ["d"])]) 2 [("d", false)] {} [] == ["d"]
-- Skipping `c`'s second entry is one step: seven drain the stack, six do not.
#guard reversePostorderGo (m [("a", ["b", "c"]), ("b", ["c"]), ("c", ["b"])]) 7 [("a", false)] {} []
  == ["a", "b", "c"]
#guard reversePostorderGo (m [("a", ["b", "c"]), ("b", ["c"]), ("c", ["b"])]) 6 [("a", false)] {} []
  == ["b", "c"]
-- With no fuel, the search returns its result unchanged.
#guard reversePostorderGo (m [("a", [])]) 0 [("a", false)] {} ["z"] == ["z"]

end CFGTraversalTest

end
