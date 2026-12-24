/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import StrataTest.Languages.Cortex.CleanupHelpers

/-!
# Live variables of Cortex procedure bodies

Each test prints, per block, the variables that are live on entry, live after
the transfer, and live into the handlers that cover the block.
-/

meta section

namespace Cortex.LivenessTest

open Cortex.CleanupHelpers Cortex.Liveness

def showSet (s : VarSet) : String := s!"{s.toList.mergeSort}"

/-- Print the liveness facts of the first procedure of `procedures`. -/
def showLive (procedures : List Wire.Procedure) : IO Unit :=
  match program procedures with
  | .error e => IO.println s!"error: {e}"
  | .ok prog =>
    match prog.procedures.head? >>= fun p => p.body.map (p, ·) with
    | none => IO.println "error: no body"
    | some (p, b) => do
      let info := analyze p b
      for (l, _) in b.cfg.blocks do
        IO.println s!"{l}: in {showSet (info.liveInOf l)} out {showSet (info.liveOutOf l)} handlers {showSet (info.handlerLiveOf l)}"

def throwProc : Wire.Procedure :=
  proc "fail" [] [] [blk "b0" [.init "x" (.named "Exn") none (at_ 80), .new "x" "Exn" (at_ 81),
    .throw (v "x") none (at_ 82)] (.finish (at_ 83))]

/-! The outputs are live at `finish`, so `r` is live out of `b2`. An input
that is read later is live from the entry on, and a loop keeps `i` live around
the back edge. -/

/--
info: b0: in [n, r] out [i, n, r] handlers []
b1: in [i, n, r] out [i, n, r] handlers []
b2: in [r] out [r] handlers []
-/
#guard_msgs in
#eval showLive [proc "loop" [("n", int)] [("r", int)]
  [blk "b0" [decl "i" 1] (.goto "b1" (at_ 2)),
   blk "b1" [.set "i" (some (.op "Int.Add" [v "i", .int 1])) (at_ 3)]
     (.condGoto (.op "Int.Lt" [v "i", v "n"]) "b1" "b2" (at_ 4)),
   blk "b2" [] (.finish (at_ 5))]]

/-! The handler `h` reads `a` and its binder `e`. `a` is live into the handler
that covers `b1`, and so it is live on entry to `b1`, although the block
assigns `a` before its transfer: the call in between may throw. The binder is
assigned on entry to the handler, so it is not live in `b1`. `b2` is not
covered, so nothing is live into a handler there. -/

/--
info: b0: in [] out [a] handlers []
b1: in [a] out [a] handlers [a]
b2: in [a] out [r] handlers []
h: in [a, e] out [r] handlers []
-/
#guard_msgs in
#eval showLive [proc "covered" [] [("r", int)]
  [blk "b0" [decl "a" 1, .init "e" (.named "Exn") none (at_ 2), .init "o" (.named "Exn") none (at_ 3)]
     (.goto "b1" (at_ 4)),
   blk "b1" [.call [] "fail" [] (at_ 5), .set "a" (some (.int 2)) (at_ 6)] (.goto "b2" (at_ 7)),
   blk "b2" [.set "r" (some (v "a")) (at_ 8)] (.finish (at_ 9)),
   blk "h" [.set "o" (some (v "e")) (at_ 10), .set "r" (some (v "a")) (at_ 11)] (.finish (at_ 12))]
  [handler ["b1"] "e" "h"], throwProc]

/-! A block that the handler covers but that has no command that may throw
does not make the handler's variables live on entry to it. -/

/--
info: b0: in [] out [r] handlers [a]
h: in [a] out [r] handlers []
-/
#guard_msgs in
#eval showLive [proc "noThrow" [] [("r", int)]
  [blk "b0" [decl "a" 1, .init "e" (.named "Exn") none (at_ 2), .set "r" (some (.int 1)) (at_ 3)] (.finish (at_ 4)),
   blk "h" [.set "r" (some (v "a")) (at_ 5)] (.finish (at_ 6))]
  [handler ["b0"] "e" "h"]]

/-! An array command reads the variables of its operands and assigns its result. In `b1`
the array `a`, the index `i` and the stored value `x` are read, so they are live on entry;
`n`, `t` and `r` are assigned before they are read, so they are not. `newArray` reads its length
and assigns `a`. -/

/--
info: b0: in [i, k, x] out [a, i, x] handlers []
b1: in [a, i, x] out [r] handlers []
-/
#guard_msgs in
#eval showLive [proc "arrays" [("k", int), ("i", int), ("x", int)] [("r", int)]
  [blk "b0" [.init "a" (ints) none (at_ 1), decl "n" 2, decl "t" 3,
             .newArray "a" int (v "k") (at_ 4)] (.goto "b1" (at_ 5)),
   blk "b1" [.writeElem (v "a") (v "i") (v "x") int (at_ 6), .arrayLength "n" (v "a") (at_ 7),
             .readElem "t" (v "a") (v "i") int (at_ 8),
             .set "r" (some (.op "Int.Add" [v "n", v "t"])) (at_ 9)] (.finish (at_ 10))]]

/-! An `instanceOfComponent` reads the variables of the object and of the array and assigns
its result: `o` and `a` are live on entry to `b1`, and `c`, which the command assigns before
it is read, is not. -/

/--
info: b0: in [a, o] out [a, o] handlers []
b1: in [a, o] out [r] handlers []
-/
#guard_msgs in
#eval showLive [proc "component" [("a", boxes), ("o", .named "Box")] [("r", .bool)]
  [blk "b0" [.init "c" .bool none (at_ 1)] (.goto "b1" (at_ 2)),
   blk "b1" [.instanceOfComponent "c" (v "o") (v "a") (at_ 3), .set "r" (some (v "c")) (at_ 4)]
     (.finish (at_ 5))]]

/-! A sweep visits the blocks that the entry reaches in a postorder that
depends on the jumps and the handlers only, so listing those blocks in another
order changes neither the sets nor the number of sweeps.
`chain n reversed` is a chain of `n + 1` blocks: `bi` branches to `b(i+1)` on
`ci`, which no command assigns, and `bn` finishes. So `ci` is live from the
entry to `bi`: on entry to `b0`, `c0` to `c(n-1)` are live. -/

/-- A chain of `n + 1` blocks entered at `b0`, listed in control-flow order or
reversed. -/
def chain (n : Nat) (reversed : Bool) : Wire.Procedure :=
  let blocks := (List.range (n + 1)).map fun i =>
    if i == n then blk s!"b{i}" [.set "r" (some (v "x")) (at_ (2 * i))] (.finish (at_ (2 * i + 1)))
    else blk s!"b{i}" (if i == 0 then [decl "x" 0] else [])
      (.condGoto (v s!"c{i}") s!"b{i + 1}" s!"b{i + 1}" (at_ (2 * i + 1)))
  let p := proc "chain" [] [("r", int)] (if reversed then blocks.reverse else blocks)
  { p with body := p.body.map fun bd => { bd with entry := "b0" } }

/-- Per label, sorted by label, the variables live on entry, live after the
transfer and live into the covering handlers; and the number of sweeps. -/
def facts (procedures : List Wire.Procedure) :
    Option (List (String × List String × List String × List String) × Nat) :=
  match program procedures with
  | .error _ => none
  | .ok prog => do
    let p ← prog.procedures.head?
    let b ← p.body
    let (info, n) := analyzeWithSweeps p b
    let rows := b.cfg.blocks.map fun (l, _) =>
      (l, (info.liveInOf l).toList.mergeSort, (info.liveOutOf l).toList.mergeSort,
        (info.handlerLiveOf l).toList.mergeSort)
    pure (rows.mergeSort fun a b => decide (a.1 ≤ b.1), n)

/-- The labels of the first procedure of `procedures`, in the order of a sweep. -/
def order (procedures : List Wire.Procedure) : List String :=
  match program procedures with
  | .error e => [s!"error: {e}"]
  | .ok prog => match prog.procedures.head? >>= (·.body) with
    | some b => (sweepOrder b).map (·.1)
    | none => ["error: no body"]

-- Both chains elaborate, so the comparison below is not of two `none`s.
#guard (facts [chain 30 false]).isSome
#guard (facts [chain 30 true]).map (·.1) == (facts [chain 30 false]).map (·.1)
#guard ((facts [chain 30 true]).bind fun (rows, _) => rows.find? (·.1 == "b0")).map (·.2.1) ==
  some ((List.range 30).map (s!"c{·}")).mergeSort
#guard (facts [chain 200 true]).map (·.2) == some 2
#guard (facts [chain 200 false]).map (·.2) == some 2

/-! A fact that travels along a loop's back edge. In the loop `b1 → b2 → b1`,
`b1` branches on `c` and `b2` reads `y`, and no command assigns either, so both
are live on entry to `b2`: `y` because `b2` reads it, and `c` only because `b2`
jumps back to `b1`. The postorder visits `b2` before `b1`, so `c` reaches `b2`
in the second sweep, and a third confirms the sets. The sets printed are the
least fixpoint, which every order that visits every block reaches; listing the
blocks in the other order changes neither the sets nor the number of sweeps. -/

/-- The loop body above, entered at `b0`, listed in control-flow order or
reversed. -/
def backEdge (reversed : Bool) : Wire.Procedure :=
  let blocks := [
    blk "b0" [decl "x" 0] (.goto "b1" (at_ 1)),
    blk "b1" [] (.condGoto (v "c") "b2" "b3" (at_ 2)),
    blk "b2" [.set "x" (some (v "y")) (at_ 3)] (.goto "b1" (at_ 4)),
    blk "b3" [.set "r" (some (v "x")) (at_ 5)] (.finish (at_ 6))]
  let p := proc "backEdge" [] [("r", int)] (if reversed then blocks.reverse else blocks)
  { p with body := p.body.map fun bd => { bd with entry := "b0" } }

/--
info: b0: in [c, y] out [c, x, y] handlers []
b1: in [c, x, y] out [c, x, y] handlers []
b2: in [c, y] out [c, x, y] handlers []
b3: in [x] out [r] handlers []
-/
#guard_msgs in
#eval showLive [backEdge false]

#guard (facts [backEdge false]).isSome
#guard (facts [backEdge true]).map (·.1) == (facts [backEdge false]).map (·.1)
#guard (facts [backEdge false]).map (·.2) == some 3
#guard (facts [backEdge true]).map (·.2) == some 3

/-! The order on a small body entered at `b0`, with a loop `b1 → b2 → b1`, a
handler `h` that covers `b2` and that no transfer reaches, and a block `u`,
listed first, that no run reaches and that jumps to `b4`. Each block comes
after its successors and the target of the handler that covers it (`b2` after
`h`, `b1` after `b2` and `b4`), except along the loop's back edge `b2 → b1`;
`u` comes last, although it is listed first. -/

/-- The body of the order test. -/
def shape : List Wire.Procedure :=
  let p := proc "shape" [("c", .bool)] [("r", int)]
    [blk "u" [] (.goto "b4" (at_ 2)),
     blk "b0" [.init "e" (.named "Exn") none (at_ 0)] (.goto "b1" (at_ 1)),
     blk "b1" [] (.condGoto (v "c") "b2" "b4" (at_ 3)),
     blk "b2" [.call [] "fail" [] (at_ 4)] (.goto "b1" (at_ 5)),
     blk "h" [] (.finish (at_ 6)),
     blk "b4" [.set "r" (some (.int 1)) (at_ 7)] (.finish (at_ 8))]
    [handler ["b2"] "e" "h"]
  [{ p with body := p.body.map fun bd => { bd with entry := "b0" } }, throwProc]

/-- info: [h, b2, b4, b1, b0, u] -/
#guard_msgs in
#eval IO.println (order shape)

/-! The handler's block is listed first, and no transfer reaches it. Its sets
are those of the same body listed with the handler last (the test above whose
handler reads `a` and `e`), and the analysis takes two sweeps: the order puts
`h` before `b1`, the block it covers. -/

/-- The body of the test above whose handler reads `a` and `e`, with `h` listed
first and the entry `b0`. -/
def handlerFirst : List Wire.Procedure :=
  let blocks := [
    blk "h" [.set "o" (some (v "e")) (at_ 10), .set "r" (some (v "a")) (at_ 11)] (.finish (at_ 12)),
    blk "b0" [decl "a" 1, .init "e" (.named "Exn") none (at_ 2), .init "o" (.named "Exn") none (at_ 3)]
      (.goto "b1" (at_ 4)),
    blk "b1" [.call [] "fail" [] (at_ 5), .set "a" (some (.int 2)) (at_ 6)] (.goto "b2" (at_ 7)),
    blk "b2" [.set "r" (some (v "a")) (at_ 8)] (.finish (at_ 9))]
  let p := proc "covered" [] [("r", int)] blocks [handler ["b1"] "e" "h"]
  [{ p with body := p.body.map fun bd => { bd with entry := "b0" } }, throwProc]

/--
info: h: in [a, e] out [r] handlers []
b0: in [] out [a] handlers []
b1: in [a] out [a] handlers [a]
b2: in [a] out [r] handlers []
-/
#guard_msgs in
#eval showLive handlerFirst

#guard (facts handlerFirst).map (·.2) == some 2

/-! A block covered by two handlers, both listed before it, and neither reached
by a transfer: the order counts both handlers' targets as successors of `b0`,
so both come before it, and the analysis takes two sweeps. -/

/-- The body of the two-handler test: only the second handler reads `a`. -/
def twoHandlers : List Wire.Procedure :=
  let blocks := [
    blk "h1" [] (.finish (at_ 5)),
    blk "h2" [.set "r" (some (v "a")) (at_ 6)] (.finish (at_ 7)),
    blk "b0" [decl "a" 1, .init "e" (.named "Exn") none (at_ 2), .call [] "fail" [] (at_ 3)]
      (.finish (at_ 4))]
  let p := proc "two" [] [("r", int)] blocks [handler ["b0"] "e" "h1", handler ["b0"] "e" "h2"]
  [{ p with body := p.body.map fun bd => { bd with entry := "b0" } }, throwProc]

/-- info: [h1, h2, b0] -/
#guard_msgs in
#eval IO.println (order twoHandlers)

/--
info: h1: in [r] out [r] handlers []
h2: in [a] out [r] handlers []
b0: in [r] out [r] handlers [a, r]
-/
#guard_msgs in
#eval showLive twoHandlers

#guard (facts twoHandlers).map (·.2) == some 2

end Cortex.LivenessTest

end
