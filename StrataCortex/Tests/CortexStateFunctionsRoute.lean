/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
meta import StrataCortex.Implementation.Interpret
meta import StrataCortex.Tests.Util.TestCortex

/-! # Functions that read state on the routes to Core

`HeapExplicit.pass` lowers each call of a state-reading function `f` to the call of its Core
function `f$heap` on the heap and the globals `f` reads (`HeapExplicit.lowerStateFuncs`). On the
monolithic route the heap is the datatype `$Heap`; on the per-field route `$heap` stands for the
next reference and the map of each field (`ConcretizeHeapApi.threadHeap?`); on the route over the
heap API it stays Core's `Heap`. The wire format has no state-reading functions: the tests add
them to the translated program. -/

open Strata Cortex.Wire Cortex.TestCortex

namespace Cortex.StateFunctionsRouteTest

/-- The type `Node`. -/
meta def nodeTy : Lambda.LMonoTy := .tcons "Node" []

/-- The read of the variable `x` of type `ty`. -/
meta def rdv (x : String) (ty : Lambda.LMonoTy) : Cortex.Expr :=
  .read Core.coreLoc (.var ⟨x, ()⟩) (some ty)

/-- `len(c) = c.v`, for a `Node` `c`: it reads the heap. -/
meta def lenF : StateFunc :=
  { name := "len", inputs := [(⟨"c", ()⟩, nodeTy)], output := .int,
    body := .read Core.coreLoc (.field (rdv "c" nodeTy) ⟨"Node", "v"⟩) (some .int) }

/-- `len2(c) = len(c) + g`, for a `Node` `c` and the integer global `g`: it reads the heap and a
global, and calls `len`. -/
meta def len2F : StateFunc :=
  { name := "len2", inputs := [(⟨"c", ()⟩, nodeTy)], output := .int, globals := [(⟨"g", ()⟩, .int)],
    body := Lambda.LExpr.mkApp Core.coreLoc (.op Core.coreLoc ⟨"Int.Add", ()⟩ none)
      [Lambda.LExpr.mkApp Core.coreLoc (.op Core.coreLoc ⟨"len", ()⟩ none) [rdv "c" nodeTy],
        rdv "g" .int] }

/-- A program with the class `Node`, which has the integer field `v`, the integer global `g` and
the procedures `procs`. -/
meta def nodeP (procs : List Wire.Procedure) : Wire.Program :=
  { composites := [{ name := "Node", extending := [], fields := [{ name := "v", ty := .int }] }],
    constrained := [], globals := [⟨"g", .int, none, at_ 1⟩], procedures := procs }

/-- The outcome of each obligation of the Core program of `p`, with the state-reading functions
`fs`, on each route to Core, verified by symbolic execution. -/
meta def verify (p : Wire.Program) (fs : List StateFunc) : IO Unit := do
  let m ← IO.ofExcept ((Cortex.wireToCortex p).mapError (s!"invalid Cortex program: {·}"))
  let m := TypeCheck.annotateOps { m with stateFunctions := fs }
  let opts := { Core.VerifyOptions.quiet with vcgen := .symexec .default }
  for (route, core, opts) in [("default", Cortex.toCoreProgram m, opts),
      ("per field", Cortex.toCoreProgram m (route := .perField), opts),
      ("heap API", Cortex.toCoreProgramHeapApi m, Cortex.heapApiVerifyOptions opts)] do
    let core ← IO.ofExcept (core.mapError (s!"Cortex lowering failed: {·}"))
    let rs ← EIO.toIO (fun e => IO.Error.userError (toString e)) (Core.verifyProgram core opts)
    for r in rs do IO.println s!"{route}: {r.obligation.label}: {r.formatOutcome}"

-- `n.v` is 3 and `g` is 2: `len(n) == 3` and `len2(n) == 5` hold, `len(n) == 4` does not.
/--
info: default: a: ✅ pass
default: b: ✅ pass
default: c: ❓ unknown
per field: a: ✅ pass
per field: b: ✅ pass
per field: c: ❓ unknown
heap API: Heap.new_freshFor: ✅ pass
heap API: Heap.new_mark: ✅ pass
heap API: a: ✅ pass
heap API: b: ✅ pass
heap API: c: ❓ unknown
-/
#guard_msgs in
#eval verify (nodeP [entry "main" 1
  [.init "n" (.named "Node") none (at_ 2), .new "n" "Node" (at_ 2),
   .writeField (.var "n") "Node" "v" (.int 3) (at_ 3), .set "g" (some (.int 2)) (at_ 4),
   .assert "a" (.eq (.op "len" [.var "n"]) (.int 3)) none (at_ 5),
   .assert "b" (.eq (.op "len2" [.var "n"]) (.int 5)) none (at_ 6),
   .assert "c" (.eq (.op "len" [.var "n"]) (.int 4)) none (at_ 7)]]) [lenF, len2F]

/-- A procedure `p` with the input `x : Node` and the postcondition `post` whose body runs `body`,
and an entry `main` that calls it on a new `Node`. -/
meta def oldP (post : Wire.Expr) (body : List Cmd := []) : Wire.Program :=
  nodeP [
    { name := "p", inputs := [{ name := "x", ty := .named "Node" }], outputs := [], throws := none,
      requires := [], entry := false, source := at_ 1,
      ensures := [{ label := "post", cond := post, summary := none, source := at_ 2 }],
      body := some { entry := "b0", handlers := [], blocks := [
        blk "b0" body (.finish (at_ 4))] } },
    entry "main" 5 [.init "n" (.named "Node") none (at_ 6), .new "n" "Node" (at_ 6),
      .call [] "p" [.var "n"] (at_ 7)]]

/-- `len(x)`. -/
meta def lenX : Wire.Expr := .op "len" [.var "x"]

/-- `len2(x)`. -/
meta def len2X : Wire.Expr := .op "len2" [.var "x"]

/-- `p`'s body: `t := x.v`, `x.v := t + 1`, `g := g + 2`. -/
meta def bumpXG : List Cmd :=
  [.init "t" .int none (at_ 3), .readField "t" (.var "x") "Node" "v" (at_ 3),
   .writeField (.var "x") "Node" "v" (.op "Int.Add" [.var "t", .int 1]) (at_ 3),
   .set "g" (some (.op "Int.Add" [.var "g", .int 2])) (at_ 3)]

/-! A call of a state-reading function under `old` calls its Core function on the entry heap and
the entry values of its globals: `HeapExplicit.lowerStateFuncs` rewrites the calls under time
binders too, so `old(len(x))` is `len$heap(old $heap, x)`. -/

-- The two sides read the same entry state.
/--
info: default: post: ✅ pass
per field: post: ✅ pass
heap API: Heap.new_freshFor: ✅ pass
heap API: Heap.new_mark: ✅ pass
heap API: post: ✅ pass
-/
#guard_msgs in
#eval verify (oldP (.eq (.old lenX) (.old lenX))) [lenF]

-- `p` adds 1 to `x.v`: `len(x) == old(len(x)) + 1` holds, `len(x) == old(len(x))` does not.
/--
info: default: post: ✅ pass
per field: post: ✅ pass
heap API: Heap.new_freshFor: ✅ pass
heap API: Heap.new_mark: ✅ pass
heap API: post: ✅ pass
default: post: ❓ unknown
per field: post: ❓ unknown
heap API: Heap.new_freshFor: ✅ pass
heap API: Heap.new_mark: ✅ pass
heap API: post: ❌ fail
-/
#guard_msgs in
#eval do
  verify (oldP (.eq lenX (.op "Int.Add" [.old lenX, .int 1])) bumpXG) [lenF, len2F]
  verify (oldP (.eq lenX (.old lenX)) bumpXG) [lenF, len2F]

-- `len2` also reads `g`, which `p` adds 2 to: under `old` it reads the entry value of `g`.
/--
info: default: post: ✅ pass
per field: post: ✅ pass
heap API: Heap.new_freshFor: ✅ pass
heap API: Heap.new_mark: ✅ pass
heap API: post: ✅ pass
default: post: ❓ unknown
per field: post: ❓ unknown
heap API: Heap.new_freshFor: ✅ pass
heap API: Heap.new_mark: ✅ pass
heap API: post: ❌ fail
-/
#guard_msgs in
#eval do
  verify (oldP (.eq len2X (.op "Int.Add" [.old len2X, .int 3])) bumpXG) [lenF, len2F]
  verify (oldP (.eq len2X (.op "Int.Add" [.old len2X, .int 2])) bumpXG) [lenF, len2F]

-- In an `assert` of the body. The route over the heap API refuses the entry heap outside the
-- contract.
/--
info: default: a: ✅ pass
default: post: ✅ pass
per field: a: ✅ pass
per field: post: ✅ pass
---
error: T.java(1-2) heapWellFormed (one current heap): procedure p: the entry heap is available only in the procedure contract
-/
#guard_msgs in
#eval verify (oldP (.bool true)
  (bumpXG ++ [.assert "a" (.eq lenX (.op "Int.Add" [.old lenX, .int 1])) none (at_ 3)]))
  [lenF, len2F]

end Cortex.StateFunctionsRouteTest
