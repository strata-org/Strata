/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Cortex.LowerGlobals

/-!
# The `modifies` clause of a procedure

`LowerGlobals` passes an abstract procedure with a `modifies` clause the globals of the clause
and those its contract reads, and refuses a body that writes a global outside its clause.
-/

namespace Cortex.ModifiesTest

open Imperative Lambda Cortex

/-- `g := 1`, then the end of the procedure. -/
meta def setG : Body :=
  let blk : LBlock :=
    { cmds := [.cmd (.set (.var ⟨"g", ()⟩) (.det (.intConst Core.coreLoc 1)) .empty)],
      transfer := .finish .empty }
  { cfg := { entry := "b", blocks := [("b", blk)] }, handlers := [] }

/-- `caller`, which calls the procedure `n`. -/
meta def caller (n : String) : Procedure :=
  let blk : LBlock := { cmds := [.call [] n [] .empty], transfer := .finish .empty }
  { name := "caller", inputs := [], outputs := [], throws := none,
    body := some { cfg := { entry := "c", blocks := [("c", blk)] }, handlers := [] } }

/-- A program with the globals `g` and `k`, the procedure `p`, and `caller`, which calls `p`. -/
meta def prog (p : Procedure) : UnorderedProgram :=
  { composites := [], globals := [(⟨"g", ()⟩, .forAll [] .int), (⟨"k", ()⟩, .forAll [] .int)],
    procedures := [p, caller p.name] }

/-- The parameters of the procedures after `LowerGlobals`, or its error. -/
meta def params (p : Procedure) : String :=
  match LowerGlobals.run (prog p) with
  | .ok q => toString (q.procedures.map fun r =>
      (r.name, r.inputs.map (·.1.name), r.outputs.map (·.1.name)))
  | .error e => e

/-- The procedure `n` with the body `b` and the clause `m`. -/
meta def proc (n : String) (b : Option Body) (m : Option (List Core.Expression.Ident)) :
    Procedure :=
  { name := n, inputs := [], outputs := [], throws := none, body := b, modifies := m }

-- An abstract procedure that modifies `g` gets `g` in and out, and not `k`.
/--
info: "[(a, ([g], [g])), (caller, ([g], [g]))]"
-/
#guard_msgs in
#eval params (proc "a" none (some [⟨"g", ()⟩]))

-- An abstract procedure that modifies nothing gets no global.
/--
info: "[(a, ([], [])), (caller, ([], []))]"
-/
#guard_msgs in
#eval params (proc "a" none (some []))

-- An abstract procedure without a clause gets every global.
/--
info: "[(a, ([g, k], [g, k])), (caller, ([g, k], [g, k]))]"
-/
#guard_msgs in
#eval params (proc "a" none none)

-- A body that writes `g` keeps a clause that names `g`.
/--
info: "[(w, ([g], [g])), (caller, ([g], [g]))]"
-/
#guard_msgs in
#eval params (proc "w" (some setG) (some [⟨"g", ()⟩]))

-- A body that writes `g` breaks an empty clause.
/-- info: "'w' writes a global outside its modifies clause" -/
#guard_msgs in
#eval params (proc "w" (some setG) (some []))

/-- `prog p` with the global `$heap` too, as a heap pass adds it. -/
meta def progHeap (p : Procedure) : UnorderedProgram :=
  { prog p with globals := (prog p).globals ++ [(⟨"$heap", ()⟩, .forAll [] (.tcons "Heap" []))] }

/-- The parameters of the procedures of `progHeap p` after `LowerGlobals`, or its error. -/
meta def paramsHeap (p : Procedure) : String :=
  match LowerGlobals.run (progHeap p) with
  | .ok q => toString (q.procedures.map fun r =>
      (r.name, r.inputs.map (·.1.name), r.outputs.map (·.1.name)))
  | .error e => e

/-- `$heap := $heap`, then the end of the procedure. -/
meta def setHeap : Body :=
  let blk : LBlock :=
    { cmds := [.cmd (.set (.var ⟨"$heap", ()⟩) (.det (.read Core.coreLoc (.var ⟨"$heap", ()⟩) none)) .empty)],
      transfer := .finish .empty }
  { cfg := { entry := "b", blocks := [("b", blk)] }, handlers := [] }

/-- `assert g == 0`, then the end of the procedure. -/
meta def readG : Body :=
  let blk : LBlock :=
    { cmds := [.cmd (.assert "r" (.eq Core.coreLoc (.read Core.coreLoc (.var ⟨"g", ()⟩) none)
        (.intConst Core.coreLoc 0)) .empty)],
      transfer := .finish .empty }
  { cfg := { entry := "b", blocks := [("b", blk)] }, handlers := [] }

-- The heap stays open: a heap pass adds `$heap` to every clause, so an abstract procedure that
-- modifies nothing gets the heap in and out.
/--
info: "[(a, ([$heap], [$heap])), (caller, ([$heap], [$heap]))]"
-/
#guard_msgs in
#eval paramsHeap ((proc "a" none (some [])).addModifies [⟨"$heap", ()⟩])

-- A body that writes the heap keeps an empty clause.
/--
info: "[(w, ([$heap], [$heap])), (caller, ([$heap], [$heap]))]"
-/
#guard_msgs in
#eval paramsHeap ((proc "w" (some setHeap) (some [])).addModifies [⟨"$heap", ()⟩])

-- An opaque body is checked against its clause too.
/--
info: "'w' writes a global outside its modifies clause"
-/
#guard_msgs in
#eval params (proc "w" (some { setG with isOpaque := true }) (some []))

-- An opaque body gets the globals it reads.
/--
info: "[(r, ([g], [])), (caller, ([g], []))]"
-/
#guard_msgs in
#eval params (proc "r" (some { readG with isOpaque := true }) (some []))

-- A caller of an opaque body relies on its contract: without a clause, the body that only reads
-- `g` still gets every global in and out.
/--
info: "[(r, ([g, k], [g, k])), (caller, ([g, k], [g, k]))]"
-/
#guard_msgs in
#eval params (proc "r" (some { readG with isOpaque := true }) none)

-- With an empty clause and `$heap` added to it, the heap is passed in and out.
/--
info: "[(r, ([g, $heap], [$heap])), (caller, ([g, $heap], [$heap]))]"
-/
#guard_msgs in
#eval paramsHeap ((proc "r" (some { readG with isOpaque := true }) (some [])).addModifies
  [⟨"$heap", ()⟩])

end Cortex.ModifiesTest
