/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
meta import StrataCortex.Implementation.Pipeline
meta import StrataCortex.Tests.Util.TestCortex

/-!
# The checks of a call's targets read every target after the call wrote them all

A call `x, g := q(y, h)` passes `y` and `h` at in-out positions whose targets are `x` and `g`, so
both go through temporaries (`InoutArgs`). The constraint of `x`'s type `C` reads the global `g`:
the relation checks it after the call wrote `x` and `g`, when `x` is `1` and `g` is `2`, so the
check fails on the Cortex interpreter. (The route to Core refuses a constraint that reads a
global, at its type check.)
-/

open Strata Cortex.Wire
open Cortex.TestCortex (at_ blk)

namespace Cortex.InoutChecksTest

meta section

/-- The values `v` equal to the global `g`. -/
def cTy : Constrained :=
  { name := "C", base := .int, binder := "$v", constraint := .eq (.var "$v") (.var "g"),
    witness := none }

/-- `q(a, b)`, which sets `a` to `1` and `b` to `2`; its outputs become `a` and `b`
(`withInouts`), which the wire format, without in-out parameters, cannot state. -/
def q : Wire.Procedure :=
  { name := "q", inputs := [{ name := "a", ty := .int }, { name := "b", ty := .int }],
    outputs := [], throws := none,
    requires := [], entry := false, source := at_ 0,
    body := some { entry := "b0", handlers := [], blocks := [blk "b0"
      [.set "a" (some (.int 1)) (at_ 1), .set "b" (some (.int 2)) (at_ 2)] (.finish (at_ 3))] } }

/-- An entry that calls `q(y, h)` with `g` at `1`; the call's targets become `x` and `g`
(`withInouts`). -/
def main : Wire.Procedure :=
  { name := "main", inputs := [], outputs := [], throws := none, requires := [], entry := true,
    source := at_ 10,
    body := some { entry := "b0", handlers := [], blocks := [blk "b0"
      [.init "x" (.named "C") (some (.int 1)) (at_ 11), .init "y" .int (some (.int 0)) (at_ 12),
       .init "h" .int (some (.int 0)) (at_ 13), .call [] "q" [.var "y", .var "h"] (at_ 14)]
      (.finish (at_ 15))] } }

def program : Wire.Program :=
  { composites := [], constrained := [cTy], procedures := [q, main],
    globals := [{ name := "g", ty := .int, init := some (.int 1), source := at_ 20 }] }

/-- The targets of the call of `q`. -/
def targets : List Core.Expression.Ident := [⟨"x", ()⟩, ⟨"g", ()⟩]

/-- A command with the call of `q` given the targets `x, g`. -/
def withTargets : Cortex.IRCmd → Cortex.IRCmd
  | .call [] "q" args md => .call targets "q" args md
  | c => c

/-- A body with the call of `q` given the targets `x, g`. -/
def retarget (b : Cortex.Body) : Cortex.Body :=
  let blocks := b.cfg.blocks.map fun (l, blk) => (l, { blk with cmds := blk.cmds.map withTargets })
  { b with cfg := { b.cfg with blocks } }

/-- The Cortex program of `program`, with the inputs of `q` also its outputs and the call
`x, g := q(y, h)`. -/
def withInouts : Except String Cortex.UnorderedProgram := do
  let m ← Cortex.wireToCortex program
  return m.mapProcedures fun p =>
    if p.name == "q" then { p with outputs := p.inputs }
    else { p with body := p.body.map retarget }

/-- The labels of the assertions that fail in the run of `main` of `withInouts` on the Cortex
interpreter. -/
def interpretInouts : IO Unit := do
  let m ← IO.ofExcept withInouts
  match Cortex.Interp.prepare m >>= (Cortex.Interp.runPrepared · 1000 "main") with
  | .error _ => IO.println "the run stopped"
  | .ok r =>
    for e in r.trace do
      match e with
      | .assert a | .check a =>
        if Cortex.Interp.evalsTo a false then IO.println s!"fails: {a.label}"
      | _ => pure ()

end

/-- info: fails: constraint_C_1 -/
#guard_msgs in
#eval interpretInouts

end Cortex.InoutChecksTest
