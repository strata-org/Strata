/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.ToExpr
public import Lean.Meta.Eval
public import Lean.CoreM

/-! # Quoting a Core program as a Lean `Expr`

The lean modes of `verify` state their certificates about the type-checked program as a Lean
term, the quotation `toExpr p` by the `Lean.ToExpr` instances of `Strata.Languages.Core.ToExpr`.
Nothing is proved about the quotation; this module gives the round-trip check `quoteChecked`,
which evaluates the quoted term back to a `Core.Program` and compares it with the original by
the derived `DecidableEq Core.Program`, and `quoteCheckedOf`, the same check at any type with a
`ToExpr` instance and decidable equality, such as `Core.Statement`.

A `Core.Program` holds no functions: the factory with its closures is built from it later
(`Program.factoryBeforeProcedure`), so the whole value is quoted.

Key definitions: `quoteChecked`, `quoteCheckedOf`.
-/

open Lean

namespace Core.Monadic.LeanVCGen

public section

/-- The recursion depth limit (`maxRecDepth`) under which `roundTrip` compiles a quotation. The
code generator recurses once per nesting level of the quoted term, and a list literal nests once
per element, so the default limit of `1000` is too small for programs with long lists. -/
def roundTripMaxRecDepth : Nat := 1000000

/-- The heartbeat limit, in thousands of heartbeats, under which `roundTrip` compiles and
evaluates a quotation; exceeding it is a round-trip failure. -/
def roundTripMaxHeartbeats : Nat := 2000000

/-- Evaluate `e` as a value of the type `ty` denotes and compare it with `x`; `.error` on a
mismatch. -/
private unsafe def roundTripOfUnsafe {α : Type} [DecidableEq α] (ty : Expr) (env : Environment)
    (x : α) (e : Expr) : IO (Except String Unit) := do
  let ctx : Core.Context :=
    { fileName := "<quote>", fileMap := default, initHeartbeats := ← IO.getNumHeartbeats,
      maxRecDepth := roundTripMaxRecDepth, maxHeartbeats := roundTripMaxHeartbeats * 1000,
      options := ({} : Options).set `maxRecDepth roundTripMaxRecDepth
        |>.set `maxHeartbeats roundTripMaxHeartbeats }
  let act : MetaM α := Meta.evalExpr α ty e
  match ← ((act.run' {} {}).run' ctx { env }).toBaseIO with
  | .error ex => return .error s!"quote: evaluation failed: {← ex.toMessageData.toString}"
  | .ok q => return if decide (q = x) then .ok () else .error "quote: round trip mismatch"

/-- Evaluate `e` over `env` as a value of the type `ty` denotes, which must be `α`, and compare
it with `x` (runtime check only; no statement depends on it). The evaluation runs under
`roundTripMaxRecDepth` and `roundTripMaxHeartbeats`. -/
@[implemented_by roundTripOfUnsafe]
opaque roundTripOf {α : Type} [DecidableEq α] (ty : Expr) (env : Environment) (x : α) (e : Expr) :
    IO (Except String Unit)

/-- Evaluate `e` as a `Core.Program` over `env` and compare it with `p` (`roundTripOf`). -/
def roundTrip (env : Environment) (p : Core.Program) (e : Expr) : IO (Except String Unit) :=
  roundTripOf (mkConst ``Core.Program) env p e

/-- Quote `x` and check the quotation: the quoted `Expr` evaluated back over `env` must equal `x`
(`roundTripOf`). The error message starts with `quote`. -/
def quoteCheckedOf {α : Type} [ToExpr α] [DecidableEq α] (env : Environment) (x : α) :
    IO (Except String Expr) := do
  let e := toExpr x
  return (← roundTripOf (ToExpr.toTypeExpr α) env x e).map fun () => e

/-- Quote `p` and check the quotation: the quoted `Expr` evaluated back over `env` must equal `p`
(derived `DecidableEq Core.Program`). The error message starts with `quote`. -/
def quoteChecked (env : Environment) (p : Core.Program) : IO (Except String Expr) :=
  quoteCheckedOf env p

end

end Core.Monadic.LeanVCGen
