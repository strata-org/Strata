/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import Strata.Languages.Core.Monadic.LeanVCGen.Env
import Strata.Languages.Core.Monadic.LeanVCGen.Driver
import Strata.Languages.Core
import Strata.Languages.Core.DDMTransform.Translate

/-! # Helpers of the Lean-mode tests

`tc` translates and type-checks a Core program, and fails at elaboration when either step fails;
`verdicts` runs a Lean mode's driver over the current environment and prints one line per goal;
`certs` prints the axioms of the accepted certificates. Both run the driver with no wall-clock limit (`noWallClock`), so that their output
depends on the heartbeat limits only, not on the load of the machine.
-/

namespace Core.Monadic.LeanVCGen.TestHelpers

open Lean Strata Strata.LeanVCGen Core.Monadic.LeanVCGen

/-- The program `p` translated and type-checked, or the error of the step that fails. -/
def tcResult (p : StrataDDM.Program) : Except String Core.Program :=
  match Strata.Core.typeCheck .quiet (TransM.run Inhabited.default (translateProgram p)).1 with
  | .ok q => .ok q
  | .error e => .error s!"{e}"

/-- The program `p` translated and type-checked; the empty program if either step fails. -/
def tcProgram (p : StrataDDM.Program) : Core.Program := (tcResult p).toOption.getD default

/-- The error of translating or type-checking the closed term `e : StrataDDM.Program`, if any. -/
unsafe def tcErrorUnsafe (e : Expr) : MetaM (Option String) := do
  let ty ← Meta.mkAppM ``Except #[mkConst ``String, mkConst ``Core.Program]
  match ← Meta.evalExpr (Except String Core.Program) ty (mkApp (mkConst ``tcResult) e) with
  | .ok _ => return none
  | .error msg => return some msg

@[implemented_by tcErrorUnsafe] opaque tcError (e : Expr) : MetaM (Option String)

/-- `tc p`: the program `p` translated and type-checked, `tcProgram p`. Elaboration fails when
translation or type checking fails, so that no test runs on the empty program. -/
elab "tc " p:term:max : term => do
  let e ← Elab.Term.elabTermEnsuringType p (mkConst ``StrataDDM.Program)
  Elab.Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  if let some msg ← tcError e then throwError "tc: the program does not type-check: {msg}"
  return mkApp (mkConst ``tcProgram) e

/-- The options `opts` with no wall-clock limit. -/
def noWallClock (opts : LeanOptions) : LeanOptions := { opts with timeoutMs := 0 }

/-- One line per goal of `p` under the mode `mode` and the options `opts` with no wall-clock
limit, quoting `p` by `quote` when given and as the
driver does otherwise: its label, its verdict, and the reason of the first rejected certificate
of an unknown goal; then the axioms of every accepted certificate of
the goals labelled `axiomsOf`, private names shown without their module prefix. -/
def verdicts (p : Core.Program) (opts : LeanOptions := {})
    (quote : Option (Core.Program → Expr) := none)
    (axiomsOf : String := "") (mode : LeanMode := .comp) : MetaM Unit := do
  let (rs, recs) ← match quote with
    | some q => verifyWithEnvRecords (← getEnv) p (noWallClock opts) mode q
    | none => verifyWithEnvRecords (← getEnv) p (noWallClock opts) mode
  for r in rs do
    if r.isSuccess then IO.println s!"{r.obligation.label}: valid"
    else
      let why := (recs.find? fun c => c.site.reported == r.obligation.label && !c.result.isOk).map
        (·.reason) |>.getD "none"
      IO.println s!"{r.obligation.label}: unknown ({why})"
  for c in recs do
    if let .ok axs _ _ := c.result then
      if c.site.reported == axiomsOf then
        IO.println s!"{c.site.reported} for {c.proc}: {axs.toList.map privateToUserName}"

/-- The axioms of every accepted certificate of `p` under the mode `mode` with no wall-clock
limit, private names shown without their module prefix. -/
def certs (p : Core.Program) (mode : LeanMode := .comp) : MetaM Unit := do
  let (_, recs) ← verifyWithEnvRecords (← getEnv) p (noWallClock {}) mode
  for c in recs do
    if let .ok axs _ _ := c.result then
      IO.println s!"{c.site.reported} for {c.proc}: {axs.toList.map privateToUserName}"

end Core.Monadic.LeanVCGen.TestHelpers
