/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import Strata.Languages.Core.Verifier
import Strata.Languages.Core
import Strata.MetaVerifier

/-! # A caller's verdicts agree for a bodied and a bodiless callee

A call checks each non-free precondition of its callee as an assertion and then assumes it,
whether the callee has a body or runs as its contract (`EvalCmdExtE.call_sem`,
`EvalCmdExtE.call_abstract_sem`). The contract guard (`Procedure.withContractGuards`) turns
off only the targets inside a bodied callee's activation, so the verdicts agree whichever kind the
callee is:

* `bodied` and `bodiless`: `P` calls `Q` with `x`, which breaks `Q`'s precondition `y > 0` for
  some `x`; `Q` has the empty body `{ }`, or none. The call's precondition check is `❌ fail`
  (SARIF status `genuine`) for both; `a` passes, since the call assumes `x > 0`.
* `secondCall` and `secondCallBodiless`: `f` calls `g` twice with the same argument; the first
  call's precondition check is `❌ fail` for both kinds of `g`, and the second passes.
* `quantifiedPre`: `Q` has no body and the quantified precondition `forall q :: q <= q`, which the
  replay cannot evaluate; `a` is `❓ unknown`, the replay stopping at the assumption `qp`.

Each is checked under `gating` (the verdict) and under `advisory` with SARIF output (the SARIF
counterexample status), with both VC generators. -/

namespace Strata.CounterexampleCalleeKindTest

private def bodied :=
#strata
program Core;
procedure Q(y : int) spec { requires [qp]: int.gt(y, 0); } { };
procedure P(x : int) { call Q(x); assert [a]: int.gt(x, 0); };
#end

private def bodiless :=
#strata
program Core;
procedure Q(y : int) spec { requires [qp]: int.gt(y, 0); };
procedure P(x : int) { call Q(x); assert [a]: int.gt(x, 0); };
#end

private def secondCall :=
#strata
program Core;
procedure g(y : int) spec { requires [gpre]: int.gt(y, 0); } { };
procedure f(x : int) { call g(x); call g(x); };
#end

private def secondCallBodiless :=
#strata
program Core;
procedure g(y : int) spec { requires [gpre]: int.gt(y, 0); };
procedure f(x : int) { call g(x); call g(x); };
#end

private def quantifiedPre :=
#strata
program Core;
procedure Q(y : int) spec { requires [qp]: (forall q : int :: int.le(q, q)); };
procedure P(x : int) { call Q(x); assert [a]: int.gt(x, 0); };
#end

/-- The verdict of each failing obligation of `pgm` under `--cel-mode gating`, and its SARIF
    counterexample status under `--cel-mode advisory` with SARIF output, each VC generator. -/
private def report (pgm : StrataDDM.SourcedProgram) : IO Unit := do
  for v in [Core.VCGenMode.symbolic, .wp] do
    let gated ← Core.verify pgm
      (options := { Core.VerifyOptions.quiet with vcgen := v, celMode := .gating })
    let advisory ← Core.verify pgm (options := { Core.VerifyOptions.quiet with
      vcgen := v, celMode := .advisory, outputSarif := true })
    for r in gated do
      if !r.formatOutcome.startsWith "✅" then
        IO.println s!"{repr v} gating {r.obligation.label}: {r.formatOutcome}"
    for r in advisory do
      if let some (status, _) := r.sourceCounterexampleProperties then
        IO.println s!"{repr v} advisory {r.obligation.label}: {status}"

/--
info: Core.VCGenMode.symbolic gating $__callElimAssert_qp_1: ❌ fail
Core.VCGenMode.symbolic advisory $__callElimAssert_qp_1: genuine
Core.VCGenMode.wp gating $__callElimAssert_qp_1: ❌ fail
Core.VCGenMode.wp advisory $__callElimAssert_qp_1: genuine
-/
#guard_msgs in
#eval report bodied

/--
info: Core.VCGenMode.symbolic gating $__callElimAssert_qp_1: ❌ fail
Core.VCGenMode.symbolic advisory $__callElimAssert_qp_1: genuine
Core.VCGenMode.wp gating $__callElimAssert_qp_1: ❌ fail
Core.VCGenMode.wp advisory $__callElimAssert_qp_1: genuine
-/
#guard_msgs in
#eval report bodiless

/--
info: Core.VCGenMode.symbolic gating $__callElimAssert_gpre_1: ❌ fail
Core.VCGenMode.symbolic advisory $__callElimAssert_gpre_1: genuine
Core.VCGenMode.wp gating $__callElimAssert_gpre_1: ❌ fail
Core.VCGenMode.wp advisory $__callElimAssert_gpre_1: genuine
-/
#guard_msgs in
#eval report secondCall

/--
info: Core.VCGenMode.symbolic gating $__callElimAssert_gpre_1: ❌ fail
Core.VCGenMode.symbolic advisory $__callElimAssert_gpre_1: genuine
Core.VCGenMode.wp gating $__callElimAssert_gpre_1: ❌ fail
Core.VCGenMode.wp advisory $__callElimAssert_gpre_1: genuine
-/
#guard_msgs in
#eval report secondCallBodiless

/--
info: Core.VCGenMode.symbolic gating a: ❓ unknown (counterexample not confirmed: its replay cannot evaluate the assumption 'qp')
Core.VCGenMode.symbolic advisory a: unknown
Core.VCGenMode.wp gating a: ❓ unknown (counterexample not confirmed: its replay cannot evaluate the assumption 'qp')
Core.VCGenMode.wp advisory a: unknown
-/
#guard_msgs in
#eval report quantifiedPre

end Strata.CounterexampleCalleeKindTest
