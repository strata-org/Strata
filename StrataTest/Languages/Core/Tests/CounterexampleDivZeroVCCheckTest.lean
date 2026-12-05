/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import Strata.Languages.Core.Verifier
import Strata.Languages.Core
import Strata.MetaVerifier

/-! # A bitvector division by zero in the VC check

The VC check evaluates a bitvector division by zero to SMT-LIB's value, as the lift does
(`extendDivZero`), and `--stop-on-first-error` stops on a result as the run reports it, after the
VC check adjusts it (`VCResult.stopsRun`).

* `coverDiv`: the cover `c` is reached only with `y == 0`, through `bv8.uDiv(x, 0) == 255`. Under
  `gating` with `--stop-on-first-error` it passes, and the run goes on to fail `a`, as under
  `off`.
* `axiomDiv`: a failure through such a division, in a program that declares an axiom, is
  `❌ fail` under `gating`, as without the axiom, with the per-obligation back end and with the
  incremental one, whose VC check and lift read the factory `CELInputs.of` builds.
* `coverUneval`: a cover the VC check cannot confirm (an existential over `f`, which has no
  body) is not shown reached, though the back end answered `sat`: it reads unknown, does not
  pass, and `--stop-on-first-error` stops the run there, so `a` is not checked. -/

namespace Strata.CounterexampleDivZeroVCCheckTest

private def coverDiv :=
#strata
program Core;
procedure P(x : bv W8, y : bv W8) {
  cover [c]: y == bv{8}(0) && bv8.uDiv(x, y) == bv{8}(255);
  assert [a]: x == bv{8}(7);
};
#end

private def axiomDiv :=
#strata
program Core;
axiom [t]: int.gt(2, 1);
procedure P(x : bv W8, y : bv W8) {
  assume [yz]: y == bv{8}(0);
  var q : bv W8 := bv8.uDiv(x, y);
  assert [a]: !(q == bv{8}(255));
};
#end

private def coverUneval :=
#strata
program Core;
function f(x : int) : int;
procedure P(x : int) {
  cover [c]: (exists q : int :: f(q) == x && int.gt(q, 3));
  assert [a]: x == 7;
};
#end

/-- The verdict of each check of `pgm` under `--cel-mode m`, each VC generator. -/
private def report (pgm : StrataDDM.SourcedProgram) (m : Core.CELMode)
    (stop : Bool := false) (incremental : Bool := false) : IO Unit := do
  for v in [Core.VCGenMode.symbolic, .wp] do
    let rs ← Core.verify pgm (options := { Core.VerifyOptions.quiet with
      vcgen := v, celMode := m, stopOnFirstError := stop, incremental })
    IO.println s!"{repr v}: {rs.toList.map fun (r : Core.VCResult) =>
      s!"{r.obligation.label} {r.formatOutcome}"}"

/--
info: Core.VCGenMode.symbolic: [c ✅ pass, a ❌ fail]
Core.VCGenMode.wp: [c ✅ pass, a ❌ fail]
-/
#guard_msgs in
#eval report coverDiv .gating (stop := true)

/--
info: Core.VCGenMode.symbolic: [a ❌ fail]
Core.VCGenMode.wp: [a ❌ fail]
-/
#guard_msgs in
#eval report axiomDiv .gating

/--
info: Core.VCGenMode.symbolic: [a ❌ fail]
Core.VCGenMode.wp: [a ❌ fail]
-/
#guard_msgs in
#eval report axiomDiv .gating (incremental := true)

/--
info: Core.VCGenMode.symbolic: [c ❓ unknown (counterexample not confirmed), a ❓ not checked: the run stopped after c]
Core.VCGenMode.wp: [c ❓ unknown (counterexample not confirmed), a ❓ not checked: the run stopped after c]
-/
#guard_msgs in
#eval report coverUneval .gating (stop := true)

end Strata.CounterexampleDivZeroVCCheckTest
