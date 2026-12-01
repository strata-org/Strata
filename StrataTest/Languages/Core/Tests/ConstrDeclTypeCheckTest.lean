/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import Strata.Languages.Core
import StrataDDM.Integration.Lean.HashCommands

/-! # A function declaration marked as a constructor is refused

The evaluator treats the application of a function marked `isConstr` as a datatype value, so it
applies constructor injectivity and distinctness to it, while the solver treats a bodiless
declared function as uninterpreted. Source syntax cannot mark a function declaration as a
constructor; a program built directly in Core can. The type checker refuses such a program, so
the obligation below, which does not hold for an uninterpreted `kf`, is not reported as
passing. -/

namespace Strata.ConstrDeclTypeCheckTest

private def kfPgm : StrataDDM.Program :=
#strata
program Core;
function kf(x : int) : int;
procedure P() {
  assume [same]: kf(1) == kf(2);
  assert [differ]: !(kf(1) == kf(2));
};
#end

/-- `p` with every function declaration marked as a constructor. -/
private def markConstr (p : _root_.Core.Program) : _root_.Core.Program :=
  { p with decls := p.decls.map fun
      | .func f md => .func { f with isConstr := true } md
      | d => d }

/-- The verdicts on `kfPgm`, its declaration of `kf` marked as a constructor when `mark` holds,
    with symbolic evaluation and with the weakest precondition. -/
private def verdicts (mark : Bool) : IO Unit := do
  let p ← IO.ofExcept (strataProgramToCore kfPgm)
  let p := if mark then markConstr p else p
  for vcgen in [_root_.Core.VCGenMode.symbolic, .wp] do
    let opts : _root_.Core.VerifyOptions := { _root_.Core.VerifyOptions.quiet with vcgen }
    match ← (Core.verifyProgram p opts).toBaseIO with
    | .ok rs =>
      IO.println s!"{repr vcgen}: {rs.toList.map fun r => s!"{r.obligation.label}: {r.formatOutcome}"}"
    | .error e => IO.println s!"{repr vcgen}: rejected: {((e.splitOn "\n")[1]?).getD e}"

/--
info: Core.VCGenMode.symbolic: rejected: Function 'kf': a function declaration cannot be a constructor; constructors come only from datatype declarations
Core.VCGenMode.wp: rejected: Function 'kf': a function declaration cannot be a constructor; constructors come only from datatype declarations
-/
#guard_msgs in
#eval verdicts true

-- With `kf` an ordinary function, the obligation fails.
/--
info: Core.VCGenMode.symbolic: [differ: ❌ fail]
Core.VCGenMode.wp: [differ: ❌ fail]
-/
#guard_msgs in
#eval verdicts false

end Strata.ConstrDeclTypeCheckTest
