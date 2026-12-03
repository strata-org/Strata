/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
import StrataDDM.Integration.Lean.HashCommands

/-! # Counterexamples for callee preconditions checked at a call site

`callElim` replaces a call with an `assert` of each non-free callee precondition
(labelled `$__callElimAssert_…`). Upstream of `callElim` the check is the precondition
assert event the call raises at entry, so a counterexample is claimed at the source
call. In `--vcgen wp` the obligation program declares the havocked caller variables
with `init x := *`; their model values are read back, so the claim reaches the source.
-/

meta section

namespace Strata.CallSitePreconditionTest

/-- Quiet verification with the WP and SSA phases (`--vcgen wp`), lifting counterexamples as
    for SARIF output under `advisory` (`outputSarif`), so that the reconstruction is recorded. -/
private def wpOptions : Core.VerifyOptions :=
  { Core.VerifyOptions.quiet with vcgen := .wp, outputSarif := true, celMode := some .advisory }

/-- A printed statement list without its source-position annotations (which move with
    any edit of this file). -/
private def dropProvenance (s : String) : String :=
  match s.splitOn "#[<[provenance]: " with
  | [] => s
  | first :: rest =>
    first ++ String.join (rest.map fun piece =>
      match piece.splitOn ">] " with
      | _ :: tail => ">] ".intercalate tail
      | [] => piece)

/-- Print each obligation's verdict, whether its counterexample was claimed, and the
    statements the claim starts from (the source unit). -/
private def report (env : StrataDDM.Program) : IO Unit := do
  let rs ← Core.verify env (options := wpOptions)
  for r in rs do
    let verdict := match r.outcome with
      | .ok o => ((toString (Std.format o.validityProperty)).splitOn "\n").headD ""
      | .error _ => "error"
    let (claimed, start) := match r.reconstruction with
      | .reconstructed o =>
        (o.isFail, match o.claim with
          | some (c, _) => match c.cfg with
            | .stmts ss _ => dropProvenance (toString (Std.format ss))
            | _ => "not a statement list"
          | none => "no claim")
      | _ => (false, "not lifted")
    IO.println s!"{r.obligation.label}: {verdict} claimed={claimed}\n{start}"

/-- A havocked local passed to a callee whose precondition it may violate. -/
private def havocLocalPgm :=
#strata
program Core;

procedure P(x : int, z : int)
spec {
  requires x == z;
}
{
};

procedure Test()
{
  var y : int;
  havoc y;
  call P(y, 0);
};

#end

/--
info: $__callElimAssert_P_requires_0_2: sat claimed=true
{
  var y : int;
  havoc y;
  call P(y, 0);
}
-/
#guard_msgs in
#eval report havocLocalPgm

/-- The failing call sits inside a callee's body and under a branch. -/
private def nestedCallPgm :=
#strata
program Core;

procedure P(x : int)
spec {
  requires int.gt(x, 0);
}
{
};

procedure Q(a : int)
{
  if (int.lt(a, 10)) {
    call P(a);
  }
};

procedure Test(b : int)
{
  call Q(b);
};

#end

/--
info: $__callElimAssert_P_requires_0_1: sat claimed=true
{
  if int.lt(a, 10) {
    call P(a);
  }
  else {}
}
-/
#guard_msgs in
#eval report nestedCallPgm

end Strata.CallSitePreconditionTest

end -- meta section
