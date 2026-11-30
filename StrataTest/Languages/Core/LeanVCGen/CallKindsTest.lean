/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import StrataTest.Languages.Core.LeanVCGen.Helpers
import Strata.Languages.Core.Monadic.LeanVCGen.Env
import Strata.Languages.Core.Monadic.LeanVCGen.Driver
import Strata.Languages.Core
import Strata.Languages.Core.DDMTransform.Translate
import StrataDDM.Integration.Lean.HashCommands

/-! # The Lean modes on calls of opaque, abstract and polymorphic callees

In body mode a call of an opaque callee (a body marked `opaque`, or no body) runs the callee's
contract (`opaqueCall`): the outputs are havocked to values with a write-back, and the
postconditions are assumed. The generic VC generator stops at the havoc, which the closers read
with `wp_opaqueCall`. Each test prints one line per goal, as `CallTest` does, in both modes:

- `opaqueInc`: `Use` calls `Inc`, whose body `r := x + 1` is marked opaque and whose `ensures`
  says `r > x`. The caller's assertion `zgt` follows from the `ensures` and is valid; `zeq`, which
  only the body gives, is unknown. `Inc`'s own postcondition is valid for the entry `Inc`, whose
  body is verified against it;
- `absCallee`: `UseAbs` calls `Abs`, which has no body, a `requires x ≥ 0` and an
  `ensures r ≥ x`; the precondition check at the call and the caller's assertion are valid. An
  abstract entry procedure has no body: its postcondition `apost` is unknown;
- `polyCallee`: `UseInt` and `UseBool` call the polymorphic `Id<a>`, whose `ensures` says
  `r == x`, at `int` and at `bool`. A call runs `Id` instantiated at the call's type arguments,
  which the generator's tactics evaluate to a literal procedure (`readPoly`). The callers'
  assertions `zu` and `cb` follow from the instance's body and are valid; `zbad` and `cbad` are
  false and unknown; `Id`'s postcondition is valid, for the entry `Id` and on the runs of both
  callers.
- `polyRec`: `UseRep` calls the recursive polymorphic `Rep<a>` at `int` and at `bool`. A call of a
  recursive callee is read through the callee's contract at the type arguments of the calls runs
  make (`lean_wp_refine_contracts`), and the body of each instance is proved against its contract;
  the callers' assertions `zr` and `cr` follow from the `ensures`, `zrbad` is false and unknown,
  and `Rep`'s own goals are valid;
- `polyLoop`: `UseFill` calls the polymorphic `Fill<a>`, whose body has a loop, at `int`. On the
  machine semantics the call is read through the contract of `Fill`'s instance; `fz` is valid and
  `fzbad` unknown.
-/

namespace Core.Monadic.LeanVCGen.CallKindsTest

open Lean Strata Strata.LeanVCGen Core.Monadic.LeanVCGen Core.Monadic.LeanVCGen.TestHelpers

/-- The options of the tests, verifying the procedures `procs` (all when `none`). -/
def testOpts (procs : Option (List String) := none) : LeanOptions :=
  { proceduresToVerify := procs }

/-- `Inc(x) returns (r)`, opaque, ensures `r > x`; `Use(u)` calls it. -/
def opaqueIncPgm : StrataDDM.Program :=
#strata
program Core;

procedure Inc(x : int, out r : int)
spec {
  ensures [rgt]: (int.gt(r, x));
}
opaque {
  r := int.add(x, 1);
};

procedure Use(u : int, out z : int)
{
  call Inc(u, out z);
  assert [zgt]: int.gt(z, u);
  assert [zeq]: z == int.add(u, 1);
};
#end

/-- `opaqueIncPgm`, type-checked. -/
def opaqueInc : Core.Program := tc opaqueIncPgm

/--
info: rgt: valid
zgt: valid
zeq: unknown (tactic)
-/
#guard_msgs in
#eval verdicts opaqueInc testOpts

/--
info: rgt: valid
zgt: valid
zeq: unknown (tactic)
-/
#guard_msgs in
#eval verdicts opaqueInc testOpts (mode := .step)

/-- `Abs(x) returns (r)`, without body, requires `x ≥ 0` and ensures `r ≥ x`; `UseAbs(u)`, with
`u ≥ 0`, calls it. -/
def absCalleePgm : StrataDDM.Program :=
#strata
program Core;

procedure Abs(x : int, out r : int)
spec {
  requires [xnn]: (int.ge(x, 0));
  ensures [apost]: (int.ge(r, x));
};

procedure UseAbs(u : int, out z : int)
spec {
  requires [unn]: (int.ge(u, 0));
}
{
  call Abs(u, out z);
  assert [znn]: int.ge(z, 0);
};
#end

/-- `absCalleePgm`, type-checked. -/
def absCallee : Core.Program := tc absCalleePgm

/--
info: apost: unknown (tactic)
$__callElimAssert_xnn_2: valid
znn: valid
-/
#guard_msgs in
#eval verdicts absCallee testOpts

/--
info: apost: unknown (tactic)
$__callElimAssert_xnn_2: valid
znn: valid
-/
#guard_msgs in
#eval verdicts absCallee testOpts (mode := .step)

/-- The polymorphic `Id<a>(x) returns (r)`, ensures `r == x`; `UseInt(u)` calls it at `int` and
`UseBool(b)` at `bool`. -/
def polyCalleePgm : StrataDDM.Program :=
#strata
program Core;

procedure Id<a>(x : a, out r : a)
spec {
  ensures [ideq]: (r == x);
}
{
  r := x;
};

procedure UseInt(u : int, out z : int)
{
  call Id(u, out z);
  assert [zu]: z == u;
  assert [zbad]: z == int.add(u, 1);
};

procedure UseBool(b : bool, out c : bool)
{
  call Id(b, out c);
  assert [cb]: c == b;
  assert [cbad]: c == !b;
};
#end

/-- `polyCalleePgm`, type-checked. -/
def polyCallee : Core.Program := tc polyCalleePgm

/--
info: ideq: valid
zu: valid
zbad: unknown (tactic)
cb: valid
cbad: unknown (tactic)
-/
#guard_msgs in
#eval verdicts polyCallee testOpts

/--
info: ideq: valid
zu: valid
zbad: unknown (tactic)
cb: valid
cbad: unknown (tactic)
-/
#guard_msgs in
#eval verdicts polyCallee testOpts (mode := .step)

/-- The options of the tests with recursive and looping polymorphic callees, eight certificates
at a time. -/
def polyOpts : LeanOptions := { jobs := 8 }

/-- The recursive polymorphic `Rep<a>(n, x) returns (r)`, `n ≥ 0`, ensures `r == x`; `UseRep(u, b)`
calls it at `int` and at `bool`. -/
def polyRecPgm : StrataDDM.Program :=
#strata
program Core;

procedure Rep<a>(n : int, x : a, out r : a)
spec {
  requires [rnn]: (int.ge(n, 0));
  ensures [req]: (r == x);
}
{
  if (n == 0) {
    r := x;
  } else {
    call Rep(int.sub(n, 1), x, out r);
  }
};

procedure UseRep(u : int, b : bool, out z : int, out c : bool)
{
  call Rep(3, u, out z);
  assert [zr]: z == u;
  assert [zrbad]: z == int.add(u, 1);
  call Rep(2, b, out c);
  assert [cr]: c == b;
};
#end

/-- `polyRecPgm`, type-checked. -/
def polyRec : Core.Program := tc polyRecPgm

/--
info: $__callElimAssert_rnn_3: valid
req: valid
$__callElimAssert_rnn_8: valid
zr: valid
zrbad: unknown (tactic)
$__callElimAssert_rnn_13: valid
cr: valid
-/
#guard_msgs in
#eval verdicts polyRec polyOpts

/--
info: $__callElimAssert_rnn_3: valid
req: valid
$__callElimAssert_rnn_8: valid
zr: valid
zrbad: unknown (tactic)
$__callElimAssert_rnn_13: valid
cr: valid
-/
#guard_msgs in
#eval verdicts polyRec polyOpts (mode := .step)

/-- The polymorphic `Fill<a>(n, x) returns (r)`, `n ≥ 0`, ensures `r == x`, whose body has a loop;
`UseFill(u)` calls it at `int`. -/
def polyLoopPgm : StrataDDM.Program :=
#strata
program Core;

procedure Fill<a>(n : int, x : a, out r : a)
spec {
  requires [fnn]: (int.ge(n, 0));
  ensures [feq]: (r == x);
}
{
  r := x;
  var i : int := 0;
  while (int.lt(i, n))
    invariant (r == x)
  {
    r := x;
    i := int.add(i, 1);
  }
};

procedure UseFill(u : int, out z : int)
{
  call Fill(4, u, out z);
  assert [fz]: z == u;
  assert [fzbad]: z == int.add(u, 2);
};
#end

/-- `polyLoopPgm`, type-checked. -/
def polyLoop : Core.Program := tc polyLoopPgm

/--
info: feq: valid
$__callElimAssert_fnn_3: valid
fz: valid
fzbad: unknown (tactic)
insertLoopInvAssert_entry_invariant_loop_5_0: valid
insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_5_0: valid
-/
#guard_msgs in
#eval verdicts polyLoop polyOpts

/--
info: feq: valid
$__callElimAssert_fnn_3: valid
fz: valid
fzbad: unknown (tactic)
insertLoopInvAssert_entry_invariant_loop_5_0: valid
insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_5_0: valid
-/
#guard_msgs in
#eval verdicts polyLoop polyOpts (mode := .step)

end Core.Monadic.LeanVCGen.CallKindsTest
