/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import StrataTest.Languages.Core.LeanVCGen.Helpers
import StrataTest.Languages.Core.LeanVCGen.CompTest
import Strata.Languages.Core.Monadic.LeanVCGen.StepWP
import Strata.Languages.Core.Monadic.LeanVCGen.Quote
import Strata.Languages.Core
import Strata.Languages.Core.DDMTransform.Translate
import StrataDDM.Integration.Lean.HashCommands

/-! # The generic generator on the machine semantics (`lean_wp_step`)

Each test quotes a type-checked Core program as a constant (`quote_program%`) and proves the
`lean-step` certificate statement `StepCert` of every assertion of one entry procedure with
`lean_wp_step`:

- loop-free structured bodies: `incr`;
- structured loops: `countUp` (the invariant `i ≤ n`), `twin` (the inductive invariant
  `x == y && x ≤ 10`) and `CountCalls` (a loop of calls of `Inc`);
- CFG bodies: `Max` (acyclic), `CountUp` with the invariant `y ≤ n` at its cut point `loop`, and
  `CfgCall`, whose loop calls `incr`;
- calls, inlined: `caller` → `incr`, `UseMax` → the CFG procedure `Max`, and `Inc`.

Loops nested in a branch, a loop body or a labelled block (`iteLoop`, `nest`, `blockLoop`) are
certified too, and so is `two`, whose two branches end with the same loop after different `var`s.
The procedures `bad` (a false assertion) and `CountUp` without an invariant are not proved, and
`lean_wp_step` refuses a callee with a loop before the generator runs.

`lean_wp_step_calls` reads the calls of a callee that is recursive or has a loop through the
callees' contracts: `LoopCallee` → `CountCalls`, the mutually recursive `Ping` and `Pong`, and
`PingCfg`, an acyclic CFG that calls `Ping`; and from entry procedures with loops, through cut
points with divergence allowed: `PingLoop`, whose loop calls `Ping`, `PingCfgLoop`, a CFG loop that
calls `Ping`, `NestPing`, a nested loop that calls `Ping`, and `LoopOfLoops`, a loop that calls
`CountCalls`. The driver's verdicts in the mode `lean-step` close the section; verifying only
`LoopCallee`, the driver lists no goal of the loop of `CountCalls`, which `LoopCallee` reads
through its contract, as the SMT pipeline lists none.
-/

namespace Core.Monadic.LeanVCGen.StepWPTest

open Lean Strata Core.Monadic.LeanVCGen Core.Monadic.LeanVCGen.TestHelpers
open Core.Monadic.LeanVCGen.CompTest (incrPgm badPgm countUpPgm twinPgm)

open Lean Elab Term in
/-- `quote_program% v` is the quotation of the program constant `v`, as the lean modes state
certificates about a quoted program. -/
elab "quote_program% " v:ident : term => do
  let p ← unsafe evalConst Core.Program (← realizeGlobalConstNoOverload v)
  return Lean.toExpr p

/-- `incrPgm`, type-checked and quoted. -/
def incr : Core.Program := tc incrPgm
/-- The quotation of `incr`. -/
@[reducible] def incrQ : Core.Program := quote_program% incr

/-- `badPgm`, type-checked and quoted. -/
def bad : Core.Program := tc badPgm
/-- The quotation of `bad`. -/
@[reducible] def badQ : Core.Program := quote_program% bad

/-- `Max(x, y) returns (m)`, an acyclic CFG computing the maximum. -/
def cmaxPgm : StrataDDM.Program :=
#strata
program Core;
procedure Max(x : int, y : int, out m : int)
spec {
  ensures (int.ge(m, x));
  ensures (int.ge(m, y));
  ensures (m == x || m == y);
}
cfg entry {
  entry: {
    branch (int.ge(x, y)) goto then_branch else goto else_branch;
  }
  then_branch: {
    m := x;
    goto done;
  }
  else_branch: {
    m := y;
    goto done;
  }
  done: {
    return;
  }
};
#end

/-- `cmaxPgm`, type-checked and quoted. -/
def cmax : Core.Program := tc cmaxPgm
/-- The quotation of `cmax`. -/
@[reducible] def cmaxQ : Core.Program := quote_program% cmax

/-- `CountUp(n) returns (y)`, a CFG loop through the block `loop`, without an invariant. -/
def ccountUpPgm : StrataDDM.Program :=
#strata
program Core;
procedure CountUp(n : int, out y : int)
spec {
  requires (int.ge(n, 0));
  ensures (y == n);
}
cfg entry {
  entry: {
    y := 0;
    goto loop;
  }
  loop: {
    branch (int.lt(y, n)) goto body else goto done;
  }
  body: {
    y := int.add(y, 1);
    goto loop;
  }
  done: {
    return;
  }
};
#end

/-- `ccountUpPgm`, type-checked and quoted. -/
def ccountUp : Core.Program := tc ccountUpPgm
/-- The quotation of `ccountUp`. -/
@[reducible] def ccountUpQ : Core.Program := quote_program% ccountUp

/-- `CountUp` with the assertion `y ≤ n` at the head of the block `loop`. -/
def ccountUpInvPgm : StrataDDM.Program :=
#strata
program Core;
procedure CountUp(n : int, out y : int)
spec {
  requires (int.ge(n, 0));
  ensures (y == n);
}
cfg entry {
  entry: {
    y := 0;
    goto loop;
  }
  loop: {
    assert [inv]: int.le(y, n);
    branch (int.lt(y, n)) goto body else goto done;
  }
  body: {
    y := int.add(y, 1);
    goto loop;
  }
  done: {
    return;
  }
};
#end

/-- `ccountUpInvPgm`, type-checked and quoted. -/
def ccountUpInv : Core.Program := tc ccountUpInvPgm
/-- The quotation of `ccountUpInv`. -/
@[reducible] def ccountUpInvQ : Core.Program := quote_program% ccountUpInv

/-- `caller() returns (z) { call incr(1, out z); assert [zpos] z > 0 }`, with `incr` of
`CompTest`. -/
def callerPgm : StrataDDM.Program :=
#strata
program Core;
procedure incr(x : int, out y : int)
spec {
  requires [nonneg]: (int.ge(x, 0));
  ensures [pos]: (int.gt(y, 0));
}
{
  y := int.add(x, 1);
};
procedure caller(out z : int)
{
  call incr(1, out z);
  assert [zpos]: int.gt(z, 0);
};
#end

/-- `callerPgm`, type-checked and quoted. -/
def caller : Core.Program := tc callerPgm
/-- The quotation of `caller`. -/
@[reducible] def callerQ : Core.Program := quote_program% caller

/-- `Max(x, y) returns (m)` as a CFG (`Examples/CFGSimple.core.st`), and `UseMax(a)`, which calls
`Max(a, 0)` and asserts that the result is not negative. -/
def cfgCallerPgm : StrataDDM.Program :=
#strata
program Core;

procedure Max(x : int, y : int, out m : int)
spec {
  ensures [max_ge_x]: (int.ge(m, x));
  ensures [max_ge_y]: (int.ge(m, y));
}
cfg entry {
  entry: {
    branch (int.ge(x, y)) goto then_branch else goto else_branch;
  }
  then_branch: {
    m := x;
    goto done;
  }
  else_branch: {
    m := y;
    goto done;
  }
  done: {
    return;
  }
};

procedure UseMax(a : int, out r : int)
spec {
  ensures [use_ge]: (int.ge(r, a));
}
{
  call Max(a, 0, out r);
  assert [use_nn]: int.ge(r, 0);
};
#end

/-- `cfgCallerPgm`, type-checked and quoted. -/
def cfgCaller : Core.Program := tc cfgCallerPgm
/-- The quotation of `cfgCaller`. -/
@[reducible] def cfgCallerQ : Core.Program := quote_program% cfgCaller

/-- `CountCalls(n)` counts `i` up to `n` by calls of `Inc` in a loop; `LoopCallee` calls
`CountCalls`. -/
def loopCallPgm : StrataDDM.Program :=
#strata
program Core;

procedure Inc(x : int, out y : int)
spec {
  ensures [inc_post]: (y == int.add(x, 1));
}
{
  y := int.add(x, 1);
};

procedure CountCalls(n : int, out i : int)
spec {
  requires [cnn]: (int.ge(n, 0));
  ensures [cdone]: (i == n);
}
{
  i := 0;
  while (int.lt(i, n))
    invariant int.le(i, n)
  {
    call Inc(i, out i);
  }
};

procedure LoopCallee(n : int, out i : int)
spec {
  ensures [lc_post]: (int.ge(i, 0));
}
{
  call CountCalls(5, out i);
};
#end

/-- `loopCallPgm`, type-checked and quoted. -/
def loopCall : Core.Program := tc loopCallPgm
/-- The quotation of `loopCall`. -/
@[reducible] def loopCallQ : Core.Program := quote_program% loopCall

/-- `countUpPgm`, type-checked. -/
def countUp : Core.Program := tc countUpPgm
/-- The quotation of `countUp`. -/
@[reducible] def countUpQ : Core.Program := quote_program% countUp

/-- `twinPgm`, type-checked. -/
def twin : Core.Program := tc twinPgm
/-- The quotation of `twin`. -/
@[reducible] def twinQ : Core.Program := quote_program% twin

/-- `iteLoop`, a loop inside a branch, `nest`, a loop inside a loop body, and `blockLoop`, a loop
inside a labelled block that binds a variable and is left by `exit`. -/
def innerLoopsPgm : StrataDDM.Program :=
#strata
program Core;
procedure iteLoop(n : int, out i : int)
spec {
  ensures [ipos]: (int.ge(i, 0));
}
{
  i := 0;
  if (int.gt(n, 3)) {
    while (int.lt(i, n))
      invariant int.ge(i, 0)
    {
      i := int.add(i, 1);
    }
  }
};

procedure nest(n : int, out s : int)
spec {
  ensures [spos]: (int.ge(s, 0));
}
{
  var i : int := 0;
  s := 0;
  while (int.lt(i, n))
    invariant int.ge(s, 0)
  {
    var j : int := 0;
    while (int.lt(j, i))
      invariant int.ge(s, 0)
    {
      s := int.add(s, 1);
      j := int.add(j, 1);
    }
    i := int.add(i, 1);
  }
};

procedure blockLoop(n : int, out r : int)
spec {
  requires [nn]: (int.ge(n, 0));
  ensures [rn]: (r == n);
}
{
  var k : int := 0;
  b1: {
    var j : int := 0;
    while (int.lt(j, n))
      invariant int.le(j, n)
    {
      j := int.add(j, 1);
    }
    k := j;
    exit b1;
  }
  r := k;
};
#end

/-- `innerLoopsPgm`, type-checked. -/
def innerLoops : Core.Program := tc innerLoopsPgm
/-- The quotation of `innerLoops`. -/
@[reducible] def innerLoopsQ : Core.Program := quote_program% innerLoops

/-- `Ping(n)` and `Pong(n)`, `n ≥ 0`, call each other on `n - 1` until `n = 0` and return
`r = 0`; `Ping` asserts the result of its call. `PingCfg(n)` calls `Ping` from an acyclic CFG. -/
def pingPongPgm : StrataDDM.Program :=
#strata
program Core;

procedure Ping(n : int, out r : int)
spec {
  requires [ping_nn]: (int.ge(n, 0));
  ensures [ping_zero]: (r == 0);
}
{
  if (n == 0) {
    r := 0;
  } else {
    call Pong(int.sub(n, 1), out r);
    assert [ping_rz]: r == 0;
  }
};

procedure Pong(n : int, out r : int)
spec {
  requires [pong_nn]: (int.ge(n, 0));
  ensures [pong_zero]: (r == 0);
}
{
  if (n == 0) {
    r := 0;
  } else {
    call Ping(int.sub(n, 1), out r);
  }
};

procedure PingCfg(n : int, out r : int)
spec {
  requires [pc_nn]: (int.ge(n, 0));
  ensures [pc_zero]: (r == 0);
}
cfg entry {
  entry: {
    call Ping(n, out r);
    goto done;
  }
  done: {
    return;
  }
};

procedure PingLoop(n : int, out r : int)
spec {
  requires [pl_nn]: (int.ge(n, 0));
}
{
  r := 0;
  while (int.lt(r, n))
    invariant int.ge(r, 0)
  {
    call Ping(r, out r);
    r := int.add(r, 1);
  }
};
#end

/-- `pingPongPgm`, type-checked. -/
def pingPong : Core.Program := tc pingPongPgm
/-- The quotation of `pingPong`. -/
@[reducible] def pingPongQ : Core.Program := quote_program% pingPong

/-- Loops of the entry procedure whose bodies call procedures read through their contracts:
`PingCfgLoop(n)` calls `Ping` in a CFG loop through the block `loop`, `NestPing(n)` calls `Ping` in
a loop nested in a loop body, and `LoopOfLoops(n)` calls `CountCalls`, which has a loop. -/
def loopContractsPgm : StrataDDM.Program :=
#strata
program Core;

procedure Inc(x : int, out y : int)
spec {
  ensures [inc_post]: (y == int.add(x, 1));
}
{
  y := int.add(x, 1);
};

procedure CountCalls(n : int, out i : int)
spec {
  requires [cnn]: (int.ge(n, 0));
  ensures [cdone]: (i == n);
}
{
  i := 0;
  while (int.lt(i, n))
    invariant int.le(i, n)
  {
    call Inc(i, out i);
  }
};

procedure Ping(n : int, out r : int)
spec {
  requires [ping_nn]: (int.ge(n, 0));
  ensures [ping_zero]: (r == 0);
}
{
  if (n == 0) {
    r := 0;
  } else {
    call Pong(int.sub(n, 1), out r);
  }
};

procedure Pong(n : int, out r : int)
spec {
  requires [pong_nn]: (int.ge(n, 0));
  ensures [pong_zero]: (r == 0);
}
{
  if (n == 0) {
    r := 0;
  } else {
    call Ping(int.sub(n, 1), out r);
  }
};

procedure PingCfgLoop(n : int, out r : int)
spec {
  requires [pcl_nn]: (int.ge(n, 0));
  ensures [pcl_post]: (int.ge(r, 0));
}
cfg entry {
  entry: {
    r := 0;
    goto loop;
  }
  loop: {
    assert [pcl_inv]: int.ge(r, 0);
    branch (int.lt(r, n)) goto body else goto done;
  }
  body: {
    call Ping(r, out r);
    assert [pcl_zero]: r == 0;
    r := int.add(r, 1);
    goto loop;
  }
  done: {
    return;
  }
};

procedure NestPing(n : int, out r : int)
spec {
  ensures [np_post]: (int.ge(r, 0));
}
{
  var i : int := 0;
  r := 0;
  while (int.lt(i, n))
    invariant int.ge(r, 0)
  {
    var j : int := 0;
    while (int.lt(j, i))
      invariant int.ge(r, 0)
    {
      call Ping(r, out r);
      j := int.add(j, 1);
    }
    i := int.add(i, 1);
  }
};

procedure LoopOfLoops(n : int, out s : int)
spec {
  requires [ll_nn]: (int.ge(n, 0));
  ensures [ll_post]: (int.ge(s, 0));
}
{
  s := 0;
  while (int.lt(s, n))
    invariant int.ge(s, 0)
  {
    call CountCalls(s, out s);
    assert [ll_s]: int.ge(s, 0);
    s := int.add(s, 1);
  }
};
#end

/-- `loopContractsPgm`, type-checked. -/
def loopContracts : Core.Program := tc loopContractsPgm
/-- The quotation of `loopContracts`. -/
@[reducible] def loopContractsQ : Core.Program := quote_program% loopContracts

/-- `CfgCall(n) returns (y)`, a CFG loop through the block `loop` whose body calls `incr`. -/
def cfgCallPgm : StrataDDM.Program :=
#strata
program Core;
procedure incr(x : int, out y : int)
spec {
  requires [nonneg]: (int.ge(x, 0));
  ensures [pos]: (int.gt(y, 0));
}
{
  y := int.add(x, 1);
};
procedure CfgCall(n : int, out y : int)
spec {
  requires (int.ge(n, 0));
  ensures (int.ge(y, 0));
}
cfg entry {
  entry: {
    y := 0;
    goto loop;
  }
  loop: {
    assert [inv]: int.ge(y, 0);
    branch (int.lt(y, n)) goto body else goto done;
  }
  body: {
    call incr(y, out y);
    goto loop;
  }
  done: {
    return;
  }
};
#end

/-- `cfgCallPgm`, type-checked. -/
def cfgCall : Core.Program := tc cfgCallPgm
/-- The quotation of `cfgCall`. -/
@[reducible] def cfgCallQ : Core.Program := quote_program% cfgCall

/-- `two(n)`: the same loop after `var a` in the `then` branch and after `var b` in the `else`
branch, so that both loop heads have the same context and statement. The parsed program gives the
two loops different source positions; `twoLoops` replaces the second by the first. -/
def twoLoopsPgm : StrataDDM.Program :=
#strata
program Core;
procedure two(n : int, out i : int)
spec {
  ensures [ipos]: (int.ge(i, 0));
}
{
  i := 0;
  if (int.gt(n, 3)) {
    var a : int := 0;
    while (int.lt(i, n))
      invariant int.ge(i, 0)
    {
      i := int.add(i, 1);
    }
  } else {
    var b : int := 1;
    while (int.lt(i, n))
      invariant int.ge(i, 0)
    {
      i := int.add(i, 1);
    }
  }
};
#end

/-- `twoLoopsPgm`, type-checked, with the loop of the `else` branch replaced by the loop of the
`then` branch. -/
def twoLoops : Core.Program :=
  let p := tc twoLoopsPgm
  { p with decls := p.decls.map fun
    | .proc pr x => .proc { pr with body := match pr.body with
        | .structured [s₀, .ite g [a, L] [b, _] md] o =>
          .structured [s₀, .ite g [a, L] [b, L] md] o
        | b => b } x
    | d => d }
/-- The quotation of `twoLoops`. -/
@[reducible] def twoLoopsQ : Core.Program := quote_program% twoLoops

-- The two loops of `two` are the same statement in the same context.
/-- info: true -/
#guard_msgs in
#eval match twoLoops.decls.findSome? fun | .proc pr _ => some pr.body | _ => none with
  | some (.structured ss _) => match sitesBodyD [] ss with
    | [d₁, d₂] => stmtEqB d₁.2.1 d₂.2.1 && d₁.1.length == d₂.1.length
    | _ => false
  | _ => false

-- The certificates below run under the CLI default heartbeat limit, `Core.leanDefaultMaxHeartbeats`
-- (400000), each by its own `set_option maxHeartbeats`; the slowest,
-- `TestTreeDestructor_ensures_0`, takes about 323000.

set_option maxHeartbeats 400000 in -- the CLI default limit of one certificate
example (a) : StepCert incrQ "incr" a := by lean_wp_step []
set_option maxHeartbeats 400000 in -- the CLI default limit of one certificate
example (a) : StepCert cmaxQ "Max" a := by lean_wp_step []
set_option maxHeartbeats 400000 in -- the CLI default limit of one certificate
example (a) : StepCert ccountUpInvQ "CountUp" a := by lean_wp_step ["loop"]
set_option maxHeartbeats 400000 in -- the CLI default limit of one certificate
example (a) : StepCert callerQ "caller" a := by lean_wp_step []
set_option maxHeartbeats 400000 in -- the CLI default limit of one certificate
example (a) : StepCert cfgCallerQ "UseMax" a := by lean_wp_step []
set_option maxHeartbeats 400000 in -- the CLI default limit of one certificate
example (a) : StepCert loopCallQ "Inc" a := by lean_wp_step []
set_option maxHeartbeats 400000 in -- the CLI default limit of one certificate
example (a) : StepCert countUpQ "countUp" a := by lean_wp_step []
set_option maxHeartbeats 400000 in -- the CLI default limit of one certificate
example (a) : StepCert twinQ "twin" a := by lean_wp_step []
set_option maxHeartbeats 400000 in -- the CLI default limit of one certificate
example (a) : StepCert loopCallQ "CountCalls" a := by lean_wp_step []

set_option maxHeartbeats 400000 in -- the CLI default limit of one certificate
example (a) : StepCert innerLoopsQ "iteLoop" a := by lean_wp_step []
set_option maxHeartbeats 400000 in -- the CLI default limit of one certificate
example (a) : StepCert innerLoopsQ "nest" a := by lean_wp_step []
set_option maxHeartbeats 400000 in -- the CLI default limit of one certificate
example (a) : StepCert innerLoopsQ "blockLoop" a := by lean_wp_step []
set_option maxHeartbeats 400000 in -- the CLI default limit of one certificate
example (a) : StepCert twoLoopsQ "two" a := by lean_wp_step []
set_option maxHeartbeats 400000 in -- the CLI default limit of one certificate
example (a) : StepCert cfgCallQ "CfgCall" a := by lean_wp_step ["loop"]

/-- error: lean_wp_step: unsupported: loop in the callee CountCalls -/
#guard_msgs in
set_option maxHeartbeats 400000 in -- the CLI default limit of one certificate
example (a) : StepCert loopCallQ "LoopCallee" a := by lean_wp_step []

set_option maxHeartbeats 400000 in -- the CLI default limit of one certificate
example (a) : StepCert loopCallQ "LoopCallee" a := by lean_wp_step_calls ["CountCalls", "Inc"]
set_option maxHeartbeats 400000 in -- the CLI default limit of one certificate
example (a) : StepCert pingPongQ "Ping" a := by lean_wp_step_calls ["Ping", "Pong"]
set_option maxHeartbeats 400000 in -- the CLI default limit of one certificate
example (a) : StepCert pingPongQ "Pong" a := by lean_wp_step_calls ["Pong", "Ping"]
set_option maxHeartbeats 400000 in -- the CLI default limit of one certificate
example (a) : StepCert pingPongQ "PingCfg" a := by lean_wp_step_calls ["Ping", "Pong"]

set_option maxHeartbeats 400000 in -- the CLI default limit of one certificate
example (a) : StepCert pingPongQ "PingLoop" a := by lean_wp_step_calls ["Ping", "Pong"]
set_option maxHeartbeats 400000 in -- the CLI default limit of one certificate
example (a) : StepCert loopContractsQ "PingCfgLoop" a := by
  lean_wp_step_calls ["Ping", "Pong"] ["loop"]
set_option maxHeartbeats 400000 in -- the CLI default limit of one certificate
example (a) : StepCert loopContractsQ "NestPing" a := by lean_wp_step_calls ["Ping", "Pong"]
set_option maxHeartbeats 400000 in -- the CLI default limit of one certificate
example (a) : StepCert loopContractsQ "LoopOfLoops" a := by
  lean_wp_step_calls ["CountCalls", "Inc"]

/--
error: not proved
a : Imperative.AssertId Expression
⊢ StepCert badQ "bad" a
-/
#guard_msgs in
set_option maxHeartbeats 400000 in -- the CLI default limit of one certificate
example (a) : StepCert badQ "bad" a := by first | lean_wp_step [] | fail "not proved"

/--
error: not proved
a : Imperative.AssertId Expression
⊢ StepCert ccountUpQ "CountUp" a
-/
#guard_msgs in
set_option maxHeartbeats 400000 in -- the CLI default limit of one certificate
example (a) : StepCert ccountUpQ "CountUp" a := by
  first | lean_wp_step ["loop"] | fail "not proved"

/--
info: done: valid
insertLoopInvAssert_entry_invariant_loop_0_0: valid
insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_0_0: valid
-/
#guard_msgs in
#eval verdicts countUp (mode := .step)

/--
info: eq: valid
le10: valid
insertLoopInvAssert_entry_invariant_loop_0_0: valid
insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_0_0: valid
-/
#guard_msgs in
#eval verdicts twin (mode := .step)

/--
info: inc_post: valid
cdone: valid
insertLoopInvAssert_entry_invariant_loop_3_0: valid
insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_3_0: valid
-/
#guard_msgs in
#eval verdicts loopCall { proceduresToVerify := some ["Inc", "CountCalls"] } (mode := .step)

/--
info: $__callElimAssert_pong_nn_2: valid
ping_rz: valid
ping_zero: valid
-/
#guard_msgs in
#eval verdicts pingPong { proceduresToVerify := some ["Ping"] } (mode := .step)

/--
info: ping_nn: valid
pc_zero: valid
$__callElimAssert_ping_nn_10: valid
insertLoopInvAssert_entry_invariant_loop_12_0: valid
insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_12_0: valid
-/
#guard_msgs in
#eval verdicts pingPong { proceduresToVerify := some ["PingCfg", "PingLoop"] } (mode := .step)

/--
info: $__callElimAssert_cnn_5: valid
lc_post: valid
-/
#guard_msgs in
#eval verdicts loopCall { proceduresToVerify := some ["LoopCallee"] } (mode := .step)

/--
info: inv: valid
nonneg: valid
CfgCall_ensures_1: valid
-/
#guard_msgs in
#eval verdicts cfgCall { proceduresToVerify := some ["CfgCall"] } (mode := .step)

/-- `countUp` without its invariant. -/
def countUpNoInvPgm : StrataDDM.Program :=
#strata
program Core;
procedure countUp(n : int, out i : int)
spec {
  requires [nn]: (int.ge(n, 0));
  ensures [done]: (int.ge(i, 0));
}
{
  i := 0;
  while (int.lt(i, n))
  {
    i := int.add(i, 1);
  }
  assert [after]: int.ge(i, 0);
};
#end

/-- `countUpNoInvPgm`, type-checked. -/
def countUpNoInv : Core.Program := tc countUpNoInvPgm

/-! A loop without an invariant, structured or a CFG cut point whose block starts with no
`assert`, is refused by the driver before any certificate runs. -/

#guard stepUnsupportedFor countUpNoInv "countUp" == some "a loop without an invariant in countUp"
#guard stepUnsupportedFor ccountUp "CountUp" == some "a loop without an invariant in CountUp"
#guard stepUnsupportedFor countUp "countUp" == none
#guard stepUnsupportedFor ccountUpInv "CountUp" == none

/--
info: after: unknown (unsupported)
done: unknown (unsupported)
-/
#guard_msgs in
#eval verdicts countUpNoInv (mode := .step)

/-- `TestTreeDestructor() ensures true`: datatype constructors and destructors in a loop-free
body. -/
def treePgm : StrataDDM.Program :=
#strata
program Core;
datatype Tree () { Leaf(val: int), Node(left: Tree, right: Tree) };
procedure TestTreeDestructor()
spec {
  ensures true;
}
{
  var t : Tree;
  var v : int;
  var l : Tree;
  var r : Tree;
  t := Leaf(42);
  v := Tree..val(t);
  assert [valIs42]: v == 42;
  t := Node(Leaf(10), Leaf(20));
  l := Tree..left(t);
  assert [leftIsLeaf]: Tree..isLeaf(l);
  assert [leftVal]: Tree..val(l) == 10;
  r := Tree..right(t);
  assert [rightIsLeaf]: Tree..isLeaf(r);
  assert [rightVal]: Tree..val(r) == 20;
};
#end

/-- `treePgm`, type-checked. -/
def tree : Core.Program := tc treePgm
/-- The quotation of `tree`. -/
@[reducible] def treeQ : Core.Program := quote_program% tree

open Lean Elab Term in
/-- `assert_id% v "l"` is the quoted id of the assertion labelled `l` of the program constant
`v`, as the driver states its certificate. -/
elab "assert_id% " v:ident l:str : term => do
  let p ← unsafe evalConst Core.Program (← realizeGlobalConstNoOverload v)
  let some s := ((procsOf p).flatMap (procAsserts p)).find? (·.id.label == l.getString)
    | throwError "no assertion {l.getString}"
  return assertIdToExpr s.id

/-! The postcondition of a loop-free structured body is certified on the unannotated iteration. -/

set_option maxHeartbeats 400000 in -- the CLI default limit of one certificate
example : StepCert treeQ "TestTreeDestructor" (assert_id% tree "TestTreeDestructor_ensures_0") :=
  by lean_wp_step []

/-- `Carry(n) returns (i, z)`: a loop with the invariant `i ≥ 0` that calls the recursive `Rec`,
read through its contract, with the output `z`, which the invariant does not mention; the call's
entry checks the type of the value `z` holds. -/
def carryPgm : StrataDDM.Program :=
#strata
program Core;
procedure Rec(n : int, out z : int)
spec {
  requires [rnn]: (int.ge(n, 0));
  ensures [rpos]: (int.ge(z, 0));
}
{
  if (int.gt(n, 0)) {
    call Rec(int.sub(n, 1), out z);
    z := int.add(z, 1);
  } else {
    z := 0;
  }
};
procedure Carry(n : int, out i : int, out z : int)
spec {
  ensures [cpos]: (int.ge(i, 0));
}
{
  i := 0;
  z := 0;
  while (int.lt(i, n))
    invariant int.ge(i, 0)
  {
    call Rec(3, out z);
    i := int.add(i, 1);
  }
};
#end

/-- `carryPgm`, type-checked. -/
def carry : Core.Program := tc carryPgm
/-- The quotation of `carry`. -/
@[reducible] def carryQ : Core.Program := quote_program% carry

/-! The loop head of `Carry` keeps the type of `z` (`TyEqs`). -/

set_option maxHeartbeats 400000 in -- the CLI default limit of one certificate
example (a) : StepCert carryQ "Carry" a := by lean_wp_step_calls ["Rec"]

/--
info: $__callElimAssert_rnn_6: valid
cpos: valid
insertLoopInvAssert_entry_invariant_loop_8_0: valid
insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_8_0: valid
-/
#guard_msgs in
#eval verdicts carry { proceduresToVerify := some ["Carry"] } (mode := .step)

end Core.Monadic.LeanVCGen.StepWPTest
