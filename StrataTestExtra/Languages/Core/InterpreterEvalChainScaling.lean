/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core.Verifier
meta import Strata.Languages.Core.ProgramEvalM
meta import StrataTest.Util.Scaling
import StrataDDM.Integration.Lean.HashCommands

/-! # Scaling of `Program.interpretEntriesEval` on a chain of functions

A chain of `k` functions, `g0(x) = x + 1` and `g_i(x) = g_(i-1)(x) + g_(i-1)(x + 1)`, all inlined
(`Core.Program.inlineBodiedFunctions`), and an entry that divides by zero and then asserts
`g3(1) == g3(1)`. The run that gives the division no value stops there, and the runs
that locate the stop (`Program.callEval`) run too, so the run takes the stop-mode path, with the
lazy evaluator (`Core.runCoreEvalLazyOn`), which evaluates each argument once, so the work is
linear in `k`. The bound of 12 catches work that grows faster. The test reads the clock, so it
runs under `lake test` rather than `lake build`, where host load could fail the build. -/

meta section

namespace InterpreterEvalChainScaling

open Core Strata

private def pgm10 :=
#strata
program Core;
function g0(x : int) : int { int.add(x, 1) }
function g1(x : int) : int { int.add(g0(x), g0(int.add(x, 1))) }
function g2(x : int) : int { int.add(g1(x), g1(int.add(x, 1))) }
function g3(x : int) : int { int.add(g2(x), g2(int.add(x, 1))) }
function g4(x : int) : int { int.add(g3(x), g3(int.add(x, 1))) }
function g5(x : int) : int { int.add(g4(x), g4(int.add(x, 1))) }
function g6(x : int) : int { int.add(g5(x), g5(int.add(x, 1))) }
function g7(x : int) : int { int.add(g6(x), g6(int.add(x, 1))) }
function g8(x : int) : int { int.add(g7(x), g7(int.add(x, 1))) }
function g9(x : int) : int { int.add(g8(x), g8(int.add(x, 1))) }
procedure P(out r : int)
{
  var y : int := 0;
  r := int.div(10, y);
  assert [a]: g3(1) == g3(1);
};
#end

private def pgm40 :=
#strata
program Core;
function g0(x : int) : int { int.add(x, 1) }
function g1(x : int) : int { int.add(g0(x), g0(int.add(x, 1))) }
function g2(x : int) : int { int.add(g1(x), g1(int.add(x, 1))) }
function g3(x : int) : int { int.add(g2(x), g2(int.add(x, 1))) }
function g4(x : int) : int { int.add(g3(x), g3(int.add(x, 1))) }
function g5(x : int) : int { int.add(g4(x), g4(int.add(x, 1))) }
function g6(x : int) : int { int.add(g5(x), g5(int.add(x, 1))) }
function g7(x : int) : int { int.add(g6(x), g6(int.add(x, 1))) }
function g8(x : int) : int { int.add(g7(x), g7(int.add(x, 1))) }
function g9(x : int) : int { int.add(g8(x), g8(int.add(x, 1))) }
function g10(x : int) : int { int.add(g9(x), g9(int.add(x, 1))) }
function g11(x : int) : int { int.add(g10(x), g10(int.add(x, 1))) }
function g12(x : int) : int { int.add(g11(x), g11(int.add(x, 1))) }
function g13(x : int) : int { int.add(g12(x), g12(int.add(x, 1))) }
function g14(x : int) : int { int.add(g13(x), g13(int.add(x, 1))) }
function g15(x : int) : int { int.add(g14(x), g14(int.add(x, 1))) }
function g16(x : int) : int { int.add(g15(x), g15(int.add(x, 1))) }
function g17(x : int) : int { int.add(g16(x), g16(int.add(x, 1))) }
function g18(x : int) : int { int.add(g17(x), g17(int.add(x, 1))) }
function g19(x : int) : int { int.add(g18(x), g18(int.add(x, 1))) }
function g20(x : int) : int { int.add(g19(x), g19(int.add(x, 1))) }
function g21(x : int) : int { int.add(g20(x), g20(int.add(x, 1))) }
function g22(x : int) : int { int.add(g21(x), g21(int.add(x, 1))) }
function g23(x : int) : int { int.add(g22(x), g22(int.add(x, 1))) }
function g24(x : int) : int { int.add(g23(x), g23(int.add(x, 1))) }
function g25(x : int) : int { int.add(g24(x), g24(int.add(x, 1))) }
function g26(x : int) : int { int.add(g25(x), g25(int.add(x, 1))) }
function g27(x : int) : int { int.add(g26(x), g26(int.add(x, 1))) }
function g28(x : int) : int { int.add(g27(x), g27(int.add(x, 1))) }
function g29(x : int) : int { int.add(g28(x), g28(int.add(x, 1))) }
function g30(x : int) : int { int.add(g29(x), g29(int.add(x, 1))) }
function g31(x : int) : int { int.add(g30(x), g30(int.add(x, 1))) }
function g32(x : int) : int { int.add(g31(x), g31(int.add(x, 1))) }
function g33(x : int) : int { int.add(g32(x), g32(int.add(x, 1))) }
function g34(x : int) : int { int.add(g33(x), g33(int.add(x, 1))) }
function g35(x : int) : int { int.add(g34(x), g34(int.add(x, 1))) }
function g36(x : int) : int { int.add(g35(x), g35(int.add(x, 1))) }
function g37(x : int) : int { int.add(g36(x), g36(int.add(x, 1))) }
function g38(x : int) : int { int.add(g37(x), g37(int.add(x, 1))) }
function g39(x : int) : int { int.add(g38(x), g38(int.add(x, 1))) }
procedure P(out r : int)
{
  var y : int := 0;
  r := int.div(10, y);
  assert [a]: g3(1) == g3(1);
};
#end

/-- The type-checked program of `p`, with its bodied functions inlined. -/
private def progOf (p : StrataDDM.SourcedProgram) : Core.Program :=
  let (cst, _) := TransM.run Inhabited.default (translateProgram p)
  match Core.typeCheck { VerifyOptions.default with verbose := .quiet } cst with
  | .ok q => Core.Program.inlineBodiedFunctions q
  | .error _ => { decls := [] }

/-- Whether the run of the entry `P` of `p` stops for a picked value, with no failure. -/
private def stopsPicked (p : Core.Program) : Bool :=
  match Program.Procedure.find? p ⟨"P", ()⟩ with
  | some q => match Program.interpretEntriesEval .execute .ignore p [q] 1000 with
    | .ok o => o.diagnostics.size == 0 &&
        (o.errors.map (·.2.describe)) ==
          #["nondeterministic choice unsupported in concrete evaluation"]
    | .error _ => false
  | none => false

/-- info: true -/
#guard_msgs in
#eval StrataTest.Scaling.scalesUnder 12 stopsPicked (progOf pgm10) (progOf pgm40)

/-! A guard `ng(c, v) = if c then v + v else 0` nested `d` deep. Each argument is evaluated once,
so the run is linear in `d`. Evaluated at each read, the run doubles at each level (about 25 s at
`d = 20`), so the bound of 12 catches it. -/

private def nest10 :=
#strata
program Core;
function ng(c : bool, v : int) : int { if c then int.add(v, v) else 0 }
procedure P(out r : int)
{
  var y : int := 1;
  r := ng(true, ng(true, ng(true, ng(true, ng(true, ng(true, ng(true, ng(true, ng(true, ng(true, y
    ))))))))));
  assert [n]: r == 1024;
};
#end

private def nest40 :=
#strata
program Core;
function ng(c : bool, v : int) : int { if c then int.add(v, v) else 0 }
procedure P(out r : int)
{
  var y : int := 1;
  r := ng(true, ng(true, ng(true, ng(true, ng(true, ng(true, ng(true, ng(true, ng(true, ng(true,
    ng(true, ng(true, ng(true, ng(true, ng(true, ng(true, ng(true, ng(true, ng(true, ng(true,
    ng(true, ng(true, ng(true, ng(true, ng(true, ng(true, ng(true, ng(true, ng(true, ng(true,
    ng(true, ng(true, ng(true, ng(true, ng(true, ng(true, ng(true, ng(true, ng(true, ng(true, y
    ))))))))))))))))))))))))))))))))))))))));
  assert [n]: r == 1099511627776;
};
#end

/-- Whether the run of the entry `P` of `p` passes its assertion, with no stop. -/
private def passes (p : Core.Program) : Bool :=
  match Program.Procedure.find? p ⟨"P", ()⟩ with
  | some q => match Program.interpretEntriesEval .execute .ignore p [q] 1000 with
    | .ok o => o.diagnostics.size == 0 && o.errors.isEmpty && o.unmapped.isEmpty
    | .error _ => false
  | none => false

/-- info: true -/
#guard_msgs in
#eval StrataTest.Scaling.scalesUnder 12 passes (progOf nest10) (progOf nest40)

/-! A function that reads its parameter in two guarded siblings, `nh(c, v) = (if c then v else 0)
+ (if c then v else 0)`, nested 10 and 40 deep, and a chain of two guards, `n2(c, v) = ng(c, ng(c,
v))`, nested 5 and 20 deep: each run is linear in the nesting. -/

private def nh10 :=
#strata
program Core;
function nh(c : bool, v : int) : int { int.add(if c then v else 0, if c then v else 0) }
procedure P(out r : int)
{
  var y : int := 1;
  r := nh(true, nh(true, nh(true, nh(true, nh(true, nh(true, nh(true, nh(true, nh(true, nh(true,
    y))))))))));
  assert [n]: r == 1024;
};
#end

private def nh40 :=
#strata
program Core;
function nh(c : bool, v : int) : int { int.add(if c then v else 0, if c then v else 0) }
procedure P(out r : int)
{
  var y : int := 1;
  r := nh(true, nh(true, nh(true, nh(true, nh(true, nh(true, nh(true, nh(true, nh(true, nh(true,
    nh(true, nh(true, nh(true, nh(true, nh(true, nh(true, nh(true, nh(true, nh(true, nh(true,
    nh(true, nh(true, nh(true, nh(true, nh(true, nh(true, nh(true, nh(true, nh(true, nh(true,
    nh(true, nh(true, nh(true, nh(true, nh(true, nh(true, nh(true, nh(true, nh(true, nh(true,
    y))))))))))))))))))))))))))))))))))))))));
  assert [n]: r == 1099511627776;
};
#end

private def n2x5 :=
#strata
program Core;
function ng(c : bool, v : int) : int { if c then int.add(v, v) else 0 }
function n2(c : bool, v : int) : int { ng(c, ng(c, v)) }
procedure P(out r : int)
{
  var y : int := 1;
  r := n2(true, n2(true, n2(true, n2(true, n2(true, y)))));
  assert [n]: r == 1024;
};
#end

private def n2x20 :=
#strata
program Core;
function ng(c : bool, v : int) : int { if c then int.add(v, v) else 0 }
function n2(c : bool, v : int) : int { ng(c, ng(c, v)) }
procedure P(out r : int)
{
  var y : int := 1;
  r := n2(true, n2(true, n2(true, n2(true, n2(true, n2(true, n2(true, n2(true, n2(true, n2(true,
    n2(true, n2(true, n2(true, n2(true, n2(true, n2(true, n2(true, n2(true, n2(true, n2(true,
    y))))))))))))))))))));
  assert [n]: r == 1099511627776;
};
#end

/-- info: true -/
#guard_msgs in
#eval StrataTest.Scaling.scalesUnder 12 passes (progOf nh10) (progOf nh40)

/-- info: true -/
#guard_msgs in
#eval StrataTest.Scaling.scalesUnder 12 passes (progOf n2x5) (progOf n2x20)

end InterpreterEvalChainScaling

end
