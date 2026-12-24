/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core.Verifier
meta import Strata.Languages.Core.InterpCompare
import StrataDDM.Integration.Lean.HashCommands

/-! # Time of `InterpCompare.compareEntries` against the statement interpreter

A chain of 40 functions, `g0(x) = x + 1` and `g_i(x) = g_(i-1)(x) + g_(i-1)(x + 1) +
g_(i-1)(x + 2)`, all inlined (`Core.Program.inlineBodiedFunctions`), and 20 entries that each set
`r := g3(1)` and assert `r == r`. `compareEntries` runs each entry under the statement interpreter
and under `EvalM` three times (the run, the run without defaults and the probe of the outputs,
`InterpCompare.evalMPickedOf`), from `Program.EvalPrep`s built once for all entries, so it takes a
bounded multiple of the time of the statement interpreter alone: about 8 times (`#eval`, fastest
of five runs: 250 ms against 30 ms). A
preparation built for each probe run makes it about 150 times. The test fails above 30 times. It
reads the clock, so it runs under `lake test` rather than `lake build`, where host load could fail
the build. -/

meta section

namespace InterpCompareTiming

open Core Strata

private def pgm :=
#strata
program Core;
function g0(x : int) : int { int.add(x, 1) }
function g1(x : int) : int { int.add(int.add(g0(x), g0(int.add(x, 1))), g0(int.add(x, 2))) }
function g2(x : int) : int { int.add(int.add(g1(x), g1(int.add(x, 1))), g1(int.add(x, 2))) }
function g3(x : int) : int { int.add(int.add(g2(x), g2(int.add(x, 1))), g2(int.add(x, 2))) }
function g4(x : int) : int { int.add(int.add(g3(x), g3(int.add(x, 1))), g3(int.add(x, 2))) }
function g5(x : int) : int { int.add(int.add(g4(x), g4(int.add(x, 1))), g4(int.add(x, 2))) }
function g6(x : int) : int { int.add(int.add(g5(x), g5(int.add(x, 1))), g5(int.add(x, 2))) }
function g7(x : int) : int { int.add(int.add(g6(x), g6(int.add(x, 1))), g6(int.add(x, 2))) }
function g8(x : int) : int { int.add(int.add(g7(x), g7(int.add(x, 1))), g7(int.add(x, 2))) }
function g9(x : int) : int { int.add(int.add(g8(x), g8(int.add(x, 1))), g8(int.add(x, 2))) }
function g10(x : int) : int { int.add(int.add(g9(x), g9(int.add(x, 1))), g9(int.add(x, 2))) }
function g11(x : int) : int { int.add(int.add(g10(x), g10(int.add(x, 1))), g10(int.add(x, 2))) }
function g12(x : int) : int { int.add(int.add(g11(x), g11(int.add(x, 1))), g11(int.add(x, 2))) }
function g13(x : int) : int { int.add(int.add(g12(x), g12(int.add(x, 1))), g12(int.add(x, 2))) }
function g14(x : int) : int { int.add(int.add(g13(x), g13(int.add(x, 1))), g13(int.add(x, 2))) }
function g15(x : int) : int { int.add(int.add(g14(x), g14(int.add(x, 1))), g14(int.add(x, 2))) }
function g16(x : int) : int { int.add(int.add(g15(x), g15(int.add(x, 1))), g15(int.add(x, 2))) }
function g17(x : int) : int { int.add(int.add(g16(x), g16(int.add(x, 1))), g16(int.add(x, 2))) }
function g18(x : int) : int { int.add(int.add(g17(x), g17(int.add(x, 1))), g17(int.add(x, 2))) }
function g19(x : int) : int { int.add(int.add(g18(x), g18(int.add(x, 1))), g18(int.add(x, 2))) }
function g20(x : int) : int { int.add(int.add(g19(x), g19(int.add(x, 1))), g19(int.add(x, 2))) }
function g21(x : int) : int { int.add(int.add(g20(x), g20(int.add(x, 1))), g20(int.add(x, 2))) }
function g22(x : int) : int { int.add(int.add(g21(x), g21(int.add(x, 1))), g21(int.add(x, 2))) }
function g23(x : int) : int { int.add(int.add(g22(x), g22(int.add(x, 1))), g22(int.add(x, 2))) }
function g24(x : int) : int { int.add(int.add(g23(x), g23(int.add(x, 1))), g23(int.add(x, 2))) }
function g25(x : int) : int { int.add(int.add(g24(x), g24(int.add(x, 1))), g24(int.add(x, 2))) }
function g26(x : int) : int { int.add(int.add(g25(x), g25(int.add(x, 1))), g25(int.add(x, 2))) }
function g27(x : int) : int { int.add(int.add(g26(x), g26(int.add(x, 1))), g26(int.add(x, 2))) }
function g28(x : int) : int { int.add(int.add(g27(x), g27(int.add(x, 1))), g27(int.add(x, 2))) }
function g29(x : int) : int { int.add(int.add(g28(x), g28(int.add(x, 1))), g28(int.add(x, 2))) }
function g30(x : int) : int { int.add(int.add(g29(x), g29(int.add(x, 1))), g29(int.add(x, 2))) }
function g31(x : int) : int { int.add(int.add(g30(x), g30(int.add(x, 1))), g30(int.add(x, 2))) }
function g32(x : int) : int { int.add(int.add(g31(x), g31(int.add(x, 1))), g31(int.add(x, 2))) }
function g33(x : int) : int { int.add(int.add(g32(x), g32(int.add(x, 1))), g32(int.add(x, 2))) }
function g34(x : int) : int { int.add(int.add(g33(x), g33(int.add(x, 1))), g33(int.add(x, 2))) }
function g35(x : int) : int { int.add(int.add(g34(x), g34(int.add(x, 1))), g34(int.add(x, 2))) }
function g36(x : int) : int { int.add(int.add(g35(x), g35(int.add(x, 1))), g35(int.add(x, 2))) }
function g37(x : int) : int { int.add(int.add(g36(x), g36(int.add(x, 1))), g36(int.add(x, 2))) }
function g38(x : int) : int { int.add(int.add(g37(x), g37(int.add(x, 1))), g37(int.add(x, 2))) }
function g39(x : int) : int { int.add(int.add(g38(x), g38(int.add(x, 1))), g38(int.add(x, 2))) }
procedure P0(out r : int)
{
  r := g3(1);
  assert [a0]: r == r;
};
procedure P1(out r : int)
{
  r := g3(1);
  assert [a1]: r == r;
};
procedure P2(out r : int)
{
  r := g3(1);
  assert [a2]: r == r;
};
procedure P3(out r : int)
{
  r := g3(1);
  assert [a3]: r == r;
};
procedure P4(out r : int)
{
  r := g3(1);
  assert [a4]: r == r;
};
procedure P5(out r : int)
{
  r := g3(1);
  assert [a5]: r == r;
};
procedure P6(out r : int)
{
  r := g3(1);
  assert [a6]: r == r;
};
procedure P7(out r : int)
{
  r := g3(1);
  assert [a7]: r == r;
};
procedure P8(out r : int)
{
  r := g3(1);
  assert [a8]: r == r;
};
procedure P9(out r : int)
{
  r := g3(1);
  assert [a9]: r == r;
};
procedure P10(out r : int)
{
  r := g3(1);
  assert [a10]: r == r;
};
procedure P11(out r : int)
{
  r := g3(1);
  assert [a11]: r == r;
};
procedure P12(out r : int)
{
  r := g3(1);
  assert [a12]: r == r;
};
procedure P13(out r : int)
{
  r := g3(1);
  assert [a13]: r == r;
};
procedure P14(out r : int)
{
  r := g3(1);
  assert [a14]: r == r;
};
procedure P15(out r : int)
{
  r := g3(1);
  assert [a15]: r == r;
};
procedure P16(out r : int)
{
  r := g3(1);
  assert [a16]: r == r;
};
procedure P17(out r : int)
{
  r := g3(1);
  assert [a17]: r == r;
};
procedure P18(out r : int)
{
  r := g3(1);
  assert [a18]: r == r;
};
procedure P19(out r : int)
{
  r := g3(1);
  assert [a19]: r == r;
};
#end

private def prog : Core.Program :=
  let (cst, _) := TransM.run Inhabited.default (translateProgram pgm)
  match Core.typeCheck { VerifyOptions.default with verbose := .quiet } cst with
  | .ok p => Core.Program.inlineBodiedFunctions p
  | .error _ => { decls := [] }

private def entries : List Core.Procedure :=
  prog.decls.filterMap fun d => match d with | .proc p _ => some p | _ => none

/-- The fastest of five runs of `act`, in nanoseconds, and whether every run returned `true`. -/
private def fastest (act : Unit → IO Bool) : IO (Bool × Nat) := do
  let mut ok := true
  let mut best := 0
  for i in [0:5] do
    let t0 ← IO.monoNanosNow
    let r ← act ()
    let t1 ← IO.monoNanosNow
    ok := ok && r
    best := if i == 0 then t1 - t0 else min best (t1 - t0)
  return (ok, best)

/-- Whether `compareEntries` on the 20 entries agrees on every row and takes less than 30 times
    as long as `Program.interpretEntries` on them. The program is a parameter, so that no run is
    compiled into a constant computed once. -/
private def withinThirtyTimes (prog : Core.Program) (entries : List Core.Procedure) : IO Bool := do
  let (okL, tL) ← fastest fun _ => do
    let r ← IO.lazyPure fun _ => Core.Program.interpretEntries .execute prog entries 1000
    return r.toOption.isSome
  let (okC, tC) ← fastest fun _ => do
    let r ← Core.InterpCompare.compareEntries .execute prog entries 1000
    return match r with
      | .ok rows => rows.length == 20 && rows.all (·.agree)
      | .error _ => false
  return okL && okC && tC < 30 * tL

/-- info: true -/
#guard_msgs in
#eval withinThirtyTimes prog entries

/-! A guard `ng(c, v) = if c then v + v else 0`, nested 20 deep. Each argument is evaluated once,
so the run takes a bounded multiple of the time of the statement interpreter (about 4 times:
18 ms against 5 ms, fastest of five runs), not one that doubles at each level of nesting. The
test fails above 30 times. -/

private def pgmNest :=
#strata
program Core;
function ng(c : bool, v : int) : int { if c then int.add(v, v) else 0 }
procedure N(out r : int)
{
  var y : int := 1;
  r := ng(true, ng(true, ng(true, ng(true, ng(true, ng(true,
    ng(true, ng(true, ng(true, ng(true,
    ng(true, ng(true, ng(true, ng(true, ng(true, ng(true, ng(true, ng(true, ng(true, ng(true, y
    ))))))))))))))))))));
  assert [n]: r == 1048576;
};
#end

private def progNest : Core.Program :=
  let (cst, _) := TransM.run Inhabited.default (translateProgram pgmNest)
  match Core.typeCheck { VerifyOptions.default with verbose := .quiet } cst with
  | .ok p => Core.Program.inlineBodiedFunctions p
  | .error _ => { decls := [] }

/-- Whether `Program.interpretEntriesEval` on `entries` of `prog`, by default all its entries,
    passes every assertion, or with `stops` stops each entry for a picked value, and takes less
    than 30 times as long as `Program.interpretEntries` on them. -/
private def nestWithinThirtyTimes (prog : Core.Program)
    (names : Option (List String) := none) (stops : Bool := false) : IO Bool := do
  let entries := prog.decls.filterMap fun d => match d with
    | .proc p _ => if names.all (·.contains p.header.name.name) then some p else none
    | _ => none
  let (okL, tL) ← fastest fun _ => do
    let r ← IO.lazyPure fun _ => Core.Program.interpretEntries .execute prog entries 1000
    return r.toOption.isSome
  let (okE, tE) ← fastest fun _ => do
    let r ← IO.lazyPure fun _ =>
      Core.Program.interpretEntriesEval .execute .ignore prog entries 1000
    return match r with
      | .ok o => !entries.isEmpty && o.unmapped.isEmpty && o.diagnostics.isEmpty &&
        if stops then o.errors.all (·.2 matches .nondetChoiceUnsupported) &&
          o.errors.size == entries.length
        else o.errors.isEmpty
      | .error _ => false
  return okL && okE && tE < 30 * tL

/-- info: true -/
#guard_msgs in
#eval nestWithinThirtyTimes progNest

/-! Guards in chains of inline functions, each entry within 30 times the time of the statement
interpreter: `pw` calls `ow` twice, which calls the guard `hw` at an argument of 128 additions
(`CapPw`); `k16` calls the guard `gbig` 16 times through `k8`, `k4` and `k2`, at a division by
zero that the guard rules out (`K16Small`); `nh` reads its parameter in two guarded siblings,
nested 20 deep (`Nh20`); `n2` is two nested calls of `ng`, nested 14 deep (`N2x14`). Fastest of
five runs, against the statement interpreter: 26 ms against 9 ms, 23 ms against 7 ms, 22 ms
against 5 ms and 23 ms against 10 ms. The recursive `sumFrom`, with a precondition, over a list
of 40 elements (`SSum40`) takes about 290 ms against 260 ms. -/

private def pgmChains :=
#strata
program Core;
function gbig(c : bool, v : int) : int
{
  if c then int.add(v,
  int.add(1, int.add(2, int.add(3, int.add(4, int.add(5,
  int.add(6, int.add(7, int.add(8, int.add(9, int.add(10,
  int.add(11, int.add(12, int.add(13, int.add(14, int.add(15,
  int.add(16, int.add(17, int.add(18, int.add(19, int.add(20,
  int.add(21, int.add(22, int.add(23, int.add(24, int.add(25,
  int.add(26, int.add(27, int.add(28, int.add(29, int.add(30,
  int.add(31, int.add(32, int.add(33, int.add(34, int.add(35,
  int.add(36, int.add(37, int.add(38, int.add(39, int.add(40,
  int.add(41, int.add(42, int.add(43, int.add(44, int.add(45,
  int.add(46, int.add(47, int.add(48, int.add(49, int.add(50,
  int.add(51, int.add(52, int.add(53, int.add(54, int.add(55,
  int.add(56, int.add(57, int.add(58, int.add(59, int.add(60,
  int.add(61, int.add(62, int.add(63, int.add(64, int.add(65,
  int.add(66, int.add(67, int.add(68, int.add(69, int.add(70,
  int.add(71, int.add(72, int.add(73, int.add(74, int.add(75,
  int.add(76, int.add(77, int.add(78, int.add(79, int.add(80,
  int.add(81, int.add(82, int.add(83, int.add(84, int.add(85,
  int.add(86, int.add(87, int.add(88, int.add(89, int.add(90,
  int.add(91, int.add(92, int.add(93, int.add(94, int.add(95,
  int.add(96, int.add(97, int.add(98, int.add(99, int.add(100,
  0)))))))))))))))))))))))))
  )))))))))))))))))))))))))
  )))))))))))))))))))))))))
  )))))))))))))))))))))))))) else 0
}
function k2(c : bool, v : int) : int { int.add(gbig(c, v), gbig(c, v)) }
function k4(c : bool, v : int) : int { int.add(k2(c, v), k2(c, v)) }
function k8(c : bool, v : int) : int { int.add(k4(c, v), k4(c, v)) }
function k16(c : bool, v : int) : int { int.add(k8(c, v), k8(c, v)) }
function ng(c : bool, v : int) : int { if c then int.add(v, v) else 0 }
function nh(c : bool, v : int) : int { int.add(if c then v else 0, if c then v else 0) }
function n2(c : bool, v : int) : int { ng(c, ng(c, v)) }
function hw(c : bool, v : int) : int { if c then int.add(int.add(v, v),
  int.add(int.add(int.add(int.add(int.add(int.add(int.add(1, 2), int.add(3, 4)),
  int.add(int.add(5, 6), int.add(7, 8))), int.add(int.add(int.add(9, 10), int.add(11, 12)),
  int.add(int.add(13, 14), int.add(15, 16)))), int.add(int.add(int.add(int.add(17, 18),
  int.add(19, 20)), int.add(int.add(21, 22), int.add(23, 24))), int.add(int.add(int.add(25, 26),
  int.add(27, 28)), int.add(int.add(29, 30), int.add(31, 32))))),
  int.add(int.add(int.add(int.add(int.add(33, 34), int.add(35, 36)), int.add(int.add(37, 38),
  int.add(39, 40))), int.add(int.add(int.add(41, 42), int.add(43, 44)), int.add(int.add(45, 46),
  int.add(47, 48)))), int.add(int.add(int.add(int.add(49, 50), int.add(51, 52)),
  int.add(int.add(53, 54), int.add(55, 56))), int.add(int.add(int.add(57, 58), int.add(59, 60)),
  int.add(int.add(61, 62), int.add(63, 64)))))),
  int.add(int.add(int.add(int.add(int.add(int.add(65, 66), int.add(67, 68)), int.add(int.add(69,
  70), int.add(71, 72))), int.add(int.add(int.add(73, 74), int.add(75, 76)), int.add(int.add(77,
  78), int.add(79, 80)))), int.add(int.add(int.add(int.add(81, 82), int.add(83, 84)),
  int.add(int.add(85, 86), int.add(87, 88))), int.add(int.add(int.add(89, 90), int.add(91, 92)),
  int.add(int.add(93, 94), int.add(95, 96))))), int.add(int.add(int.add(int.add(int.add(97, 98),
  int.add(99, 100)), int.add(int.add(101, 102), int.add(103, 104))),
  int.add(int.add(int.add(105, 106), int.add(107, 108)), int.add(int.add(109, 110), int.add(111,
  112)))), int.add(int.add(int.add(int.add(113, 114), int.add(115, 116)), int.add(int.add(117,
  118), int.add(119, 120))), int.add(int.add(int.add(121, 122), int.add(123, 124)),
  int.add(int.add(125, 126), int.add(127, 128)))))))) else 0 }
function ow(c : bool, v : int) : int { hw(c, int.add(v,
  int.add(int.add(int.add(int.add(int.add(int.add(int.add(1, 2), int.add(3, 4)),
  int.add(int.add(5, 6), int.add(7, 8))), int.add(int.add(int.add(9, 10), int.add(11, 12)),
  int.add(int.add(13, 14), int.add(15, 16)))), int.add(int.add(int.add(int.add(17, 18),
  int.add(19, 20)), int.add(int.add(21, 22), int.add(23, 24))), int.add(int.add(int.add(25, 26),
  int.add(27, 28)), int.add(int.add(29, 30), int.add(31, 32))))),
  int.add(int.add(int.add(int.add(int.add(33, 34), int.add(35, 36)), int.add(int.add(37, 38),
  int.add(39, 40))), int.add(int.add(int.add(41, 42), int.add(43, 44)), int.add(int.add(45, 46),
  int.add(47, 48)))), int.add(int.add(int.add(int.add(49, 50), int.add(51, 52)),
  int.add(int.add(53, 54), int.add(55, 56))), int.add(int.add(int.add(57, 58), int.add(59, 60)),
  int.add(int.add(61, 62), int.add(63, 64)))))),
  int.add(int.add(int.add(int.add(int.add(int.add(65, 66), int.add(67, 68)), int.add(int.add(69,
  70), int.add(71, 72))), int.add(int.add(int.add(73, 74), int.add(75, 76)), int.add(int.add(77,
  78), int.add(79, 80)))), int.add(int.add(int.add(int.add(81, 82), int.add(83, 84)),
  int.add(int.add(85, 86), int.add(87, 88))), int.add(int.add(int.add(89, 90), int.add(91, 92)),
  int.add(int.add(93, 94), int.add(95, 96))))), int.add(int.add(int.add(int.add(int.add(97, 98),
  int.add(99, 100)), int.add(int.add(101, 102), int.add(103, 104))),
  int.add(int.add(int.add(105, 106), int.add(107, 108)), int.add(int.add(109, 110), int.add(111,
  112)))), int.add(int.add(int.add(int.add(113, 114), int.add(115, 116)), int.add(int.add(117,
  118), int.add(119, 120))), int.add(int.add(int.add(121, 122), int.add(123, 124)),
  int.add(int.add(125, 126), int.add(127, 128))))))))) }
function pw(c : bool, v : int) : int { int.add(ow(c, v), ow(c, v)) }
procedure CapPw(out r : int)
{
  r := pw(true, 1);
  assert [capPw]: r == 49540;
};
procedure K16Small(out r : int)
{
  var y : int := 0;
  r := 0;
  assert [k16Small]: k16(!(y == 0), int.add(int.div(5, y), 1)) == 0;
};
procedure Nh20(out r : int)
{
  var y : int := 1;
  r := nh(true, nh(true, nh(true, nh(true, nh(true, nh(true,
    nh(true, nh(true, nh(true, nh(true,
    nh(true, nh(true, nh(true, nh(true, nh(true, nh(true, nh(true, nh(true, nh(true,
    nh(true, y))))))))))))))))))));
  assert [nh20]: r == 1048576;
};
procedure N2x14(out r : int)
{
  var y : int := 1;
  r := n2(true, n2(true, n2(true, n2(true, n2(true, n2(true, n2(true, n2(true, n2(true, n2(true,
    n2(true, n2(true, n2(true, n2(true, y))))))))))))));
  assert [n2x14]: r == 268435456;
};
procedure NgStuck12(out r : int)
{
  var y : int := 0;
  r := ng(true, ng(true, ng(true, ng(true, ng(true, ng(true,
    ng(true, ng(true, ng(true, ng(true, ng(true, ng(true, int.div(5, y)))))))))))));
  assert [ngStuck]: r == 1;
};
procedure NhStuck12(out r : int)
{
  var y : int := 0;
  r := nh(true, nh(true, nh(true, nh(true, nh(true, nh(true,
    nh(true, nh(true, nh(true, nh(true, nh(true, nh(true, int.div(5, y)))))))))))));
  assert [nhStuck]: r == 1;
};
datatype L { Nil(), Cons(hd: int, tl: L) };
rec function sumFrom(@[cases] l : L, k : int) : int
  requires [sumFrom_pre]: int.le(0, k);
{
  if L..isNil(l) then k else int.add(L..hd(l), sumFrom(L..tl(l), k))
};
procedure SSum40(out r : int)
{
  r := sumFrom(
    Cons(1, Cons(1, Cons(1, Cons(1, Cons(1, Cons(1, Cons(1, Cons(1, Cons(1, Cons(1,
    Cons(1, Cons(1, Cons(1, Cons(1, Cons(1, Cons(1, Cons(1, Cons(1, Cons(1, Cons(1,
    Cons(1, Cons(1, Cons(1, Cons(1, Cons(1, Cons(1, Cons(1, Cons(1, Cons(1, Cons(1,
    Cons(1, Cons(1, Cons(1, Cons(1, Cons(1, Cons(1, Cons(1, Cons(1, Cons(1, Cons(1,
    Nil())))))))))))))))))))))))))))))))))))))))), 0);
  assert [sSum40]: r == 40;
};
#end

private def progChains : Core.Program :=
  let (cst, _) := TransM.run Inhabited.default (translateProgram pgmChains)
  match Core.typeCheck { VerifyOptions.default with verbose := .quiet } cst with
  | .ok p => Core.Program.inlineBodiedFunctions p
  | .error _ => { decls := [] }

/-- info: true -/
#guard_msgs in
#eval nestWithinThirtyTimes progChains (some ["CapPw"])

/-- info: true -/
#guard_msgs in
#eval nestWithinThirtyTimes progChains (some ["K16Small"])

/-- info: true -/
#guard_msgs in
#eval nestWithinThirtyTimes progChains (some ["Nh20"])

/-- info: true -/
#guard_msgs in
#eval nestWithinThirtyTimes progChains (some ["N2x14"])

-- Nested calls whose innermost argument has no value, a division by zero: each read of it is
-- evaluated again, in both interpreters, so the time doubles at each level in both.
/-- info: true -/
#guard_msgs in
#eval nestWithinThirtyTimes progChains (some ["NgStuck12", "NhStuck12"]) (stops := true)

-- A recursive function with a precondition, 40 calls deep, over a list literal.
/-- info: true -/
#guard_msgs in
#eval nestWithinThirtyTimes progChains (some ["SSum40"])

end InterpCompareTiming

end

