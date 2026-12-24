/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core.Verifier
meta import Strata.Languages.Core.ProgramEval
meta import Strata.Languages.Core.InterpreterEval
meta import Strata.Languages.Core.ProgramEvalM
meta import Strata.Languages.Core.InterpCompare
import StrataDDM.Integration.Lean.HashCommands

/-! # `EvalM` on maps holding datatype values, on unspecified values, on sets, and on opaque
callees in execute mode

`runCoreEvalWith` evaluates with the program's factory extended to datatype values
(`Core.extendDataLits`) and to the applications whose value Core leaves unspecified
(`Core.evalDivZero`, `Core.extendUnspecified`). The direct runs below resolve nondeterministic choices to defaults
(`ChoicePolicy.pickDefault`, the default of `EvalOpts`). Each `Map` procedure below declares a
map, without a value, which such a run resolves to the constant map literal of the value type's
default, or as that literal, and then updates and reads it at datatype keys or values; the
updates, selects and destructors compute, and a
destructor of another constructor gives the default of its result type. `PolyAbsent` and
`PolyUpd` build a constant map whose default is a constructor of the polymorphic datatype `E`,
then select from it and update it with another constructor of `E`; `PolyOther` applies a
destructor of another constructor to its default and a destructor to the result. `DivZero`
and `ModZero` divide by zero, which gives Lean's value (`x / 0 = 0`, `x % 0 = x`); `BvDiv`
divides a bitvector by zero, which gives SMT-LIB's value (all ones). In `AxDiv` an axiom fixes
`int.div(x, 0)` at `1`: the run gives integer division by zero no value, and stops there. `Opaque`
calls an opaque callee with a body: in `.contract` mode its output is havocked, so the run takes
the default `0`; in `.execute` mode
(`EvalOpts.callMode`) the body runs; `OpaqueGen` calls the generic opaque `Gen`, whose body runs
at the call's type argument. `Program.interpretEntriesEval` asserts the preconditions
first (`Program.withPrecondChecks`), so the division by zero and the destructor of another
constructor fail an assertion there, as does the division in the `assume` of `AssumeDiv`; the
division in the body of the function `fdiv` (`FDiv`) is not checked by the run. Past the failed check, or at the division of `fdiv`, the run under
`ChoicePolicy.halt` stops when it evaluates the application, whether or not a verdict reads it
(`DivRead`, `DivDead`, `PolyDesOther`, at a destructor of a polymorphic datatype), and goes on at
a destructor of the constructor of its argument (`PolyDes`) or in a branch of a conditional the
run does not take (`GuardDes`). `SetDt` computes on
sets of datatype values; `BigMap` and `BigDtMap` build maps of more than `Core.maxLitSize`
constants (`Core.extendUncapped`), at integer and at datatype keys. A program in which some
procedures already hold the checks gets them for the others, once (`Program.checkedProgram`).
`Program.interpretEntriesEval` stops at the output of the call to `Q`, which has no body and a
postcondition (`EnsDiv`, `UseSeven`), and before an assertion that reads a value picked at a
`havoc` (`HavocInt`), an `init` without a value (`InitOnly`) or a call to `Hole`, which has no
body (`LiveHole`), after the failure of an assertion before it (`ReadAfterFail`)
(`ChoicePolicy.halt`, `Program.resolveChoices`). Choices whose values no assertion reads do not
stop it: the `init` and the `havoc` of a variable and a call to `Hole` whose output is
overwritten (`DeadChoices`, and in a loop `DeadInLoop`); the call to `HoleP` still checks its
precondition (`DeadHolePre`). The tracking through the copy of a callee with a body, per map
key and through copies (`sameOf`) is exercised by `CallCopy`, `MapKeyKnown`, `MapSelfUpd`,
`MapSelfInout`, `MapSelfPicked`, `MapRecSelf`, `MapRecSwap`, `MapSelfIdx`, `MapSelfIdxPicked`,
`MapKeyPicked`,
`CopySame` and `CopyOver`. `SetOps` builds sets with the `Set`
operations and tests their members, which compute (`Core.extendSets`) at a factory with the
constructor of set values
(`Core.withSetLitChecked`, which adds it since no function body names it), as
`Program.interpretEntriesEval` runs them; `SetHavoc` reads a set declared without a value,
which a direct run resolves to the empty set. `RecBad` calls the recursive function
`sumFrom` outside its precondition: the check fails, and the run stops at the application of the
function `sumFrom$unguarded` that the checks add for outside the precondition, which has no
value under `ChoicePolicy.halt` (`Program.guardFallbacks`); a run that picks defaults gives it
the default of its output type (`Program.defineAdded`). `RecSet`, `RecMapSet` and `RecDtSet` do
the same for `setsOf`, `mapsOf` and `wOf`, whose outputs are a set, a map of sets and a
constructor holding a set. In a program that already holds the checks, which
`Program.interpretEntriesEval` runs as it is, `sumFrom$unguarded` is recognised the same way.
`RecDivDeep` divides by zero inside the recursive function `rd`, which is not inlined: the run
stops when it evaluates `int.div(10, 0)`. `Len` and `RecOk`, and the failing `LenBad`,
`RecOkBad` and `HvBad`, apply recursive functions whose destructors are guarded by a tester, or
that divide by a nonzero constant, inside their domain: the runs compute them and report each
verdict. `PruneIgn` branches
on a havocked `c` into `assume false`: with `assume`s ignored, that branch is a real run, so the
choice is not pruned (`Program.pruneBlocked`), and the run stops before the assertion that reads
`x`; `PruneInert`, whose branch holds `assume`s only, does nothing either way and is removed.

The comparison of the two interpreters (`Core.InterpCompare.compareEntries`) records the failed
precondition check both runs reach after the same failures: past it the statement interpreter
keeps the unevaluated application (`DivZero`, `RecBad`, `RecSet`) or stops on an assertion it
cannot decide (`Mask`). At a division by zero (`DivZero`, and `FDiv`, whose division is in a function body) and at the
function that stands for `sumFrom` or `setsOf` outside its precondition, `EvalM` stops, and both
runs are cut short (`DiffKind.bothShort`), as where an assertion reads the default (`Mask`).
At the call to a procedure without a body (`DiffFirst`, `UseSeven`) and at a `havoc`
(`HavocInt`) both runs stop: the statement interpreter refuses the call or cannot decide the
assertion that reads the havocked value, and `EvalM` stops at the choice. A program that
already holds the checks is compared as it is, so each check runs once. Each row records
whether `EvalM`'s observation may rest on a value it picked by default (`picked`): the value of
the function that stands for a recursive function outside its precondition (`RecBad`,
`RecSet`), or of a division by zero (`DivZero`, `FDiv`, `DiffFirst`). -/

meta section

namespace InterpreterEvalDataLitsTest

open Core Lambda Imperative Strata

set_option maxRecDepth 100000 in
private def program :=
#strata
program Core;
datatype Fld { FA(), FB() };
datatype Bx { BI(iv: int), BB(bv: bool) };
datatype L { Nil(), Cons(hd: int, tl: L) };
datatype R2 { MkR2(ra: Map int int, rb: Map int int) };
rec function sumFrom(@[cases] l : L, k : int) : int
  requires [sumFrom_pre]: int.le(0, k);
{
  if L..isNil(l) then k else int.add(L..hd(l), sumFrom(L..tl(l), k))
};
rec function rd(@[cases] l : L) : int
{
  if L..isNil(l) then int.div(10, 0) else rd(L..tl(l))
};
function uu(x : int) : int;
function imp(x : bool, y : bool) : bool { if x then y else true }
function ng(c : bool, v : int) : int { if c then int.add(v, v) else 0 }
function ngc(c : bool, v : int) : int { if c then v else (if c then 1 else 0) }
function ngb(c : bool, b : bool) : int { if c then (if b then 1 else 2) else 0 }
function ub(x : int) : bool;
function h3(c : bool, v : int, w : int) : int { if c then int.add(v, v) else w }
function f2(a : bool, b : bool, v : int) : int { if a then (if b then int.add(v, v) else 0) else 0 }
function g4(c : bool, v : int) : int { int.add(0, if c then int.add(v, v) else 0) }
function dimp(c : bool, v : int) : bool { c ==> int.add(v, v) == 0 }
function dd(c : bool, v : int) : int { int.add(1, int.mul(2, if c then int.add(v, f2(c, c, v)) else 0)) }
function sv(v : int, w : int) : int { if v == 0 then w else int.add(v, v) }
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
function hs(c : bool, v : int, w : int) : int { if c then int.add(int.add(v, v), w) else 0 }
function gs(c : bool, x : int) : int { if c then int.add(hs(c,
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
  int.add(int.add(125, 126), int.add(127, 128))))))), int.add(x, x)),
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
function divOne(x : int, y : int) : bool { imp(!(y == 0), int.div(x, y) == 1) }
function gg(x : int) : int { if int.lt(0, x) then x else uu(x) }
function w0(x : int) : int { int.add(x, x) }
inline function hh(x : int) : int { int.add(x, x) }
function w1(x : int) : int { w0(w0(x)) }
function w2(x : int) : int { w1(w1(x)) }
function w3(x : int) : int { w2(w2(x)) }
function w4(x : int) : int { w3(w3(x)) }
function w5(x : int) : int { w4(w4(x)) }
rec function len(@[cases] l : L) : int
{
  if L..isNil(l) then 0 else int.add(1, len(L..tl(l)))
};
rec function hv(@[cases] l : L) : int
{
  if L..isNil(l) then 0 else int.add(int.div(L..hd(l), 2), hv(L..tl(l)))
};
rec function setsOf(@[cases] l : L, k : int) : Set int
  requires [setsOf_pre]: int.le(0, k);
{
  if L..isNil(l) then Set.insert(Set.empty<int>(), k) else setsOf(L..tl(l), k)
};
datatype W { Wr(ws: Set int) };
rec function mapsOf(@[cases] l : L, k : int) : Map int (Set int)
  requires [mapsOf_pre]: int.le(0, k);
{
  if L..isNil(l) then mapConst<int>(Set.insert(Set.empty<int>(), k)) else mapsOf(L..tl(l), k)
};
rec function wOf(@[cases] l : L, k : int) : W
  requires [wOf_pre]: int.le(0, k);
{
  if L..isNil(l) then Wr(Set.insert(Set.empty<int>(), k)) else wOf(L..tl(l), k)
};
datatype E (V : Type) { Ab(), Pr(pv: V) };
function readF(h : Map int (Map Fld Bx), r : int, f : Fld) : Bx { h[r][f] }
function updF(h : Map int (Map Fld Bx), r : int, f : Fld, v : Bx) : Map int (Map Fld Bx)
  { h[r := h[r][f := v]] }
procedure MapDtKey(out r : int)
{
  var m : Map Fld int;
  m[FA()] := 5;
  r := m[FA()];
};
procedure MapDtSel(out r : int)
{
  var m : Map int Bx := mapConst<int>(BI(0));
  r := Bx..iv(m[1]);
};
procedure MapDtSelOther(out r : bool)
{
  var m : Map int Bx := mapConst<int>(BI(0));
  r := Bx..bv(m[1]);
};
procedure Heap(out r : int)
{
  var h : Map int (Map Fld Bx);
  h := updF(h, 0, FA(), BI(7));
  h := updF(h, 0, FB(), BI(8));
  r := Bx..iv(readF(h, 0, FA()));
};
procedure DivZero(out r : int)
{
  var y : int := 0;
  r := int.safeDiv(10, y);
};
procedure ModZero(out r : int)
{
  var y : int := 0;
  r := int.safeMod(10, y);
};
procedure Inc(x : int, out y : int)
{
  y := int.add(x, 1);
};
procedure Opaque(out r : int)
{
  call Inc(1, out r);
};
procedure Gen<U>(x : U, out y : U)
{
  var z : U;
  y := x;
};
procedure OpaqueGen(out r : int)
{
  call Gen(5, out r);
};
function fdiv(y : int) : int { int.safeDiv(10, y) }
procedure FDiv(out r : int)
{
  r := fdiv(0);
};
procedure Q(x : int, out r : int)
spec { ensures [qe]: r == int.safeDiv(10, x); };
procedure EnsDiv(out r : int)
{
  call Q(0, out r);
};
procedure AssumeDiv(out r : int)
{
  var y : int := 0;
  assume [ad]: int.safeDiv(10, y) == 0;
  r := 1;
};
procedure SetOps(out r : int)
{
  var s : Set int := Set.remove(Set.insert(Set.insert(Set.empty<int>(), 1), 2), 1);
  var t : Set int := Set.union(s, Set.insert(Set.empty<int>(), 3));
  var u : Set int := Set.intersect(t, Set.insert(Set.empty<int>(), 2));
  var w : Set int := Set.difference(t, u);
  r := 0;
  if (Set.contains(s, 2)) { r := int.add(r, 1); }
  if (!Set.contains(s, 1)) { r := int.add(r, 10); }
  if (Set.contains(t, 3)) { r := int.add(r, 100); }
  if (Set.contains(u, 2) && !Set.contains(u, 3)) { r := int.add(r, 1000); }
  if (Set.contains(w, 3) && !Set.contains(w, 2)) { r := int.add(r, 10000); }
};
procedure PolyAbsent(out r : bool)
{
  var m : Map int (E int) := mapConst<int>(Ab());
  var e : E int := m[1];
  r := E..isAb(e);
};
procedure PolyUpd(out r : int)
{
  var m : Map int (E int) := mapConst<int>(Ab());
  m[2] := Pr(7);
  var e : E int := m[2];
  r := E..pv(e);
};
procedure PolyOther(out r : int)
{
  var m : Map int (E Bx) := mapConst<int>(Ab());
  var a : Bx := E..pv(m[1]);
  r := Bx..iv(a);
};
procedure SetHavoc(out r : bool)
{
  var s : Set int;
  r := Set.contains(Set.insert(s, 4), 4);
};
procedure RecBad(out r : int)
{
  var k : int := int.neg(1);
  r := sumFrom(Nil(), k);
};
procedure RecSet(out r : bool)
{
  var k : int := int.neg(1);
  r := Set.contains(setsOf(Nil(), k), k);
};
procedure RecMapSet(out r : bool)
{
  var k : int := int.neg(1);
  var m : Map int (Set int) := mapsOf(Nil(), k);
  r := Set.contains(m[0], k);
  assert [recmapset_after]: r;
};
procedure RecDtSet(out r : bool)
{
  var k : int := int.neg(1);
  r := Set.contains(W..ws(wOf(Nil(), k)), k);
  assert [recdtset_after]: r;
};
procedure HavocInt(out r : int)
{
  r := 1;
  havoc r;
  assert [havoc0]: r == 0;
};
procedure InitOnly(out r : int)
{
  var x : int;
  r := 1;
  assert [init0]: x == 0;
};
procedure Seven(out r : int)
spec { ensures [seven]: r == 7; };
procedure UseSeven(out r : int)
{
  call Seven(out r);
  assert [is0]: r == 0;
};
procedure Mask(out r : int)
{
  var y : int := 0;
  r := int.safeDiv(10, y);
  assert [maskafter]: r == 1;
};
procedure DiffFirst(out r : int)
{
  var y : int := 0;
  call Q(0, out r);
  r := int.safeDiv(10, y);
};
procedure Hole(out r : int);
procedure HoleP(x : int, out r : int)
spec { requires [holep]: int.lt(0, x); };
procedure DeadChoices(out r : int)
{
  var x : int;
  havoc x;
  call Hole(out x);
  x := 2;
  r := x;
  assert [dead2]: r == 2;
};
procedure DeadHolePre(out r : int)
{
  var y : int := 0;
  call HoleP(0, out y);
  y := 1;
  r := y;
};
procedure LiveHole(out r : int)
{
  var x : int;
  call Hole(out x);
  r := x;
  assert [livehole]: r == 0;
};
procedure ReadAfterFail(out r : int)
{
  var x : int;
  havoc x;
  r := 0;
  assert [first]: false;
  assert [second]: x == 0;
};
procedure DeadInLoop(out r : int)
{
  var i : int := 0;
  r := 0;
  while (int.lt(i, 2)) {
    var t : int;
    havoc t;
    t := i;
    r := int.add(r, t);
    i := int.add(i, 1);
  }
  assert [loop1]: r == 1;
};
procedure DivRead(out r : int)
{
  var y : int := 0;
  r := int.safeDiv(10, y);
  assert [dr]: r == 0;
};
procedure DivDead(out r : int)
{
  var y : int := 0;
  var z : int := int.safeDiv(10, y);
  r := 1;
  assert [dd]: r == 1;
};
procedure RetPick(out r : int)
{
  var t : int;
  r := t;
};
procedure CallCopy(out r : int)
{
  call RetPick(out r);
  assert [cc]: r == 0;
};
procedure MapKeyKnown(out r : int)
{
  var m : Map int int;
  var t : int;
  m := m[1 := 5];
  m := m[2 := t];
  r := 0;
  assert [mk1]: m[1] == 0;
};
procedure MapSelfUpd(out r : int)
{
  var m : Map int int;
  m := m[0 := 0];
  m := m[0 := int.add(m[0], 1)];
  r := 0;
  assert [ms1]: m[0] == 2;
};
procedure IncAt0(inout m : Map int int)
{
  m := m[0 := int.add(m[0], 1)];
};
procedure MapSelfInout(out r : int)
{
  var m : Map int int;
  m := m[0 := 0];
  call IncAt0(inout m);
  r := 0;
  assert [ms2]: m[0] == 2;
};
procedure MapRecSelf(out r : int)
{
  var m : Map int int;
  m := m[0 := 0];
  var x : R2 := MkR2(m, m);
  x := MkR2(R2..ra(x)[0 := int.add(R2..ra(x)[0], 1)], R2..rb(x));
  r := 0;
  assert [mr1]: R2..ra(x)[0] == 2;
};
procedure MapRecSwap(out r : int)
{
  var m : Map int int;
  m := m[0 := 0];
  var n : Map int int;
  var x : R2 := MkR2(m, n);
  x := MkR2(R2..rb(x), R2..ra(x));
  r := 0;
  assert [mr2]: R2..rb(x)[0] == 1;
  assert [mr3]: R2..ra(x)[0] == 1;
};
procedure MapSelfIdx(out r : int)
{
  var m : Map int int;
  m := m[0 := 0];
  m := m[m[0] := int.add(m[0], 1)];
  r := 0;
  assert [mi1]: m[0] == 2;
};
procedure MapSelfIdxPicked(out r : int)
{
  var m : Map int int;
  m := m[m[0] := 5];
  r := 0;
  assert [mi2]: m[0] == 6;
};
procedure MapSelfPicked(out r : int)
{
  var m : Map int int;
  call IncAt0(inout m);
  r := 0;
  assert [ms3]: m[0] == 1;
};
procedure MapKeyPicked(out r : int)
{
  var m : Map int int;
  var t : int;
  m := m[1 := 5];
  m := m[2 := t];
  r := 0;
  assert [mk2]: m[2] == 0;
};
procedure CopySame(out r : int)
{
  var x : int;
  var y : int := x;
  r := 0;
  assert [same]: x == y;
};
procedure CopyOver(out r : int)
{
  var x : int;
  var y : int := x;
  x := 1;
  r := 0;
  assert [over]: y == 0;
};
procedure RecDivDeep(out r : int)
{
  r := rd(Cons(1, Cons(2, Nil())));
  assert [recDeep]: r == 0;
};
procedure GgUu(out r : int)
{
  r := gg(0);
  assert [gg7]: r == 7;
};
procedure ImpAssert(out r : int)
{
  var y : int := 0;
  r := 0;
  assert [impAssert]: imp(!(y == 0), int.div(5, y) == 1);
};
procedure Nest40(out r : int)
{
  r := hh(hh(hh(hh(hh(hh(hh(hh(hh(hh(hh(hh(hh(hh(hh(hh(hh(hh(hh(hh(hh(hh(hh(hh(hh(hh(hh(hh(hh(hh(hh(hh(hh(hh(hh(hh(hh(hh(hh(hh(1))))))))))))))))))))))))))))))))))))))));
  assert [n40]: r == 1099511627776;
};
procedure MixCfg(out r : int)
cfg entry {
  entry: {
    r := int.div(10, 0);
    goto b;
  }
  b: {
    r := uu(r);
    goto done;
  }
  done: {
    return;
  }
};
procedure CfgXfer(out r : int)
cfg entry {
  entry: {
    r := 0;
    branch (int.div(10, r) == 2) goto a else goto a;
  }
  a: {
    branch (uu(r) == 0) goto done else goto done;
  }
  done: {
    return;
  }
};
procedure IteXfer(out r : int)
{
  r := 0;
  if (int.div(10, r) == 2) { r := 1; } else { r := 1; }
  if (uu(r) == 0) { r := 2; } else { r := 2; }
};
procedure BigGuard(out r : int)
{
  var y : int := 0;
  r := 0;
  assert [bigGuard]: imp(!(y == 0), int.div(5, y) == int.add(w5(1), w5(1)));
};
procedure SmallGuard(out r : int)
{
  var y : int := 0;
  r := 0;
  assert [smallGuard]: imp(!(y == 0), int.div(5, y) == int.add(1, 1));
};
procedure LoopBack(out r : int)
{
  var y : int := 0;
  var i : int := 0;
  r := 0;
  while (if int.lt(i, 1) then true else uu(i) == 0)
  {
    i := int.add(i, 1);
    r := int.div(10, y);
  }
};
procedure LoopInv(out r : int)
{
  var y : int := 0;
  r := 0;
  while (uu(r) == 0)
    invariant int.div(10, y) == int.div(10, y)
  {
    r := 1;
  }
};
procedure Q2(x : int, out r : int)
spec { requires [q2pre]: uu(x) == 0; };
procedure CallArg(out r : int)
{
  var y : int := 0;
  call Q2(int.div(10, y), out r);
};
procedure EndBody(out r : int)
spec { ensures [endPost]: uu(r) == 0; }
{
  var y : int := 0;
  r := int.div(10, y);
};
procedure NLBig(out r : int)
{
  var y : int := 0;
  r := 0;
  assert [nlBig]: ng(!(y == 0), int.add(int.div(5, y), int.add(w5(1), w5(1)))) == 0;
};
procedure NLSmall(out r : int)
{
  var y : int := 0;
  r := 0;
  assert [nlSmall]: ng(!(y == 0), int.add(int.div(5, y), 1)) == 0;
};
procedure NCBig(out r : int)
{
  var y : int := 0;
  r := 0;
  assert [ncBig]: ngc(!(y == 0), int.add(int.div(5, y), int.add(w5(1), w5(1)))) == 0;
};
procedure H3Big(out r : int)
{
  var y : int := 0;
  r := 0;
  assert [h3Big]: !(h3(y == 0, int.add(w5(1), w5(1)), int.div(5, y)) == 0);
};
procedure H3Small(out r : int)
{
  var y : int := 0;
  r := 0;
  assert [h3Small]: !(h3(y == 0, 1, int.div(5, y)) == 0);
};
procedure F2Big(out r : int)
{
  var y : int := 0;
  r := 0;
  assert [f2Big]: f2(true, !(y == 0), int.add(int.div(5, y), int.add(w5(1), w5(1)))) == 0;
};
procedure F2Small(out r : int)
{
  var y : int := 0;
  r := 0;
  assert [f2Small]: f2(true, !(y == 0), int.add(int.div(5, y), 1)) == 0;
};
procedure G4Big(out r : int)
{
  var y : int := 0;
  r := 0;
  assert [g4Big]: g4(!(y == 0), int.add(int.div(5, y), int.add(w5(1), w5(1)))) == 0;
};
procedure G4Small(out r : int)
{
  var y : int := 0;
  r := 0;
  assert [g4Small]: g4(!(y == 0), int.add(int.div(5, y), 1)) == 0;
};
procedure DImpBig(out r : int)
{
  var y : int := 0;
  r := 0;
  assert [dImpBig]: dimp(!(y == 0), int.add(int.div(5, y), int.add(w5(1), w5(1))));
};
procedure DImpSmall(out r : int)
{
  var y : int := 0;
  r := 0;
  assert [dImpSmall]: dimp(!(y == 0), int.add(int.div(5, y), 1));
};
procedure DDeepBig(out r : int)
{
  var y : int := 0;
  r := 0;
  assert [dDeepBig]: dd(!(y == 0), int.add(int.div(5, y), int.add(w5(1), w5(1)))) == 1;
};
procedure DDeepSmall(out r : int)
{
  var y : int := 0;
  r := 0;
  assert [dDeepSmall]: dd(!(y == 0), int.add(int.div(5, y), 1)) == 1;
};
procedure SVBig(out r : int)
{
  var y : int := 0;
  r := 0;
  assert [sVBig]: !(sv(int.add(w5(1), w5(1)), int.div(5, y)) == 0);
};
procedure SVSmall(out r : int)
{
  var y : int := 0;
  r := 0;
  assert [sVSmall]: !(sv(1, int.div(5, y)) == 0);
};
procedure K2Big(out r : int)
{
  var y : int := 0;
  r := 0;
  assert [k2Big]: k2(!(y == 0), int.add(int.div(5, y), int.add(w5(1), w5(1)))) == 0;
};
procedure K2Small(out r : int)
{
  var y : int := 0;
  r := 0;
  assert [k2Small]: k2(!(y == 0), int.add(int.div(5, y), 1)) == 0;
};
procedure GbDirect(out r : int)
{
  var y : int := 0;
  r := 0;
  assert [gbDirect]: gbig(!(y == 0), int.add(int.div(5, y), 1)) == 0;
};
procedure K4Small(out r : int)
{
  var y : int := 0;
  r := 0;
  assert [k4Small]: k4(!(y == 0), int.add(int.div(5, y), 1)) == 0;
};
procedure K8Small(out r : int)
{
  var y : int := 0;
  r := 0;
  assert [k8Small]: k8(!(y == 0), int.add(int.div(5, y), 1)) == 0;
};
procedure K16Small(out r : int)
{
  var y : int := 0;
  r := 0;
  assert [k16Small]: k16(!(y == 0), int.add(int.div(5, y), 1)) == 0;
};
procedure CapPw(out r : int)
{
  r := pw(true, 1);
  assert [capPw]: r == 49540;
};
procedure CapSameType(out r : int)
{
  r := gs(true, 1);
  assert [capSameType]: r == 24770;
};
procedure NhNest(out r : int)
{
  var y : int := 1;
  r := nh(true, nh(true, nh(true, nh(true, y))));
  assert [nhNest]: r == 16;
};
procedure N2Nest(out r : int)
{
  var y : int := 1;
  r := n2(true, n2(true, n2(true, y)));
  assert [n2Nest]: r == 64;
};
procedure LazyUnread(out r : int)
{
  var y : int := 0;
  r := ng(false, int.div(5, y));
  assert [lazyUnread]: r == 0;
};
procedure LazyRead(out r : int)
{
  var y : int := 0;
  r := ng(true, int.div(5, y));
  assert [lazyRead]: r == 0;
};
procedure MixStuck(out r : int)
{
  var y : int := 0;
  r := int.div(10, y);
  r := uu(r);
};
procedure RdUu(out r : int)
{
  r := rd(Nil());
  assert [rdUu]: r == 0;
  r := uu(r);
};
procedure SumNeg1(out r : int)
{
  r := 0;
  assert [a1]: sumFrom(Nil(), int.sub(0, 1)) == int.sub(0, 1);
};
procedure SumNeg3(out r : int)
{
  r := sumFrom(Cons(2, Nil()), int.sub(0, 1));
  assert [a3]: r == 1;
};
procedure DivIndep(out r : int)
{
  var y : int := 0;
  r := int.div(10, y);
  assert [indep]: 1 == 2;
};
procedure Wide(out r : int)
{
  r := w5(1);
  assert [wide]: r == 4294967296;
};
procedure ImpGuard(out r : int)
{
  r := 0;
  assert [impGuard]: divOne(5, 0);
};
procedure Len(out r : int)
{
  r := len(Cons(1, Cons(2, Nil())));
  assert [lenOk]: r == 2;
};
procedure LenBad(out r : int)
{
  r := len(Cons(1, Cons(2, Nil())));
  assert [lenBad]: r == 3;
};
procedure RecOk(out r : int)
{
  r := sumFrom(Cons(1, Nil()), 0);
  assert [recOk]: r == 1;
};
procedure RecOkBad(out r : int)
{
  r := sumFrom(Cons(1, Nil()), 0);
  assert [recOkBad]: r == 2;
};
procedure HvBad(out r : int)
{
  r := hv(Cons(4, Cons(6, Nil())));
  assert [hvBad]: r == 0;
};
procedure PruneIgn(out r : int)
{
  var c : bool;
  var x : int := 0;
  havoc c;
  if (c) {
    x := 1;
    assume [blocked]: false;
  }
  r := 0;
  assert [pruned]: x == 0;
};
procedure PruneInert(out r : int)
{
  var c : bool;
  var x : int := 0;
  havoc c;
  if (c) {
    assume [inv]: x == 0;
    assume [blocked2]: false;
  }
  r := 0;
  assert [inert]: x == 0;
};
procedure PruneCfg(out r : int, out c : bool)
cfg entry {
  entry: { r := 0; havoc c; branch (c) goto blk else goto done; }
  blk: { assume [blocked3]: false; goto done; }
  done: { assert [prunedCfg]: r == 0; return; }
};
procedure QCK(inout k : int)
cfg entry {
  entry: { branch (int.gt(k, 0)) goto done else goto a; }
  a: { k := 1; goto entry; }
  done: { return; }
};
procedure QckCall(out r : int)
{
  var k : int := 0;
  r := 0;
  call QCK(inout k);
};
procedure SetDt(out r : int)
{
  var s : Set Fld := Set.insert(Set.insert(Set.empty<Fld>(), FA()), FB());
  s := Set.remove(s, FA());
  var t : Set Fld := Set.union(s, Set.insert(Set.empty<Fld>(), FA()));
  var u : Set Bx := Set.insert(Set.insert(Set.empty<Bx>(), BI(1)), BI(1));
  r := 0;
  if (Set.contains(s, FB())) { r := int.add(r, 1); }
  if (!Set.contains(s, FA())) { r := int.add(r, 10); }
  if (Set.contains(t, FA()) && Set.contains(t, FB())) { r := int.add(r, 100); }
  if (Set.contains(u, BI(1)) && !Set.contains(u, BI(2))) { r := int.add(r, 1000); }
};
procedure BigMap(out r : int)
{
  var m : Map int int;
  var i : int := 0;
  while (int.lt(i, 40)) {
    m[i] := i;
    i := int.add(i, 1);
  }
  r := m[33];
  assert [big]: r == 4;
};
procedure BigDtMap(out r : int)
{
  var m : Map Bx int;
  var i : int := 0;
  while (int.lt(i, 40)) {
    m[BI(i)] := i;
    i := int.add(i, 1);
  }
  r := m[BI(33)];
};
procedure PolyDes(out r : int)
{
  var e : E int := Pr(5);
  r := E..pv(e);
};
procedure GuardDes(out r : int)
{
  var e : E int := Ab();
  r := if E..isPr(e) then E..pv(e) else 0;
  assert [g1]: r == 0;
};
procedure PolyDesOther(out r : int)
{
  var e : E int := Ab();
  r := E..pv(e);
  assert [p1]: r == 0;
};
procedure BvDiv(out r : bv W8)
{
  var y : bv W8 := bv{8}(0);
  r := bv8.uDiv(bv{8}(5), y);
};
procedure DeepLit(out r : int)
{
  r := int.add(int.add(1, int.add(1, int.add(2, int.add(3, int.add(4, int.add(5, int.add(6,
    int.add(7, int.add(8, int.add(9, int.add(10, int.add(11, int.add(12, int.add(13, int.add(14,
    int.add(15, int.add(16, int.add(17, int.add(18, int.add(19, int.add(20, int.add(21, int.add(22,
    int.add(23, int.add(24, int.add(25, int.add(26, int.add(27, int.add(28, int.add(29, int.add(30,
    int.add(31, int.add(32, int.add(33, int.add(34, int.add(35, int.add(36, int.add(37, int.add(38,
    int.add(39, int.add(40, int.add(41, int.add(42, int.add(43, int.add(44, int.add(45, int.add(46,
    int.add(47, int.add(48, int.add(49, int.add(50, int.add(51, int.add(52, int.add(53, int.add(54,
    int.add(55, int.add(56, int.add(57, int.add(58, int.add(59, int.add(60, int.add(61, int.add(62,
    int.add(63, int.add(64, int.add(65, int.add(66, int.add(67, int.add(68, int.add(69, int.add(70,
    int.add(71, int.add(72, int.add(73, int.add(74, int.add(75, int.add(76, int.add(77, int.add(78,
    int.add(79, int.add(80, int.add(81, int.add(82, int.add(83, int.add(84, int.add(85, int.add(86,
    int.add(87, int.add(88, int.add(89, int.add(90, int.add(91, int.add(92, int.add(93, int.add(94,
    int.add(95, int.add(96, int.add(97, int.add(98, int.add(99,
    100)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
    ))))))))))))))))))))))), int.add(1, int.add(2, int.add(3, int.add(4, int.add(5, int.add(6,
    int.add(7, int.add(8, int.add(9, int.add(10, int.add(11, int.add(12, int.add(13, int.add(14,
    int.add(15, int.add(16, int.add(17, int.add(18, int.add(19, int.add(20, int.add(21, int.add(22,
    int.add(23, int.add(24, int.add(25, int.add(26, int.add(27, int.add(28, int.add(29, int.add(30,
    int.add(31, int.add(32, int.add(33, int.add(34, int.add(35, int.add(36, int.add(37, int.add(38,
    int.add(39, int.add(40, int.add(41, int.add(42, int.add(43, int.add(44, int.add(45, int.add(46,
    int.add(47, int.add(48, int.add(49, int.add(50, int.add(51, int.add(52, int.add(53, int.add(54,
    int.add(55, int.add(56, int.add(57, int.add(58, int.add(59, int.add(60, int.add(61, int.add(62,
    int.add(63, int.add(64, int.add(65, int.add(66, int.add(67, int.add(68, int.add(69, int.add(70,
    int.add(71, int.add(72, int.add(73, int.add(74, int.add(75, int.add(76, int.add(77, int.add(78,
    int.add(79, int.add(80, int.add(81, int.add(82, int.add(83, int.add(84, int.add(85, int.add(86,
    int.add(87, int.add(88, int.add(89, int.add(90, int.add(91, int.add(92, int.add(93, int.add(94,
    int.add(95, int.add(96, int.add(97, int.add(98, int.add(99,
    100)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
    )))))))))))))))))))))));
  assert [deepLit]: r == 10101;
};
procedure DeepLit1000(out r : int)
{
  r := int.add(1, int.add(2, int.add(3, int.add(4, int.add(5, int.add(6, int.add(7, int.add(8,
    int.add(9, int.add(10, int.add(11, int.add(12, int.add(13, int.add(14, int.add(15, int.add(16,
    int.add(17, int.add(18, int.add(19, int.add(20, int.add(21, int.add(22, int.add(23, int.add(24,
    int.add(25, int.add(26, int.add(27, int.add(28, int.add(29, int.add(30, int.add(31, int.add(32,
    int.add(33, int.add(34, int.add(35, int.add(36, int.add(37, int.add(38, int.add(39, int.add(40,
    int.add(41, int.add(42, int.add(43, int.add(44, int.add(45, int.add(46, int.add(47, int.add(48,
    int.add(49, int.add(50, int.add(51, int.add(52, int.add(53, int.add(54, int.add(55, int.add(56,
    int.add(57, int.add(58, int.add(59, int.add(60, int.add(61, int.add(62, int.add(63, int.add(64,
    int.add(65, int.add(66, int.add(67, int.add(68, int.add(69, int.add(70, int.add(71, int.add(72,
    int.add(73, int.add(74, int.add(75, int.add(76, int.add(77, int.add(78, int.add(79, int.add(80,
    int.add(81, int.add(82, int.add(83, int.add(84, int.add(85, int.add(86, int.add(87, int.add(88,
    int.add(89, int.add(90, int.add(91, int.add(92, int.add(93, int.add(94, int.add(95, int.add(96,
    int.add(97, int.add(98, int.add(99, int.add(100, int.add(101, int.add(102, int.add(103,
    int.add(104, int.add(105, int.add(106, int.add(107, int.add(108, int.add(109, int.add(110,
    int.add(111, int.add(112, int.add(113, int.add(114, int.add(115, int.add(116, int.add(117,
    int.add(118, int.add(119, int.add(120, int.add(121, int.add(122, int.add(123, int.add(124,
    int.add(125, int.add(126, int.add(127, int.add(128, int.add(129, int.add(130, int.add(131,
    int.add(132, int.add(133, int.add(134, int.add(135, int.add(136, int.add(137, int.add(138,
    int.add(139, int.add(140, int.add(141, int.add(142, int.add(143, int.add(144, int.add(145,
    int.add(146, int.add(147, int.add(148, int.add(149, int.add(150, int.add(151, int.add(152,
    int.add(153, int.add(154, int.add(155, int.add(156, int.add(157, int.add(158, int.add(159,
    int.add(160, int.add(161, int.add(162, int.add(163, int.add(164, int.add(165, int.add(166,
    int.add(167, int.add(168, int.add(169, int.add(170, int.add(171, int.add(172, int.add(173,
    int.add(174, int.add(175, int.add(176, int.add(177, int.add(178, int.add(179, int.add(180,
    int.add(181, int.add(182, int.add(183, int.add(184, int.add(185, int.add(186, int.add(187,
    int.add(188, int.add(189, int.add(190, int.add(191, int.add(192, int.add(193, int.add(194,
    int.add(195, int.add(196, int.add(197, int.add(198, int.add(199, int.add(200, int.add(201,
    int.add(202, int.add(203, int.add(204, int.add(205, int.add(206, int.add(207, int.add(208,
    int.add(209, int.add(210, int.add(211, int.add(212, int.add(213, int.add(214, int.add(215,
    int.add(216, int.add(217, int.add(218, int.add(219, int.add(220, int.add(221, int.add(222,
    int.add(223, int.add(224, int.add(225, int.add(226, int.add(227, int.add(228, int.add(229,
    int.add(230, int.add(231, int.add(232, int.add(233, int.add(234, int.add(235, int.add(236,
    int.add(237, int.add(238, int.add(239, int.add(240, int.add(241, int.add(242, int.add(243,
    int.add(244, int.add(245, int.add(246, int.add(247, int.add(248, int.add(249, int.add(250,
    int.add(251, int.add(252, int.add(253, int.add(254, int.add(255, int.add(256, int.add(257,
    int.add(258, int.add(259, int.add(260, int.add(261, int.add(262, int.add(263, int.add(264,
    int.add(265, int.add(266, int.add(267, int.add(268, int.add(269, int.add(270, int.add(271,
    int.add(272, int.add(273, int.add(274, int.add(275, int.add(276, int.add(277, int.add(278,
    int.add(279, int.add(280, int.add(281, int.add(282, int.add(283, int.add(284, int.add(285,
    int.add(286, int.add(287, int.add(288, int.add(289, int.add(290, int.add(291, int.add(292,
    int.add(293, int.add(294, int.add(295, int.add(296, int.add(297, int.add(298, int.add(299,
    int.add(300, int.add(301, int.add(302, int.add(303, int.add(304, int.add(305, int.add(306,
    int.add(307, int.add(308, int.add(309, int.add(310, int.add(311, int.add(312, int.add(313,
    int.add(314, int.add(315, int.add(316, int.add(317, int.add(318, int.add(319, int.add(320,
    int.add(321, int.add(322, int.add(323, int.add(324, int.add(325, int.add(326, int.add(327,
    int.add(328, int.add(329, int.add(330, int.add(331, int.add(332, int.add(333, int.add(334,
    int.add(335, int.add(336, int.add(337, int.add(338, int.add(339, int.add(340, int.add(341,
    int.add(342, int.add(343, int.add(344, int.add(345, int.add(346, int.add(347, int.add(348,
    int.add(349, int.add(350, int.add(351, int.add(352, int.add(353, int.add(354, int.add(355,
    int.add(356, int.add(357, int.add(358, int.add(359, int.add(360, int.add(361, int.add(362,
    int.add(363, int.add(364, int.add(365, int.add(366, int.add(367, int.add(368, int.add(369,
    int.add(370, int.add(371, int.add(372, int.add(373, int.add(374, int.add(375, int.add(376,
    int.add(377, int.add(378, int.add(379, int.add(380, int.add(381, int.add(382, int.add(383,
    int.add(384, int.add(385, int.add(386, int.add(387, int.add(388, int.add(389, int.add(390,
    int.add(391, int.add(392, int.add(393, int.add(394, int.add(395, int.add(396, int.add(397,
    int.add(398, int.add(399, int.add(400, int.add(401, int.add(402, int.add(403, int.add(404,
    int.add(405, int.add(406, int.add(407, int.add(408, int.add(409, int.add(410, int.add(411,
    int.add(412, int.add(413, int.add(414, int.add(415, int.add(416, int.add(417, int.add(418,
    int.add(419, int.add(420, int.add(421, int.add(422, int.add(423, int.add(424, int.add(425,
    int.add(426, int.add(427, int.add(428, int.add(429, int.add(430, int.add(431, int.add(432,
    int.add(433, int.add(434, int.add(435, int.add(436, int.add(437, int.add(438, int.add(439,
    int.add(440, int.add(441, int.add(442, int.add(443, int.add(444, int.add(445, int.add(446,
    int.add(447, int.add(448, int.add(449, int.add(450, int.add(451, int.add(452, int.add(453,
    int.add(454, int.add(455, int.add(456, int.add(457, int.add(458, int.add(459, int.add(460,
    int.add(461, int.add(462, int.add(463, int.add(464, int.add(465, int.add(466, int.add(467,
    int.add(468, int.add(469, int.add(470, int.add(471, int.add(472, int.add(473, int.add(474,
    int.add(475, int.add(476, int.add(477, int.add(478, int.add(479, int.add(480, int.add(481,
    int.add(482, int.add(483, int.add(484, int.add(485, int.add(486, int.add(487, int.add(488,
    int.add(489, int.add(490, int.add(491, int.add(492, int.add(493, int.add(494, int.add(495,
    int.add(496, int.add(497, int.add(498, int.add(499, int.add(500, int.add(501, int.add(502,
    int.add(503, int.add(504, int.add(505, int.add(506, int.add(507, int.add(508, int.add(509,
    int.add(510, int.add(511, int.add(512, int.add(513, int.add(514, int.add(515, int.add(516,
    int.add(517, int.add(518, int.add(519, int.add(520, int.add(521, int.add(522, int.add(523,
    int.add(524, int.add(525, int.add(526, int.add(527, int.add(528, int.add(529, int.add(530,
    int.add(531, int.add(532, int.add(533, int.add(534, int.add(535, int.add(536, int.add(537,
    int.add(538, int.add(539, int.add(540, int.add(541, int.add(542, int.add(543, int.add(544,
    int.add(545, int.add(546, int.add(547, int.add(548, int.add(549, int.add(550, int.add(551,
    int.add(552, int.add(553, int.add(554, int.add(555, int.add(556, int.add(557, int.add(558,
    int.add(559, int.add(560, int.add(561, int.add(562, int.add(563, int.add(564, int.add(565,
    int.add(566, int.add(567, int.add(568, int.add(569, int.add(570, int.add(571, int.add(572,
    int.add(573, int.add(574, int.add(575, int.add(576, int.add(577, int.add(578, int.add(579,
    int.add(580, int.add(581, int.add(582, int.add(583, int.add(584, int.add(585, int.add(586,
    int.add(587, int.add(588, int.add(589, int.add(590, int.add(591, int.add(592, int.add(593,
    int.add(594, int.add(595, int.add(596, int.add(597, int.add(598, int.add(599, int.add(600,
    int.add(601, int.add(602, int.add(603, int.add(604, int.add(605, int.add(606, int.add(607,
    int.add(608, int.add(609, int.add(610, int.add(611, int.add(612, int.add(613, int.add(614,
    int.add(615, int.add(616, int.add(617, int.add(618, int.add(619, int.add(620, int.add(621,
    int.add(622, int.add(623, int.add(624, int.add(625, int.add(626, int.add(627, int.add(628,
    int.add(629, int.add(630, int.add(631, int.add(632, int.add(633, int.add(634, int.add(635,
    int.add(636, int.add(637, int.add(638, int.add(639, int.add(640, int.add(641, int.add(642,
    int.add(643, int.add(644, int.add(645, int.add(646, int.add(647, int.add(648, int.add(649,
    int.add(650, int.add(651, int.add(652, int.add(653, int.add(654, int.add(655, int.add(656,
    int.add(657, int.add(658, int.add(659, int.add(660, int.add(661, int.add(662, int.add(663,
    int.add(664, int.add(665, int.add(666, int.add(667, int.add(668, int.add(669, int.add(670,
    int.add(671, int.add(672, int.add(673, int.add(674, int.add(675, int.add(676, int.add(677,
    int.add(678, int.add(679, int.add(680, int.add(681, int.add(682, int.add(683, int.add(684,
    int.add(685, int.add(686, int.add(687, int.add(688, int.add(689, int.add(690, int.add(691,
    int.add(692, int.add(693, int.add(694, int.add(695, int.add(696, int.add(697, int.add(698,
    int.add(699, int.add(700, int.add(701, int.add(702, int.add(703, int.add(704, int.add(705,
    int.add(706, int.add(707, int.add(708, int.add(709, int.add(710, int.add(711, int.add(712,
    int.add(713, int.add(714, int.add(715, int.add(716, int.add(717, int.add(718, int.add(719,
    int.add(720, int.add(721, int.add(722, int.add(723, int.add(724, int.add(725, int.add(726,
    int.add(727, int.add(728, int.add(729, int.add(730, int.add(731, int.add(732, int.add(733,
    int.add(734, int.add(735, int.add(736, int.add(737, int.add(738, int.add(739, int.add(740,
    int.add(741, int.add(742, int.add(743, int.add(744, int.add(745, int.add(746, int.add(747,
    int.add(748, int.add(749, int.add(750, int.add(751, int.add(752, int.add(753, int.add(754,
    int.add(755, int.add(756, int.add(757, int.add(758, int.add(759, int.add(760, int.add(761,
    int.add(762, int.add(763, int.add(764, int.add(765, int.add(766, int.add(767, int.add(768,
    int.add(769, int.add(770, int.add(771, int.add(772, int.add(773, int.add(774, int.add(775,
    int.add(776, int.add(777, int.add(778, int.add(779, int.add(780, int.add(781, int.add(782,
    int.add(783, int.add(784, int.add(785, int.add(786, int.add(787, int.add(788, int.add(789,
    int.add(790, int.add(791, int.add(792, int.add(793, int.add(794, int.add(795, int.add(796,
    int.add(797, int.add(798, int.add(799, int.add(800, int.add(801, int.add(802, int.add(803,
    int.add(804, int.add(805, int.add(806, int.add(807, int.add(808, int.add(809, int.add(810,
    int.add(811, int.add(812, int.add(813, int.add(814, int.add(815, int.add(816, int.add(817,
    int.add(818, int.add(819, int.add(820, int.add(821, int.add(822, int.add(823, int.add(824,
    int.add(825, int.add(826, int.add(827, int.add(828, int.add(829, int.add(830, int.add(831,
    int.add(832, int.add(833, int.add(834, int.add(835, int.add(836, int.add(837, int.add(838,
    int.add(839, int.add(840, int.add(841, int.add(842, int.add(843, int.add(844, int.add(845,
    int.add(846, int.add(847, int.add(848, int.add(849, int.add(850, int.add(851, int.add(852,
    int.add(853, int.add(854, int.add(855, int.add(856, int.add(857, int.add(858, int.add(859,
    int.add(860, int.add(861, int.add(862, int.add(863, int.add(864, int.add(865, int.add(866,
    int.add(867, int.add(868, int.add(869, int.add(870, int.add(871, int.add(872, int.add(873,
    int.add(874, int.add(875, int.add(876, int.add(877, int.add(878, int.add(879, int.add(880,
    int.add(881, int.add(882, int.add(883, int.add(884, int.add(885, int.add(886, int.add(887,
    int.add(888, int.add(889, int.add(890, int.add(891, int.add(892, int.add(893, int.add(894,
    int.add(895, int.add(896, int.add(897, int.add(898, int.add(899, int.add(900, int.add(901,
    int.add(902, int.add(903, int.add(904, int.add(905, int.add(906, int.add(907, int.add(908,
    int.add(909, int.add(910, int.add(911, int.add(912, int.add(913, int.add(914, int.add(915,
    int.add(916, int.add(917, int.add(918, int.add(919, int.add(920, int.add(921, int.add(922,
    int.add(923, int.add(924, int.add(925, int.add(926, int.add(927, int.add(928, int.add(929,
    int.add(930, int.add(931, int.add(932, int.add(933, int.add(934, int.add(935, int.add(936,
    int.add(937, int.add(938, int.add(939, int.add(940, int.add(941, int.add(942, int.add(943,
    int.add(944, int.add(945, int.add(946, int.add(947, int.add(948, int.add(949, int.add(950,
    int.add(951, int.add(952, int.add(953, int.add(954, int.add(955, int.add(956, int.add(957,
    int.add(958, int.add(959, int.add(960, int.add(961, int.add(962, int.add(963, int.add(964,
    int.add(965, int.add(966, int.add(967, int.add(968, int.add(969, int.add(970, int.add(971,
    int.add(972, int.add(973, int.add(974, int.add(975, int.add(976, int.add(977, int.add(978,
    int.add(979, int.add(980, int.add(981, int.add(982, int.add(983, int.add(984, int.add(985,
    int.add(986, int.add(987, int.add(988, int.add(989, int.add(990, int.add(991, int.add(992,
    int.add(993, int.add(994, int.add(995, int.add(996, int.add(997, int.add(998, int.add(999,
    1000))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
    ))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
    ))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
    ))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
    ))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
    ))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
    ))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
    ))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
    ))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
    ))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
    ))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
    ))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
    )))))))))))))))))))))))))))))))))))))))))));
  assert [deepLit1000]: r == 500500;
};
procedure SumLong(out r : int)
{
  r := sumFrom(
    Cons(1, Cons(1, Cons(1, Cons(1, Cons(1, Cons(1, Cons(1, Cons(1, Cons(1, Cons(1,
    Cons(1, Cons(1, Cons(1, Cons(1, Cons(1, Cons(1, Cons(1, Cons(1, Cons(1, Cons(1,
    Cons(1, Cons(1, Cons(1, Cons(1, Cons(1, Cons(1, Cons(1, Cons(1, Cons(1, Cons(1,
    Cons(1, Cons(1, Cons(1, Cons(1, Cons(1, Cons(1, Cons(1, Cons(1, Cons(1, Cons(1,
    Cons(1, Cons(1, Cons(1, Cons(1, Cons(1, Cons(1, Cons(1, Cons(1, Cons(1, Cons(1,
    Cons(1, Cons(1, Cons(1, Cons(1, Cons(1, Cons(1, Cons(1, Cons(1, Cons(1, Cons(1,
    Nil())))))))))))))))))))))))))))))))))))))))))))))))))))))))))))), 0);
  assert [sumLong]: r == 60;
};
procedure Str20(out r : int)
{
  r := 0;
  r := int.add(r, 1);
  r := int.add(r, 1);
  r := int.add(r, 1);
  r := int.add(r, 1);
  r := int.add(r, 1);
  r := int.add(r, 1);
  r := int.add(r, 1);
  r := int.add(r, 1);
  r := int.add(r, 1);
  r := int.add(r, 1);
  r := int.add(r, 1);
  r := int.add(r, 1);
  r := int.add(r, 1);
  r := int.add(r, 1);
  r := int.add(r, 1);
  r := int.add(r, 1);
  r := int.add(r, 1);
  r := int.add(r, 1);
  r := int.add(r, 1);
  r := int.add(r, 1);
  assert [st20]: r == 0;
};
procedure Str40(out r : int)
{
  r := 0;
  r := int.add(r, 1);
  r := int.add(r, 1);
  r := int.add(r, 1);
  r := int.add(r, 1);
  r := int.add(r, 1);
  r := int.add(r, 1);
  r := int.add(r, 1);
  r := int.add(r, 1);
  r := int.add(r, 1);
  r := int.add(r, 1);
  r := int.add(r, 1);
  r := int.add(r, 1);
  r := int.add(r, 1);
  r := int.add(r, 1);
  r := int.add(r, 1);
  r := int.add(r, 1);
  r := int.add(r, 1);
  r := int.add(r, 1);
  r := int.add(r, 1);
  r := int.add(r, 1);
  r := int.add(r, 1);
  r := int.add(r, 1);
  r := int.add(r, 1);
  r := int.add(r, 1);
  r := int.add(r, 1);
  r := int.add(r, 1);
  r := int.add(r, 1);
  r := int.add(r, 1);
  r := int.add(r, 1);
  r := int.add(r, 1);
  r := int.add(r, 1);
  r := int.add(r, 1);
  r := int.add(r, 1);
  r := int.add(r, 1);
  r := int.add(r, 1);
  r := int.add(r, 1);
  r := int.add(r, 1);
  r := int.add(r, 1);
  r := int.add(r, 1);
  r := int.add(r, 1);
  assert [st40]: r == 0;
};
procedure LoopC10(out r : int)
{
  var i : int := 0;
  r := 0;
  while (int.lt(i, 10)) { call Inc(r, out r); i := int.add(i, 1); }
  assert [lc10]: r == 0;
};
procedure LoopE(out r : int)
{
  var i : int := 0;
  r := 0;
  while (int.lt(i, 20)) { i := int.add(i, 1); }
  assert [le]: r == 1;
};
procedure SDivIndep(out r : int)
{
  var y : int := 0;
  var z : int := int.div(10, y);
  assert [indep]: 1 == 2;
  r := 0;
};
procedure Loop1300(out r : int)
{
  var i : int := 0;
  r := 0;
  while (int.lt(i, 1300)) { r := int.add(r, 1); i := int.add(i, 1); }
};
procedure UnreadNonval(out r : int)
{
  r := ngb(false, uu(1) == uu(2));
  assert [unreadNonval]: r == 1;
};
procedure ReadNonval(out r : int)
{
  r := ngb(true, uu(1) == uu(2));
  assert [readNonval]: r == 1;
};
procedure ReadDivZero(out r : int)
{
  var y : int := 0;
  r := ngb(true, int.div(5, y) == 1);
  assert [readDivZero]: r == 1;
};
procedure UnreadDivZero(out r : int)
{
  var y : int := 0;
  r := ngb(false, int.div(5, y) == 1);
  assert [unreadDivZero]: r == 0;
};
procedure ScEq(out r : int)
{
  r := 0;
  assert [scEq]: (ub(1) && ub(2)) == (ub(1) && ub(2));
};
procedure QOld(inout c : int)
spec { ensures [qOld]: old c == 0; }
{ };
procedure QOldSame(inout c : int)
spec { ensures [qOldSame]: c == old c; }
{ c := 0; };
procedure QOldBody(inout c : int)
{
  var y : int := old c;
  c := 0;
  assert [qOldBody]: y == 0;
};
procedure OldBodyPicked(out r : int)
{
  var d : int;
  r := 0;
  call QOldBody(inout d);
};
procedure OldPicked(out r : int)
{
  var d : int;
  r := 0;
  call QOld(inout d);
};
procedure OldDivZero(out r : int)
{
  var z : int := 0;
  var d : int := int.div(5, z);
  r := 0;
  call QOld(inout d);
};
procedure OldSamePicked(out r : int)
{
  var d : int;
  r := 0;
  call QOldSame(inout d);
};
procedure OldHolds(out r : int)
{
  var d : int := 0;
  r := 0;
  call QOld(inout d);
};
procedure OldFails(out r : int)
{
  var d : int := 5;
  r := 0;
  call QOld(inout d);
};
#end

/-- A program with an axiom that fixes integer division by zero at another value than Lean's. -/
private def axProgram :=
#strata
program Core;
axiom [d1]: forall x : int :: int.div(x, 0) == 1;
procedure AxDiv(out r : int)
{
  r := int.div(10, 0);
  assert [a1]: r == 1;
};
#end

/-- `program`, translated and type checked, with its function calls inlined
    (`Program.inlineBodiedFunctions`) and the bodies of `Inc` and `Gen` marked opaque. -/
private def prog : Core.Program :=
  let (cst, _) := TransM.run Inhabited.default (translateProgram program)
  match Core.typeCheck { VerifyOptions.default with verbose := .quiet } cst with
  | .ok p =>
    let p := Program.inlineBodiedFunctions p
    { p with decls := p.decls.map fun
      | .proc q md =>
        if ["Inc", "Gen"].contains q.header.name.name then
          .proc { q with body := match q.body with
            | .structured ss _ => .structured ss true
            | b => b } md
        else .proc q md
      | d => d }
  | .error _ => { decls := [] }

/-- `axProgram`, translated and type checked. -/
private def axProg : Core.Program :=
  let (cst, _) := TransM.run Inhabited.default (translateProgram axProgram)
  match Core.typeCheck { VerifyOptions.default with verbose := .quiet } cst with
  | .ok p => p
  | .error _ => { decls := [] }

/-- The procedure table of `prog`. -/
private def π : String → Option Procedure := fun n => Program.Procedure.find? prog ⟨n, ()⟩

/-- The factory of `prog`: Core's built-in functions and those of its datatypes and functions. -/
private def factory : Lambda.Factory CoreLParams :=
  match prog.run with
  | .ok E => E.exprEnv.config.factory
  | .error _ => Core.Factory

/-- The output `r`. -/
private def r : CoreIdent := ⟨"r", ()⟩

/-- The value of `r` after `EvalM` runs the body of the procedure `n` from the store `r ↦ init`
    in call mode `mode`, or the halt it stopped with; with `maps`, at the factory whose `select`
    the legacy interpreter's setup interprets (`Program.interpretMapsInFactory`); with `sets`, at
    the factory with the constructor of set values (`withSetLit`). -/
private def run (n : String) (init : Expression.Expr := .intConst default 0)
    (mode : CallMode := .contract) (maps : Bool := false) (sets : Bool := false) : String :=
  match (π n).map Procedure.body with
  | some (.structured ss _) =>
    let env : IEnv Expression :=
      { store := .ofStore (fun x => if x == r then some init else none),
        factory := let F := if maps then Program.interpretMapsInFactory factory else factory
          if sets then withSetLit F else F }
    match runCoreEvalWith π { EvalOpts.legacy 100 with callMode := mode } 100 (.stmts ss env) with
    | (.ok c, _) => toString ((c.getEnv.store.get r).map (Std.format ·))
    | (.error h, _) => h.describe
  | _ => "no structured body"

/-- info: "(some 5)" -/
#guard_msgs in #eval run "MapDtKey"

/-- info: "(some 5)" -/
#guard_msgs in #eval run "MapDtKey" (maps := true)

/-- info: "(some 0)" -/
#guard_msgs in #eval run "MapDtSel"

-- The destructor of the other constructor is unspecified on the default `BI(0)`: its default.
/-- info: "(some false)" -/
#guard_msgs in #eval run "MapDtSelOther" (init := .boolConst default true)

/-- info: "(some 0)" -/
#guard_msgs in #eval run "DivZero" (init := .intConst default 7)

/-- info: "(some 10)" -/
#guard_msgs in #eval run "ModZero" (init := .intConst default 7)

/-- info: "(some 7)" -/
#guard_msgs in #eval run "Heap"

/-- info: "(some 7)" -/
#guard_msgs in #eval run "Heap" (maps := true)

/-- info: "(some 0)" -/
#guard_msgs in #eval run "Opaque"

/-- info: "(some 2)" -/
#guard_msgs in #eval run "Opaque" (mode := .execute)

-- The generic opaque callee `Gen` runs at the call's type argument `int`: its `var z : U` draws
-- the default of `int`.
/-- info: "(some 5)" -/
#guard_msgs in #eval run "OpaqueGen" (mode := .execute)

/-- The assertions that fail when `Program.interpretEntriesEval` runs the procedure `n` of `p`
    (by default `prog`), which first asserts the preconditions of the calls
    (`Program.withPrecondChecks`) unless `p` holds them, or the halt it stopped with. -/
private def checked (n : String) (p : Program := prog) (fuel : Nat := 100) : String :=
  match Program.Procedure.find? p ⟨n, ()⟩ with
  | some q => match Program.interpretEntriesEval .execute .ignore p [q] fuel with
    | .ok o => s!"{o.unmapped.map (·.2)} {o.diagnostics.size} {o.errors.map (·.2.describe)}"
    | .error _ => "no run"
  | none => "no run"

-- A division by zero, a destructor of another constructor: each fails its precondition; past it
-- the run stops when it evaluates the application, though no verdict reads it.
/-- info: "#[] 1 #[nondeterministic choice unsupported in faithful-legacy evaluation]" -/
#guard_msgs in #eval checked "DivZero"

/-- info: "#[] 1 #[nondeterministic choice unsupported in faithful-legacy evaluation]" -/
#guard_msgs in #eval checked "ModZero"

/-- info: "#[] 1 #[nondeterministic choice unsupported in faithful-legacy evaluation]" -/
#guard_msgs in #eval checked "MapDtSelOther"

/-- info: "#[] 0 #[]" -/
#guard_msgs in #eval checked "MapDtSel"

-- A division by zero in the condition of an `assume`: its precondition is asserted, though the
-- policy `.ignore` skips the `assume`.
/-- info: "#[] 1 #[]" -/
#guard_msgs in #eval checked "AssumeDiv"

-- A division by zero in a function body (`fdiv`) or a contract clause (`Q`'s `ensures`): its
-- precondition is a well-formedness lemma, not a check of the run, so the run reaches the division
-- and stops there (a direct run, which picks defaults, takes the default).
/-- info: "#[] 0 #[nondeterministic choice unsupported in faithful-legacy evaluation]" -/
#guard_msgs in #eval checked "FDiv"

/-- info: "(some 0)" -/
#guard_msgs in #eval run "FDiv"

-- A bitvector division by zero takes SMT-LIB's value, which every Core model gives it.
/-- info: "(some bv{8}(255))" -/
#guard_msgs in #eval run "BvDiv" (init := .bitvecConst default 8 0)

-- An axiom of the program reads `int.div`, so the run gives integer division by zero no value
-- and stops, where Lean's value would break the axiom.
/-- info: "#[] 0 #[an expression did not evaluate]" -/
#guard_msgs in #eval checked "AxDiv" axProg

-- `Q` has no body, and the run does not evaluate `assume`s: the call checks `Q`'s preconditions
-- and leaves `r` as it is, without evaluating the division of its `ensures`.
/-- info: "#[] 0 #[]" -/
#guard_msgs in #eval checked "EnsDiv"

-- The `Set` operations compute on set values when the factory has their constructor; without it,
-- a set has no value.
/-- info: "(some 11111)" -/
#guard_msgs in #eval run "SetOps" (sets := true)

/-- info: "an expression did not evaluate" -/
#guard_msgs in #eval run "SetOps"

-- A constant map whose default is a constructor of a polymorphic datatype (`E int`): selects,
-- an update with another constructor, and its field compute.
/-- info: "(some true)" -/
#guard_msgs in #eval run "PolyAbsent" (init := .boolConst default false)

/-- info: "(some 7)" -/
#guard_msgs in #eval run "PolyUpd"

-- The destructor `pv` on the default `Ab()` is unspecified: its default `BI(0)`, given as the
-- constructor application, on which the destructor `iv` computes.
/-- info: "(some 0)" -/
#guard_msgs in #eval run "PolyOther" (init := .intConst default 7)

-- A set declared without a value takes the default, the empty set.
/-- info: "(some true)" -/
#guard_msgs in #eval run "SetHavoc" (init := .boolConst default false) (sets := true)

/-- info: "#[] 0 #[]" -/
#guard_msgs in #eval checked "SetOps"

-- A recursive function called outside its precondition: the check fails, and the run stops at
-- the function that stands for it outside the precondition.
/-- info: "#[] 1 #[nondeterministic choice unsupported in faithful-legacy evaluation]" -/
#guard_msgs in #eval checked "RecBad"

-- The same call in a program that already holds the checks: `sumFrom$unguarded` is recognised
-- the same way (`Program.guardFallbacks`).
/-- info: "#[] 1 #[nondeterministic choice unsupported in faithful-legacy evaluation]" -/
#guard_msgs in #eval checked "RecBad" ((Program.withPrecondChecks prog).toOption.getD prog)

-- The same for a recursive function whose output is a set.
/-- info: "#[] 1 #[nondeterministic choice unsupported in faithful-legacy evaluation]" -/
#guard_msgs in #eval checked "RecSet"

-- Nested sets in the output of a recursive function called outside its precondition: the
-- function the checks add gets a closed default body (the constant map of the empty set, the
-- constructor applied to the empty set), which a run that picks defaults takes; under
-- `ChoicePolicy.halt` the run stops at the application.
/-- info: "#[] 1 #[nondeterministic choice unsupported in faithful-legacy evaluation]" -/
#guard_msgs in #eval checked "RecMapSet"

/-- info: "#[] 1 #[nondeterministic choice unsupported in faithful-legacy evaluation]" -/
#guard_msgs in #eval checked "RecDtSet"

-- A `havoc`, an `init` without a value and the output of a call to a procedure without a body
-- stop the run: no verdict depends on a value the run would pick.
/-- info: "#[] 0 #[nondeterministic choice unsupported in faithful-legacy evaluation]" -/
#guard_msgs in #eval checked "HavocInt"

/-- info: "#[] 0 #[nondeterministic choice unsupported in faithful-legacy evaluation]" -/
#guard_msgs in #eval checked "InitOnly"

/-- info: "#[] 0 #[nondeterministic choice unsupported in faithful-legacy evaluation]" -/
#guard_msgs in #eval checked "UseSeven"

-- A choice whose value no assertion reads does not stop the run: the `init` and the `havoc` of `x`
-- and the call to `Hole`, whose output `x` is overwritten, in `DeadChoices` and inside the loop
-- of `DeadInLoop`; the call to `HoleP` still checks its precondition. An assertion that reads a
-- picked value stops the run, after the failures before it.
/-- info: "#[] 0 #[]" -/
#guard_msgs in #eval checked "DeadChoices"

/-- info: "#[] 1 #[]" -/
#guard_msgs in #eval checked "DeadHolePre"

/-- info: "#[] 0 #[nondeterministic choice unsupported in faithful-legacy evaluation]" -/
#guard_msgs in #eval checked "LiveHole"

/-- info: "#[] 1 #[nondeterministic choice unsupported in faithful-legacy evaluation]" -/
#guard_msgs in #eval checked "ReadAfterFail"

/-- info: "#[] 0 #[]" -/
#guard_msgs in #eval checked "DeadInLoop"

-- An application whose value Core leaves unspecified: under `ChoicePolicy.halt` the run stops
-- when it evaluates it, whether a verdict reads it (`DivRead`) or not (`DivDead`).
/-- info: "#[] 1 #[nondeterministic choice unsupported in faithful-legacy evaluation]" -/
#guard_msgs in #eval checked "DivRead"

/-- info: "#[] 1 #[nondeterministic choice unsupported in faithful-legacy evaluation]" -/
#guard_msgs in #eval checked "DivDead"

-- The same at a destructor of a polymorphic datatype.
/-- info: "#[] 0 #[]" -/
#guard_msgs in #eval checked "PolyDes"

/-- info: "#[] 1 #[nondeterministic choice unsupported in faithful-legacy evaluation]" -/
#guard_msgs in #eval checked "PolyDesOther"

-- A destructor in the branch of a conditional that the run does not take reads no picked value.
/-- info: "#[] 0 #[]" -/
#guard_msgs in #eval checked "GuardDes"

-- Each kind of dependency tracking of `Program.resolveChoices`, which the stop mode needs: a
-- picked value returned through the copy of a callee with a body stops the assertion on the
-- call's output (`CallCopy`); a map is tracked key by key, so an assertion on a key written with a
-- known value gives a verdict (`MapKeyKnown`, which fails) and one on a key written with a picked
-- value stops (`MapKeyPicked`); an equality of two copies of the same picked value gives a verdict
-- (`CopySame`, `sameOf`), and a copy whose source is overwritten still holds the picked value
-- (`CopyOver`).
/-- info: "#[] 0 #[nondeterministic choice unsupported in faithful-legacy evaluation]" -/
#guard_msgs in #eval checked "CallCopy"

/-- info: "#[] 1 #[]" -/
#guard_msgs in #eval checked "MapKeyKnown"

/-- info: "#[] 0 #[nondeterministic choice unsupported in faithful-legacy evaluation]" -/
#guard_msgs in #eval checked "MapKeyPicked"

-- An update of a map at a key from its value at a known key marks that key, in the body
-- (`MapSelfUpd`) and in a callee that takes the map inout (`MapSelfInout`): both fail; from a
-- picked value, it does not, and the run stops (`MapSelfPicked`).
/-- info: "#[] 1 #[]" -/
#guard_msgs in #eval checked "MapSelfUpd"

/-- info: "#[] 1 #[]" -/
#guard_msgs in #eval checked "MapSelfInout"

/-- info: "#[] 0 #[nondeterministic choice unsupported in faithful-legacy evaluation]" -/
#guard_msgs in #eval checked "MapSelfPicked"

-- The ghosts of an assignment each take the value computed from those before it: the self-update
-- of one map of a datatype value (`MapRecSelf`) and an update at a key read from the same map
-- (`MapSelfIdx`) fail; a swap of two maps (`MapRecSwap`) carries their known keys, so the run
-- fails `mr2` and stops before `mr3`, which reads a picked value; so does an update at a picked key
-- (`MapSelfIdxPicked`).
/-- info: "#[] 1 #[]" -/
#guard_msgs in #eval checked "MapRecSelf"

/-- info: "#[] 1 #[nondeterministic choice unsupported in faithful-legacy evaluation]" -/
#guard_msgs in #eval checked "MapRecSwap"

/-- info: "#[] 1 #[]" -/
#guard_msgs in #eval checked "MapSelfIdx"

/-- info: "#[] 0 #[nondeterministic choice unsupported in faithful-legacy evaluation]" -/
#guard_msgs in #eval checked "MapSelfIdxPicked"

/-- info: "#[] 0 #[]" -/
#guard_msgs in #eval checked "CopySame"

/-- info: "#[] 0 #[nondeterministic choice unsupported in faithful-legacy evaluation]" -/
#guard_msgs in #eval checked "CopyOver"

-- A division by zero inside a recursive function, which is not inlined: the run stops when it
-- evaluates `int.div(10, 0)`.
/-- info: "#[] 0 #[nondeterministic choice unsupported in faithful-legacy evaluation]" -/
#guard_msgs in #eval checked "RecDivDeep"

-- Recursive functions whose destructors are guarded by a tester, or that divide by a nonzero
-- constant, applied inside their domain: the run computes them, and reports each verdict.
/-- info: "#[] 0 #[]" -/
#guard_msgs in #eval checked "Len"

-- A function whose body guards an argument by a condition (`imp`), applied to an argument
-- outside its operator's domain that the condition rules out: the run evaluates with
-- `Lambda.LExpr.evalLazy`, which gives the call the result of its body whatever the result of
-- an argument the body does not read, so the argument does not stop the run.
/-- info: "#[] 0 #[]" -/
#guard_msgs in #eval checked "ImpGuard"

-- The same guard in a procedure's assertion: the division by zero it rules out does not stop
-- the run there either, and the run finishes with no failure.
/-- info: "#[] 0 #[]" -/
#guard_msgs in #eval checked "ImpAssert"

-- Nested applications that unfolding would copy exponentially (`w5` holds 2^32 copies of
-- `int.add` once unfolded): the run evaluates each argument once, so it finishes at once.
/-- info: "#[] 0 #[]" -/
#guard_msgs in #eval checked "Wide"

/-- `checked` without the precondition checks (`precondChecks := false`). -/
private def unchecked (n : String) (p : Program := prog) (fuel : Nat := 100) : String :=
  match Program.Procedure.find? p ⟨n, ()⟩ with
  | some q => match Program.interpretEntriesEval .execute .ignore p [q] fuel
      (precondChecks := false) with
    | .ok o => s!"{o.unmapped.map (·.2)} {o.diagnostics.size} {o.errors.map (·.2.describe)}"
    | .error _ => "no run"
  | none => "no run"

-- Without the precondition checks, a recursive function is still guarded by its preconditions
-- (`Program.checkedProgram`): a call outside them reaches the fallback `sumFrom$unguarded`, and
-- the run stops there rather than evaluate the body outside its precondition.
/-- info: "#[] 0 #[nondeterministic choice unsupported in faithful-legacy evaluation]" -/
#guard_msgs in #eval unchecked "SumNeg1"

/-- info: "#[] 0 #[nondeterministic choice unsupported in faithful-legacy evaluation]" -/
#guard_msgs in #eval unchecked "SumNeg3"

-- With the checks, each reports its failed precondition, then stops.
/-- info: "#[] 1 #[nondeterministic choice unsupported in faithful-legacy evaluation]" -/
#guard_msgs in #eval checked "SumNeg3"

-- The stop mode stops where it evaluates a division by zero, so an assertion after it is not
-- checked, though it reads no picked value.
/-- info: "#[] 0 #[nondeterministic choice unsupported in faithful-legacy evaluation]" -/
#guard_msgs in #eval checked "DivIndep"

-- A run that stops at a division by zero, where the run that gives it its value stops later, at
-- the bodiless `uu`, with the same reason: the two stops are told apart by the number of
-- commands each run reached (`Program.withStepMarks`), so the run stops for a picked value.
/-- info: "#[] 0 #[nondeterministic choice unsupported in faithful-legacy evaluation]" -/
#guard_msgs in #eval checked "MixStuck"

-- The same in a control-flow graph: its blocks are marked too (`Program.withStepMarks`).
/-- info: "#[] 0 #[nondeterministic choice unsupported in faithful-legacy evaluation]" -/
#guard_msgs in #eval checked "MixCfg"

-- A stop in the transfer of a block with no command: the marks after the last command of each
-- block (`Program.withStepMarks`) tell the stop at the division in `entry` from the later stop
-- at `uu` in `a`, so the run stops for a picked value.
/-- info: "#[] 0 #[nondeterministic choice unsupported in faithful-legacy evaluation]" -/
#guard_msgs in #eval checked "CfgXfer"

-- The same with two conditionals in a structured body.
/-- info: "#[] 0 #[nondeterministic choice unsupported in faithful-legacy evaluation]" -/
#guard_msgs in #eval checked "IteXfer"

-- A guard `imp` at a large argument guards the division, as at a small argument.
/-- info: "#[] 0 #[]" -/
#guard_msgs in #eval checked "BigGuard"

/-- info: "#[] 0 #[]" -/
#guard_msgs in #eval checked "SmallGuard"

-- Forty nested applications of one inline function: each argument is evaluated once, so the
-- work is linear in the nesting.
/-- info: "#[] 0 #[]" -/
#guard_msgs in #eval checked "Nest40"

/-- info: "#[] 0 #[nondeterministic choice unsupported in faithful-legacy evaluation]" -/
#guard_msgs in #eval checked "RdUu"

-- A function the program declares without a body, applied in the `else` branch of another
-- function, is not one that stands for a function outside its preconditions: only a function
-- `PrecondElim` declared, which carries its mark, is.
#guard !(Program.guardFallbacks prog).contains "uu"
#guard (Program.guardFallbacks ((Program.withPrecondChecks prog).toOption.getD prog)).toList.any
  (·.startsWith "sumFrom$unguarded")

/-- The halt of a run of the procedure `n` of `prog` that picks defaults, from the environment
    `Program.interpretEntriesEval` runs from (`Program.evalEntriesEnv`), and the number of
    failures it collected. -/
private def picked (n : String) : String :=
  match Program.Procedure.find? prog ⟨n, ()⟩, Program.evalEntriesEnv prog with
  | some q, .ok (_, _, E) =>
    let opts : EvalOpts := { fuel := 100, assertPolicy := .collect, callMode := .execute }
    let r := Program.runEntryEval opts E q 100
    s!"{r.failures.length} {r.halt.map (·.describe)}"
  | _, _ => "no run"

-- So `uu` gets no default body: a run that picks defaults stops at `uu(0)` and does not report
-- a failure of `r == 7` on a value it gave `uu`.
/-- info: "0 (some (an expression did not evaluate))" -/
#guard_msgs in #eval picked "GgUu"

-- The fallback `sumFrom$unguarded` does get one: past the failed check the run finishes.
/-- info: "1 none" -/
#guard_msgs in #eval picked "RecBad"

-- A run that picks defaults, as the Laurel runs do, reports the assertion after a division by
-- zero (`DivIndep`), which the stop mode does not check.
/-- info: "1 none" -/
#guard_msgs in #eval picked "DivIndep"

/-- info: "#[] 1 #[]" -/
#guard_msgs in #eval checked "LenBad"

/-- info: "#[] 0 #[]" -/
#guard_msgs in #eval checked "RecOk"

/-- info: "#[] 1 #[]" -/
#guard_msgs in #eval checked "RecOkBad"

/-- info: "#[] 1 #[]" -/
#guard_msgs in #eval checked "HvBad"

-- With `assume`s ignored (`checked` runs `.ignore`), the branch into `assume false` is a real
-- run: the choice is not pruned, and the run stops before the assertion that reads `x`.
/-- info: "#[] 0 #[nondeterministic choice unsupported in faithful-legacy evaluation]" -/
#guard_msgs in #eval checked "PruneIgn"

-- The shape of a Laurel loop-invariant check, a branch of `assume`s only: with `assume`s ignored
-- it does nothing whatever the choice, so it is removed and the run goes on.
/-- info: "#[] 0 #[]" -/
#guard_msgs in #eval checked "PruneInert"

-- Sets of datatype values compute.
/-- info: "(some 1111)" -/
#guard_msgs in #eval run "SetDt" (sets := true)

/-- info: "#[] 0 #[]" -/
#guard_msgs in #eval checked "SetDt"

-- Maps of more than `maxLitSize` constants, at integer and at datatype keys.
/-- info: "#[] 1 #[]" -/
#guard_msgs in #eval checked "BigMap" (fuel := 2000)

/-- info: "#[] 0 #[]" -/
#guard_msgs in #eval checked "BigDtMap" (fuel := 2000)

/-- `prog` with its preconditions asserted, but for the procedure `DivZero`, which is as in
    `prog`. -/
private def partlyChecked : Program :=
  let c := (Program.withPrecondChecks prog).toOption.getD prog
  { c with decls := c.decls.map fun d => match d with
    | .proc q _ => if q.header.name.name == "DivZero" then
        (prog.decls.find? (·.name.name == "DivZero")).getD d else d
    | d => d }

-- In a program in which some procedures already hold the checks, the others get theirs, and the
-- checked ones keep theirs, once.
/-- info: "#[] 1 #[nondeterministic choice unsupported in faithful-legacy evaluation]" -/
#guard_msgs in #eval checked "DivZero" partlyChecked

/-- info: "#[] 1 #[nondeterministic choice unsupported in faithful-legacy evaluation]" -/
#guard_msgs in #eval checked "ModZero" partlyChecked

/-- `prog` with its procedure `DivZero` as `Program.withPrecondChecks` gives it, holding its
    precondition check, so that a declaration of the program counts as checked
    (`Program.precondChecked`). -/
private def oneChecked : Program :=
  let c := (Program.withPrecondChecks prog).toOption.getD prog
  { prog with decls := prog.decls.map fun d => match d with
    | .proc q _ => if q.header.name.name == "DivZero" then
        (c.decls.find? (·.name.name == "DivZero")).getD d else d
    | d => d }

#guard Program.hasPrecondChecks oneChecked

-- Without the checks, the recursive functions of such a program are still guarded by their
-- preconditions: the pass runs declaration by declaration (`Program.checkedProgram`).
/-- info: "#[] 0 #[nondeterministic choice unsupported in faithful-legacy evaluation]" -/
#guard_msgs in #eval unchecked "SumNeg1" oneChecked

-- A stop in a loop guard after the last command of the loop body, and in the precondition of a
-- callee after its arguments: the marks at the end of each loop body and the first precondition
-- `true` of each procedure (`Program.withStepMarks`) tell the stop at the division from the later
-- stop at `uu`, so the run stops for a picked value.
/-- info: "#[] 0 #[nondeterministic choice unsupported in faithful-legacy evaluation]" -/
#guard_msgs in #eval checked "LoopBack"

/-- info: "#[] 0 #[nondeterministic choice unsupported in faithful-legacy evaluation]" -/
#guard_msgs in #eval checked "CallArg"

-- A stop in the last command of a body and the later stop in a postcondition, at the same number
-- of marks: a postcondition stops with another kind of halt (`Program.sameHalt`), so the run
-- stops for a picked value.
/-- info: "#[] 0 #[nondeterministic choice unsupported in faithful-legacy evaluation]" -/
#guard_msgs in #eval checked "EndBody"

-- A concrete run does not evaluate loop invariants: `LoopInv` stops at its guard, at the bodiless
-- `uu`, whichever value the division in its invariant would have.
/-- info: "#[] 0 #[an expression did not evaluate]" -/
#guard_msgs in #eval checked "LoopInv"

-- A guard whose body reads a parameter twice, at a large argument: the condition still guards
-- the division, as at a small argument.
/-- info: "#[] 0 #[]" -/
#guard_msgs in #eval checked "NLBig"

/-- info: "#[] 0 #[]" -/
#guard_msgs in #eval checked "NLSmall"

/-- info: "#[] 0 #[]" -/
#guard_msgs in #eval checked "NCBig"

-- Guards below the root of a body, nested, in a branch that reads a parameter twice, in a
-- short-circuit call and in a nested application: each still guards the division at a large
-- argument, as at a small one. `sv` reads `v` in every evaluation.
/-- info: "#[] 0 #[]" -/
#guard_msgs in #eval checked "H3Big"

/-- info: "#[] 0 #[]" -/
#guard_msgs in #eval checked "H3Small"

/-- info: "#[] 0 #[]" -/
#guard_msgs in #eval checked "F2Big"

/-- info: "#[] 0 #[]" -/
#guard_msgs in #eval checked "F2Small"

/-- info: "#[] 0 #[]" -/
#guard_msgs in #eval checked "G4Big"

/-- info: "#[] 0 #[]" -/
#guard_msgs in #eval checked "G4Small"

/-- info: "#[] 0 #[]" -/
#guard_msgs in #eval checked "DImpBig"

/-- info: "#[] 0 #[]" -/
#guard_msgs in #eval checked "DImpSmall"

/-- info: "#[] 0 #[]" -/
#guard_msgs in #eval checked "DDeepBig"

/-- info: "#[] 0 #[]" -/
#guard_msgs in #eval checked "DDeepSmall"

/-- info: "#[] 0 #[]" -/
#guard_msgs in #eval checked "SVBig"

/-- info: "#[] 0 #[]" -/
#guard_msgs in #eval checked "SVSmall"

-- A guard `gbig` called twice in the body of `k2`: the guard of `gbig` still guards the
-- division, at an argument of either size, as in a direct call of `gbig`.
/-- info: "#[] 0 #[]" -/
#guard_msgs in #eval checked "K2Big"

/-- info: "#[] 0 #[]" -/
#guard_msgs in #eval checked "K2Small"

/-- info: "#[] 0 #[]" -/
#guard_msgs in #eval checked "GbDirect"

-- The same guard in `k4`, `k8` and `k16`, which call `k2` 2, 4 and 8 times: the run evaluates
-- with `evalLazy`, which gives an inline call its body's result whatever the arguments the body
-- does not read, so the guard guards the division at every size.
/-- info: "#[] 0 #[]" -/
#guard_msgs in #eval checked "K4Small"

/-- info: "#[] 0 #[]" -/
#guard_msgs in #eval checked "K8Small"

/-- info: "#[] 0 #[]" -/
#guard_msgs in #eval checked "K16Small"

-- A function `pw` that calls `ow` twice, which calls the guard `hw` at an argument of 128
-- additions: the run computes the value.
/-- info: "#[] 0 #[]" -/
#guard_msgs in #eval checked "CapPw"

-- `gs` calls the guard `hs` at an argument of 128 additions and reads its own parameter `x`, an
-- integer like `hs`'s parameter `v`, in `hs`'s argument `w`: the run keeps the two parameters
-- apart, gives `r = 24770`, and the assertion holds.
/-- info: "#[] 0 #[]" -/
#guard_msgs in #eval checked "CapSameType"

-- A function that reads a parameter in two guarded siblings (`nh`), and a chain of two calls of
-- the guard `ng` (`n2`), nested: the run computes the values.
/-- info: "#[] 0 #[]" -/
#guard_msgs in #eval checked "NhNest"

/-- info: "#[] 0 #[]" -/
#guard_msgs in #eval checked "N2Nest"

-- Without precondition checks: an argument `int.div(5, 0)` that a false guard leaves unread
-- does not stop the run, which gives the call its value, `0`; the same argument where the guard
-- reads it stops the run, for a picked value.
/-- info: "#[] 0 #[]" -/
#guard_msgs in #eval unchecked "LazyUnread"

/-- info: "#[] 0 #[nondeterministic choice unsupported in faithful-legacy evaluation]" -/
#guard_msgs in #eval unchecked "LazyRead"

-- A program that already went through the checks keeps its declarations: no second copy of a
-- lemma, such as that of the division in the body of `fdiv`.
#guard let c := (Program.withPrecondChecks prog).toOption.getD prog
  (Program.checkedProgram c Core.Factory true).toOption.map (·.decls.length) == some c.decls.length

/-- Print the comparison of the two interpreters on the procedure `n` of `p` (by default
    `prog`): whether they agree, how they differ, and the failed precondition check both
    reached, then the failures, outputs and stop of each run. -/
private def compared (n : String) (p : Program := prog) (fuel : Nat := 100) : IO Unit := do
  match ← InterpCompare.compareEntries .execute p
      (Program.Procedure.find? p ⟨n, ()⟩).toList fuel with
  | .ok [r] =>
    let picked := if r.pickedOutOfFuel then "outOfFuel" else toString r.pickedDefault
    IO.println s!"agree={r.agree} diff={repr r.diff} cutAt={r.cutAt} picked={picked}"
    for (side, o) in [("legacy", r.legacy), ("evalM", r.evalM)] do
      IO.println s!"{side}: {o.failures} {o.outputs} {o.stop}"
  | _ => IO.println "no comparison"

/--
info: agree=false diff=some (Core.InterpCompare.DiffKind.bothShort) cutAt=(some set_r_calls_Int.SafeDiv_0) picked=true
legacy: [set_r_calls_Int.SafeDiv_0] [int.safeDiv(10, 0)] none
evalM: [set_r_calls_Int.SafeDiv_0] [] (some (nondeterministic choice unsupported in faithful-legacy evaluation))
-/
#guard_msgs in #eval compared "DivZero"

-- A loop of 1300 iterations at run fuel 10000: the statement interpreter takes 8 steps an
-- iteration and runs out of fuel; `EvalM` has `engineStepFactor` times the run fuel and finishes.
-- The runs that replay it to look for picked values replay it once more with more run fuel when
-- they run out of it (`Program.rerunCovering`), and the run does not rest on a picked value.
/--
info: agree=false diff=some (Core.InterpCompare.DiffKind.legacyRefused) cutAt=none picked=false
legacy: [] [] (some [ERROR] failed to terminate)
evalM: [] [1300] none
-/
#guard_msgs in #eval compared "Loop1300" prog 10000

/--
info: agree=false diff=some (Core.InterpCompare.DiffKind.bothShort) cutAt=(some set_r_calls_sumFrom_0) picked=true
legacy: [set_r_calls_sumFrom_0] [sumFrom$unguarded(Nil, int.neg(1))] none
evalM: [set_r_calls_sumFrom_0] [] (some (nondeterministic choice unsupported in faithful-legacy evaluation))
-/
#guard_msgs in #eval compared "RecBad"

/--
info: agree=false diff=some (Core.InterpCompare.DiffKind.bothShort) cutAt=(some set_r_calls_setsOf_0) picked=true
legacy: [set_r_calls_setsOf_0] [Set.contains(setsOf$unguarded(Nil, int.neg(1)), int.neg(1))] none
evalM: [set_r_calls_setsOf_0] [] (some (nondeterministic choice unsupported in faithful-legacy evaluation))
-/
#guard_msgs in #eval compared "RecSet"

-- Past the shared failed check, the statement interpreter stops on an assertion it cannot decide,
-- and `EvalM` stops before it, since the assertion reads the default the division took.
/--
info: agree=false diff=some (Core.InterpCompare.DiffKind.bothShort) cutAt=(some set_r_calls_Int.SafeDiv_0) picked=true
legacy: [set_r_calls_Int.SafeDiv_0] [] (some [ERROR] assert (maskafter) condition did not reduce to bool)
evalM: [set_r_calls_Int.SafeDiv_0] [] (some (nondeterministic choice unsupported in faithful-legacy evaluation))
-/
#guard_msgs in #eval compared "Mask"

-- A division by zero in a function body: no check of the run, so no shared failed check.
/--
info: agree=false diff=some (Core.InterpCompare.DiffKind.bothShort) cutAt=none picked=true
legacy: [] [int.safeDiv(10, 0)] none
evalM: [] [] (some (nondeterministic choice unsupported in faithful-legacy evaluation))
-/
#guard_msgs in #eval compared "FDiv"

-- The statement interpreter refuses the call to `Q`; `EvalM` leaves `r` as it is, fails the
-- check of the division that overwrites it and finishes with the default the division takes.
/--
info: agree=false diff=some (Core.InterpCompare.DiffKind.legacyRefused) cutAt=none picked=true
legacy: [] [] (some [ERROR] cannot concretely execute the call to the abstract procedure 'Q': its postcondition constrains the havocked output 'r')
evalM: [set_r_calls_Int.SafeDiv_0] [] (some (nondeterministic choice unsupported in faithful-legacy evaluation))
-/
#guard_msgs in #eval compared "DiffFirst"

-- The statement interpreter refuses the call to `Seven`, whose postcondition constrains its
-- output, and stops on the assertion that reads the havocked `r`; `EvalM` stops at the choice:
-- both stop, so the runs do not agree (`bothShort`).
/--
info: agree=false diff=some (Core.InterpCompare.DiffKind.bothShort) cutAt=none picked=false
legacy: [] [] (some [ERROR] cannot concretely execute the call to the abstract procedure 'Seven': its postcondition constrains the havocked output 'r')
evalM: [] [] (some (nondeterministic choice unsupported in faithful-legacy evaluation))
-/
#guard_msgs in #eval compared "UseSeven"

/--
info: agree=false diff=some (Core.InterpCompare.DiffKind.bothShort) cutAt=none picked=false
legacy: [] [] (some [ERROR] assert (havoc0) condition did not reduce to bool)
evalM: [] [] (some (nondeterministic choice unsupported in faithful-legacy evaluation))
-/
#guard_msgs in #eval compared "HavocInt"

-- Both stop where the axiom fixes another value than Lean's.
/--
info: agree=false diff=some (Core.InterpCompare.DiffKind.bothShort) cutAt=none picked=false
legacy: [] [] (some [ERROR] assert (a1) condition did not reduce to bool)
evalM: [] [] (some (an expression did not evaluate))
-/
#guard_msgs in #eval compared "AxDiv" axProg

-- A stop of the statement interpreter on a condition or expression it could not reduce is
-- `DiffKind.legacyShort`; another stop, such as a call it cannot concretely execute, is
-- `legacyRefused`.
private def stopped (msg : String) (refused : Bool) : InterpCompare.Obs :=
  { failures := [], precondAt := none, assertHalt := none, stop := some msg, refused,
    outputs := [], outputsAreValues := true }

private def finished : InterpCompare.Obs :=
  { failures := [], precondAt := none, assertHalt := none, stop := none, outputs := ["0"],
    outputsAreValues := true }

#guard (stopped "cannot concretely execute" true).diffKind finished
  == some .legacyRefused
#guard (stopped "condition did not reduce to bool" false).diffKind finished
  == some .legacyShort

-- Two runs cut short after the same failures do not agree, whatever stopped each.
#guard (stopped "cannot concretely execute" true).diffKind
  (stopped "nondeterministic choice unsupported" false) == some .bothShort

-- A stop of `EvalM` at a false assumption is `DiffKind.evalMFalseAssume`, another stop
-- `evalMShort`.
#guard finished.diffKind { stopped "assumption (pre) is false" false with falseAssume := true }
  == some .evalMFalseAssume
#guard finished.diffKind (stopped "nondeterministic choice unsupported" false)
  == some .evalMShort

-- A program that already holds the checks: each check runs once.
/--
info: agree=false diff=some (Core.InterpCompare.DiffKind.bothShort) cutAt=(some set_r_calls_Int.SafeDiv_0) picked=true
legacy: [set_r_calls_Int.SafeDiv_0] [int.safeDiv(10, 0)] none
evalM: [set_r_calls_Int.SafeDiv_0] [] (some (nondeterministic choice unsupported in faithful-legacy evaluation))
-/
#guard_msgs in #eval compared "DivZero" ((Program.withPrecondChecks prog).toOption.getD prog)

/-- The number of failures and of stops when the statement interpreter runs the procedure `n` of
    `prog` (`Program.interpretEntries`) at run fuel `fuel`. -/
private def legacy (n : String) (fuel : Nat := 100) : String :=
  match Program.Procedure.find? prog ⟨n, ()⟩ with
  | some q => match Program.interpretEntries .execute prog [q] fuel with
    | .ok o => s!"{o.diagnostics.size} {o.errors.size}"
    | .error _ => "no run"
  | none => "no run"

/-- `checked` and the halt and number of failures of a run of the procedure `n` that picks
    defaults (`picked`), each with the assume policy `assume` and at run fuel `fuel`. -/
private def modes (n : String) (assume : AssumePolicy := .ignore) (fuel : Nat := 100) : String :=
  match Program.Procedure.find? prog ⟨n, ()⟩, Program.evalEntriesEnv prog with
  | some q, .ok (_, _, E) =>
    let halt : String := match Program.interpretEntriesEval .execute assume prog [q] fuel with
      | .ok o => s!"{o.unmapped.map (·.2)} {o.diagnostics.size} {o.errors.map (·.2.describe)}"
      | .error _ => "no run"
    let opts : EvalOpts := { fuel := E.exprEnv.config.fuel, assertPolicy := .collect,
                             assumePolicy := assume, callMode := .execute }
    let r := Program.runEntryEval opts E q fuel
    s!"{halt} | {r.failures.length} {r.halt.map (·.describe)}"
  | _, _ => "no run"

-- Literal chains 100 deep at run fuel 100: `EvalM` evaluates each expression at the evaluation
-- fuel of the environment when the run fuel is lower, as the statement interpreter does, under
-- each choice and assume policy.
/-- info: ("0 0", "#[] 0 #[] | 0 none", "#[] 0 #[] | 0 none") -/
#guard_msgs in #eval (legacy "DeepLit", modes "DeepLit", modes "DeepLit" .enforce)

-- A chain 1000 deep stops both interpreters at the evaluation fuel of the environment, whatever
-- the run fuel: `EvalM` evaluates at twice that fuel, 400, still less than the chain needs.
/--
info: ("0 1", "#[] 0 #[an expression did not evaluate] | 0 (some (an expression did not evaluate))", "0 1",
  "#[] 0 #[an expression did not evaluate] | 0 (some (an expression did not evaluate))")
-/
#guard_msgs in
#eval (legacy "DeepLit1000", modes "DeepLit1000", legacy "DeepLit1000" 2000,
  modes "DeepLit1000" .ignore 2000)

-- A recursive function with a precondition, 60 calls deep: `EvalM` runs its body guarded by the
-- precondition (`withPrecondChecks`), which takes one more level of evaluation fuel at each call
-- than the unguarded body the statement interpreter runs. At twice the evaluation fuel of the
-- environment `EvalM` evaluates the call at each run fuel, as the statement interpreter does.
/-- info: ("0 0", "#[] 0 #[] | 0 none", "0 0", "#[] 0 #[] | 0 none") -/
#guard_msgs in
#eval (legacy "SumLong", modes "SumLong", legacy "SumLong" 1000, modes "SumLong" .ignore 1000)

-- Straight-line code and loops, at run fuels where the statement interpreter just reaches the
-- failing assertion: each policy of `EvalM` reaches it too. The run with marks and resolved
-- choices of `ChoicePolicy.halt` has more steps to take than the program; when it runs out of run
-- fuel before it passes as many commands as the program does, it runs once more with
-- `Program.rerunFactor` times the run fuel.
/--
info: ("1 0", "#[] 1 #[] | 1 none", "1 0", "#[] 1 #[] | 1 none", "1 0", "#[] 1 #[] | 1 none")
-/
#guard_msgs in
#eval (legacy "Str20", modes "Str20", legacy "Str40" 150, modes "Str40" .ignore 150,
  legacy "Str40" 200, modes "Str40" .ignore 200)

/-- info: ("1 0", "#[] 1 #[] | 1 none", "1 0", "#[] 1 #[] | 1 none") -/
#guard_msgs in
#eval (legacy "LoopC10" 150, modes "LoopC10" .ignore 150, legacy "LoopE" 160,
  modes "LoopE" .ignore 160)

-- No run fuel: both interpreters stop at once. Much run fuel: both report the failure.
/--
info: ("0 1", "#[] 0 #[replay fuel was exhausted] | 0 (some (replay fuel was exhausted))", "1 0", "#[] 1 #[] | 1 none")
-/
#guard_msgs in
#eval (legacy "Str20" 0, modes "Str20" .ignore 0, legacy "Str20" 100000,
  modes "Str20" .ignore 100000)

-- An integer division by zero whose value the program never reads: the statement interpreter
-- evaluates the declaration and reports the later failure, as `EvalM` does when it picks
-- defaults; `EvalM` under `ChoicePolicy.halt` stops at the division, a value Core leaves
-- unspecified, as it stops at each such value it evaluates.
/--
info: ("1 0", "#[] 0 #[nondeterministic choice unsupported in faithful-legacy evaluation] | 1 none")
-/
#guard_msgs in #eval (legacy "SDivIndep", modes "SDivIndep")

-- An argument with no value that the body does not read: each policy reports the failure, as
-- the statement interpreter does.
/-- info: ("1 0", "#[] 1 #[] | 1 none", "#[] 1 #[] | 1 none") -/
#guard_msgs in #eval (legacy "UnreadNonval", modes "UnreadNonval", modes "UnreadNonval" .enforce)

-- The same argument read: each run stops there.
/--
info: ("0 1", "#[] 0 #[an expression did not evaluate] | 0 (some (an expression did not evaluate))",
  "#[] 0 #[an expression did not evaluate] | 0 (some (an expression did not evaluate))")
-/
#guard_msgs in #eval (legacy "ReadNonval", modes "ReadNonval", modes "ReadNonval" .enforce)

-- A division by zero read: the stop mode stops for a picked value, the run that picks defaults
-- reports the failure its default gives.
/--
info: ("0 1", "#[] 0 #[nondeterministic choice unsupported in faithful-legacy evaluation] | 1 none",
  "#[] 0 #[nondeterministic choice unsupported in faithful-legacy evaluation] | 1 none")
-/
#guard_msgs in #eval (legacy "ReadDivZero", modes "ReadDivZero", modes "ReadDivZero" .enforce)

-- Not read: no policy stops.
/-- info: ("0 0", "#[] 0 #[] | 0 none", "#[] 0 #[] | 0 none") -/
#guard_msgs in
#eval (legacy "UnreadDivZero", modes "UnreadDivZero", modes "UnreadDivZero" .enforce)

-- A short-circuit operator on applications with no value, compared with itself: the equality
-- does not evaluate (`evalShortCircuit` gives the rebuilt call `.nonvalue`), and each run stops
-- there at once, under each policy; the statement interpreter finishes.
/--
info: ("0 0", "#[] 0 #[an expression did not evaluate] | 0 (some (an expression did not evaluate))",
  "#[] 0 #[an expression did not evaluate] | 0 (some (an expression did not evaluate))")
-/
#guard_msgs in #eval (legacy "ScEq", modes "ScEq", modes "ScEq" .enforce)

/-- `checked` in call mode `.contract`, where a call of a procedure with a body runs as its
    contract, with assumes enforced. -/
private def contractRun (n : String) : String :=
  match Program.Procedure.find? prog ⟨n, ()⟩ with
  | some q => match Program.interpretEntriesEval .contract .enforce prog [q] 100 with
    | .ok o => s!"{o.unmapped.map (·.2)} {o.diagnostics.size} {o.errors.map (·.2.describe)}"
    | .error _ => "no run"
  | none => "no run"

-- A postcondition that reads `old c` of an inout parameter whose argument was picked (`d` left
-- unset, or a division by zero): `old c` reads the ghost `c` had on entry, so every run stops
-- before the postcondition, in call mode `.execute` (the body runs) and `.contract` (the call
-- runs as its contract), with assumes ignored and enforced; so does `c == old c` after `c := 0`.
/--
info: ("0 0", "#[] 0 #[nondeterministic choice unsupported in faithful-legacy evaluation] | 0 none",
  "#[] 0 #[nondeterministic choice unsupported in faithful-legacy evaluation] | 0 none",
  "#[] 0 #[nondeterministic choice unsupported in faithful-legacy evaluation]")
-/
#guard_msgs in
#eval (legacy "OldPicked", modes "OldPicked", modes "OldPicked" .enforce, contractRun "OldPicked")

/--
info: ("0 1", "#[] 0 #[nondeterministic choice unsupported in faithful-legacy evaluation] | 0 none",
  "#[] 0 #[nondeterministic choice unsupported in faithful-legacy evaluation] | 0 none",
  "#[] 0 #[nondeterministic choice unsupported in faithful-legacy evaluation]")
-/
#guard_msgs in
#eval (legacy "OldDivZero", modes "OldDivZero", modes "OldDivZero" .enforce,
  contractRun "OldDivZero")

/--
info: ("0 0", "#[] 0 #[nondeterministic choice unsupported in faithful-legacy evaluation] | 0 none",
  "#[] 0 #[nondeterministic choice unsupported in faithful-legacy evaluation] | 0 none",
  "#[] 0 #[nondeterministic choice unsupported in faithful-legacy evaluation]")
-/
#guard_msgs in
#eval (legacy "OldSamePicked", modes "OldSamePicked", modes "OldSamePicked" .enforce,
  contractRun "OldSamePicked")

-- The same through an assignment from `old c` in the body: the assigned variable gets the ghost.
/--
info: ("0 1", "#[] 0 #[nondeterministic choice unsupported in faithful-legacy evaluation] | 0 none",
  "#[] 0 #[nondeterministic choice unsupported in faithful-legacy evaluation] | 0 none")
-/
#guard_msgs in
#eval (legacy "OldBodyPicked", modes "OldBodyPicked", modes "OldBodyPicked" .enforce)

-- The argument not picked: a verdict, that the postcondition holds at `d = 0` and fails at
-- `d = 5` (with assumes enforced the run stops at the postcondition's assumption after it).
/-- info: ("0 0", "#[] 0 #[] | 0 none", "#[] 0 #[] | 0 none", "#[] 0 #[]") -/
#guard_msgs in
#eval (legacy "OldHolds", modes "OldHolds", modes "OldHolds" .enforce, contractRun "OldHolds")

/--
info: ("0 0", "#[] 1 #[] | 1 none",
  "#[] 1 #[assumption (qOld) is false under replay environment] | 1 (some (assumption (qOld) is false under replay environment))",
  "#[] 1 #[assumption (qOld) is false under replay environment]")
-/
#guard_msgs in
#eval (legacy "OldFails", modes "OldFails", modes "OldFails" .enforce, contractRun "OldFails")

-- With assumes enforced, a choice that selects a branch into `assume false` is fixed to the
-- other branch before the marks of the run with no values are added, in a structured body and a
-- CFG: the run goes on to the assertion. With assumes ignored, the CFG branch is a real run.
/--
info: ("#[] 0 #[] | 0 none", "#[] 0 #[] | 0 none", "#[] 0 #[] | 0 none",
  "#[] 0 #[nondeterministic choice unsupported in faithful-legacy evaluation] | 0 none")
-/
#guard_msgs in
#eval (modes "PruneIgn" .enforce, modes "PruneInert" .enforce, modes "PruneCfg" .enforce,
  modes "PruneCfg")

/-- The halt of each `interpretEntriesEval` run of `n` in call mode `.contract`, assumes ignored. -/
private def contractIgn (n : String) : String :=
  match Program.Procedure.find? prog ⟨n, ()⟩ with
  | some q => match Program.interpretEntriesEval .contract .ignore prog [q] 100 with
    | .ok o => s!"{o.diagnostics.size} {o.errors.size}"
    | .error _ => "no run"
  | none => "no run"

-- A CFG procedure with an inout parameter whose entry block a jump returns to: the ghosts of the
-- body are declared in a block before the entry, once, so the run finishes, in both call modes
-- and with assumes ignored and enforced, and nothing is picked.
/-- info: ("0 0", "#[] 0 #[] | 0 none", "#[] 0 #[] | 0 none", "#[] 0 #[]", "0 0") -/
#guard_msgs in
#eval (legacy "QckCall", modes "QckCall", modes "QckCall" .enforce, contractRun "QckCall",
  contractIgn "QckCall")

/--
info: agree=true diff=none cutAt=none picked=false
legacy: [] [0] none
evalM: [] [0] none
-/
#guard_msgs in #eval compared "QckCall"

-- A replay that runs out of run fuel is compared with the run it replays by the assertion
-- failures both collected before the first of them stopped.
#guard
  let f (ls : List String) : Program.EvalCallResult :=
    { halt := some (.stuck .replayFuelExhausted), outputs := [],
      failures := ls.map fun l => (l, Lambda.LExpr.boolConst default true, #[]) }
  !InterpCompare.failuresDiverge (f ["a"]) (f ["a", "b"]) &&
    InterpCompare.failuresDiverge (f ["a"]) (f ["b", "a"])

-- A run whose replays run out of run fuel, even once more with more of it, before they collect
-- a failure the run did not: they cannot tell whether the run rests on a picked value, and say so
-- (`none`), instead of saying it does not. Here the run is taken as finished at run fuel 1.
/-- info: none -/
#guard_msgs in
#eval match Program.evalEntriesEnv prog with
  | .ok (_, _, E) =>
    let opts : EvalOpts := { fuel := E.exprEnv.config.fuel, assertPolicy := .collect,
                             assumePolicy := .ignore, callMode := .execute, choicePolicy := .halt }
    InterpCompare.evalMPickedOf opts E E "Loop1300" [⟨"r", ()⟩] [] 1
      { halt := none, failures := [], outputs := [] }
  | .error _ => some false

end InterpreterEvalDataLitsTest
