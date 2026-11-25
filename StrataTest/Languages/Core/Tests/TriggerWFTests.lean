/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
meta import Strata.Transform.CoreTypeCheck
meta import Strata.Languages.Core.TriggerWF
meta import Strata.Languages.Core.IncrementalSolve
import StrataDDM.Integration.Lean.HashCommands

/-! # Well-formed triggers

The SMT encoder drops each trigger group that does not mention every bound variable it is
written for, has a bare variable as a pattern, has a pattern with a binder, or has a pattern
whose SMT encoding has an if-then-else or a Boolean connective (`Core.filterTriggers`). -/

meta section

namespace Strata.TriggerWFTests

/-- The Core program of `p`. -/
private def corePgm (p : StrataDDM.Program) : Core.Program :=
  (TransM.run Inhabited.default (translateProgram p)).fst

/-- Type check `p` and run `f` on the result, or print the type error. -/
private def withChecked (p : StrataDDM.Program) (f : Core.Program → IO Unit) : IO Unit :=
  match Core.typeCheck .quiet (corePgm p) with
  | .ok prog => f prog
  | .error e => IO.println e.message

/-- Type check `p` and print what is wrong with each trigger group the SMT encoder drops
    (`Core.Program.droppedTriggerGroups`), or `nothing dropped`. -/
private def filterResult (p : StrataDDM.Program) : IO Unit :=
  withChecked p fun prog => do
    let ps := prog.droppedTriggerGroups
    if ps.isEmpty then IO.println "nothing dropped"
    else ps.forM fun (_, prob) => IO.println (prob.format.pretty 100)

/-- Type check `p` and print it with the dropped trigger groups removed. -/
private def filteredProgram (p : StrataDDM.Program) : IO Unit :=
  withChecked p fun prog => do
    let ctx := Core.SMTTriggerContext.ofProgram prog
    IO.println (Core.formatProgram (prog.mapExprs fun e => (Core.filterTriggers ctx e).1)).pretty

/-! ## Well-formed triggers -/

private def goodPgm :=
#strata
program Core;

function f(x : int): int;
function g(x : int, y : int): int;

axiom [one]: forall x : int :: { f(x) } int.gt(f(x), 0);
axiom [two]: forall x : int, y : int :: { g(x, y) } int.lt(g(x, y), 0);
axiom [multi]: forall x : int, y : int :: { g(x, y), f(x) } int.lt(g(x, y), f(x));
axiom [groups]: forall x : int, y : int :: { g(x, y) } { g(y, x) } g(x, y) == g(y, x);
axiom [split]: forall x : int, y : int :: { f(x), f(y) } int.lt(g(x, y), f(x));
axiom [kinds]: forall x : int :: exists y : int :: { f(y) } g(x, y) == f(y);
axiom [nested]: forall x : int :: { f(x) } (forall y : int :: { g(x, y) } int.lt(g(x, y), f(x)));
axiom [interp]: forall x : int :: { int.add(f(x), 1) } int.gt(f(x), 0);

procedure P(x : int, out r : int)
spec {
  ensures [post]: int.gt(f(r), 0);
}
{
  r := x;
  assert [a]: forall y : int :: { f(y) } int.gt(f(y), 0);
};
#end

/-- info: nothing dropped -/
#guard_msgs in
#eval filterResult goodPgm

/-! ## A group that misses a bound variable -/

private def missingVarPgm :=
#strata
program Core;

function f(x : int): int;
function g(x : int, y : int): int;

axiom [bad]: forall x : int, y : int :: { f(x) } int.gt(g(x, y), f(x));
#end

/--
info: in the trigger group {f(x)}, no pattern of the group mentions the bound variable y
-/
#guard_msgs (whitespace := lax) in
#eval filterResult missingVarPgm

/-! Each group on its own has to mention every bound variable: the second group
here misses `y`. -/

private def missingVarSecondGroupPgm :=
#strata
program Core;

function f(x : int): int;
function g(x : int, y : int): int;

axiom [bad]: forall x : int, y : int :: { g(x, y) } { f(x) } int.lt(g(x, y), f(x));
#end

/--
info: in the trigger group {f(x)}, no pattern of the group mentions the bound variable y
-/
#guard_msgs (whitespace := lax) in
#eval filterResult missingVarSecondGroupPgm

/-! The quantifier keeps its well-formed group `{ g(x, y) }`. -/

/-- info: program Core;

function f (x : int) : int;
function g (x : int, y : int) : int;
axiom [bad]: forall x : int :: forall y : int ::  { g(x, y) }
  int.lt(g(x, y), f(x)); -/
#guard_msgs (whitespace := lax) in
#eval filteredProgram missingVarSecondGroupPgm

/-! A group with no pattern mentions no bound variable. When it is the only group, the
quantifier is left with no trigger. -/

private def emptyGroupPgm :=
#strata
program Core;

function f(x : int): int;

axiom [bad]: forall x : int :: {} int.gt(f(x), 0);
#end

/-- info: program Core;

function f (x : int) : int;
axiom [bad]: forall x : int :: int.gt(f(x), 0); -/
#guard_msgs (whitespace := lax) in
#eval filteredProgram emptyGroupPgm

/-! Nested quantifiers of the same kind are bound together when only the inner one has
a trigger, so the trigger has to mention the outer variable too. -/

private def nestedPgm :=
#strata
program Core;

function f(x : int): int;
function g(x : int, y : int): int;

axiom [bad]: forall x : int :: forall y : int :: { f(y) } int.gt(g(x, y), f(y));
#end

/--
info: in the trigger group {f(y)}, no pattern of the group mentions the bound variable x
-/
#guard_msgs (whitespace := lax) in
#eval filterResult nestedPgm

/-! When every group of a quantifier is dropped, the encoder binds it together with a
quantifier of the same kind in its body, so the inner trigger must also mention the outer
variable: here both `{ x }` and `{ g(y) }` are dropped. -/

private def emptiedOuterPgm :=
#strata
program Core;

function g(x : int): int;
function P(x : int, y : int): bool;

axiom [bad]: forall x : int :: { x } (forall y : int :: { g(y) } P(x, y));
#end

/-- info: in the trigger group {x}, the pattern x is a bare variable
in the trigger group {g(y)}, no pattern of the group mentions the bound variable x -/
#guard_msgs (whitespace := lax) in
#eval filterResult emptiedOuterPgm

/-! ## A bare bound variable as a pattern -/

private def bareVarPgm :=
#strata
program Core;

function f(x : int): int;

axiom [bad]: forall x : int :: { x } int.gt(f(x), 0);
#end

/--
info: in the trigger group {x}, the pattern x is a bare variable
-/
#guard_msgs in
#eval filterResult bareVarPgm

private def bareVarInGroupPgm :=
#strata
program Core;

function g(x : int, y : int): int;

axiom [bad]: forall x : int, y : int :: { g(x, y), y } int.gt(g(x, y), 0);
#end

/--
info: in the trigger group {g(x, y), y}, the pattern y is a bare variable
-/
#guard_msgs in
#eval filterResult bareVarInGroupPgm

/-! A pattern is judged in beta-normal form, and a bare free variable counts as a bare
variable too. -/

private def haveBarePgm :=
#strata
program Core;

function f(x : int): int;

axiom [bad]: forall x : int :: { have z : int = x in z } int.gt(f(x), 0);
#end

/--
info: in the trigger group {(fun z : int => z)(x)}, the pattern (fun z : int => z)(x) is a bare variable after beta reduction
-/
#guard_msgs (whitespace := lax) in
#eval filterResult haveBarePgm

private def freeVarPgm :=
#strata
program Core;

function f(x : int): int;
function Q(a : int): bool { forall y : int :: { a, f(y) } int.gt(f(y), a) }
#end

/-- info: in the trigger group {a, f(y)}, the pattern a is a bare variable -/
#guard_msgs in
#eval filterResult freeVarPgm

/-! A pattern may not contain a binder: SMT-LIB patterns are binder-free terms. -/

private def higherOrderPgm :=
#strata
program Core;

function g(x : int): int;
function app(f : int -> int, a : int): int { f(a) }

axiom [bad]: forall x : int :: { app(fun z : int => g(z), x) } int.gt(g(x), 0);
#end

/--
info: in the trigger group {app(fun z : int => g(z), x)}, the pattern app(fun z : int => g(z), x) contains a binder, which a pattern may not
-/
#guard_msgs (whitespace := lax) in
#eval filterResult higherOrderPgm

private def quantInPatternPgm :=
#strata
program Core;

function P(x : int, b : bool): bool;
function g(x : int): int;

axiom [bad]: forall x : int :: { P(x, forall y : int :: int.gt(g(y), 0)) } P(x, true);
#end

/--
info: in the trigger group {P(x, forall y : int :: int.gt(g(y), 0))}, the pattern P(x, forall y : int :: int.gt(g(y), 0)) contains a binder, which a pattern may not
-/
#guard_msgs (whitespace := lax) in
#eval filterResult quantInPatternPgm

/-! The encoder emits a non-recursive function with a body as a `define-fun`, which z3
expands inside a pattern, so a pattern is also judged in that form. `{ incr(x) }` with
`incr(a) { a }` becomes the bare `x`, and z3 rejects the query. `{ inc(x) }` still calls
the uninterpreted `g` once expanded, so it is kept. -/

private def definedBarePgm :=
#strata
program Core;

function g(x : int): int;
function inc(a : int): int { int.add(g(a), 1) }
function incr(a : int): int { a }

axiom [ok]: forall x : int :: { inc(x) } int.gt(inc(x), 0);
axiom [bad]: forall x : int :: { incr(x) } int.gt(g(incr(x)), 0);
#end

/--
info: in the trigger group {incr(x)}, the pattern incr(x) is a bare variable once the solver expands the functions defined with a body
-/
#guard_msgs (whitespace := lax) in
#eval filterResult definedBarePgm

/--
info: program Core;

function g (x : int) : int;
function inc (a : int) : int {
  int.add(g(a), 1)
}
function incr (a : int) : int {
  a
}
axiom [ok]: forall x : int ::  { inc(x) }
  int.gt(inc(x), 0);
axiom [bad]: forall x : int :: int.gt(g(incr(x)), 0);
-/
#guard_msgs (whitespace := lax) in
#eval filteredProgram definedBarePgm

/-! A function whose body is a quantifier puts a binder into the pattern once expanded,
which z3 rejects like a bare variable. -/

private def definedBinderPgm :=
#strata
program Core;

function g(x : int): int;
function P(b : bool): bool;
function allpos(a : int): bool { forall y : int :: int.gt(g(y), a) }

axiom [bad]: forall x : int :: { allpos(x) } P(allpos(x));
#end

/--
info: in the trigger group {allpos(x)}, the pattern allpos(x) contains a binder once the solver expands the functions defined with a body
-/
#guard_msgs (whitespace := lax) in
#eval filterResult definedBinderPgm

/-! z3 ignores a pattern that misses a bound variable once expanded. Here `k(x, y)`
expands, through `h`, to `g(x)`, which does not mention `y`. -/

private def definedMissingPgm :=
#strata
program Core;

function g(x : int): int;
function h(a : int): int { g(a) }
function k(a : int, b : int): int { h(a) }
function P(x : int, y : int): bool;

axiom [bad]: forall x : int, y : int :: { k(x, y) } P(x, y);
#end

/--
info: in the trigger group {k(x, y)}, no pattern of the group mentions the bound variable y once the solver expands the functions defined with a body
-/
#guard_msgs (whitespace := lax) in
#eval filterResult definedMissingPgm

/-! A function that calls the one before it twice squares the number of copies of the
argument in a pattern's expansion: `{ d4(x) }` expands to a tree with 256 copies of `x`,
which the check examines, and `{ d5(x) }` to one with 65536, more nodes than it examines,
so it is judged as written only and kept. `{ e4(x, y) }` mentions `y`, but its expansion,
of the same size as that of `d4(x)`, does not, so it is dropped. -/

private def definedChainPgm :=
#strata
program Core;

function g(x : int, y : int): int;
function d1(x : int): int { g(x, x) }
function d2(x : int): int { d1(d1(x)) }
function d3(x : int): int { d2(d2(x)) }
function d4(x : int): int { d3(d3(x)) }
function d5(x : int): int { d4(d4(x)) }
function e1(x : int, y : int): int { g(x, x) }
function e2(x : int, y : int): int { e1(e1(x, y), y) }
function e3(x : int, y : int): int { e2(e2(x, y), y) }
function e4(x : int, y : int): int { e3(e3(x, y), y) }

axiom [four]: forall x : int :: { d4(x) } int.ge(d4(x), 0);
axiom [five]: forall x : int :: { d5(x) } int.ge(d5(x), 0);
axiom [fourMiss]: forall x : int, y : int :: { e4(x, y) } int.ge(e4(x, y), 0);
#end

/--
info: in the trigger group {e4(x, y)}, no pattern of the group mentions the bound variable y once the solver expands the functions defined with a body
-/
#guard_msgs (whitespace := lax) in
#eval filterResult definedChainPgm

/-! `fK` applies `f(K-1)` to its own result, so `{ f30(x) }` stands for a tree of 2^30 calls
whose expansion is the bare `x`. Each function's body is expanded once, so the check takes
work in proportion to the number of functions, not to the size of the tree, and drops the
group, as it drops `{ f3(x) }`. -/

private def doublingChainPgm :=
#strata
program Core;

function f0(a : int): int { a }
function f1(a : int): int { f0(f0(a)) }
function f2(a : int): int { f1(f1(a)) }
function f3(a : int): int { f2(f2(a)) }
function f4(a : int): int { f3(f3(a)) }
function f5(a : int): int { f4(f4(a)) }
function f6(a : int): int { f5(f5(a)) }
function f7(a : int): int { f6(f6(a)) }
function f8(a : int): int { f7(f7(a)) }
function f9(a : int): int { f8(f8(a)) }
function f10(a : int): int { f9(f9(a)) }
function f11(a : int): int { f10(f10(a)) }
function f12(a : int): int { f11(f11(a)) }
function f13(a : int): int { f12(f12(a)) }
function f14(a : int): int { f13(f13(a)) }
function f15(a : int): int { f14(f14(a)) }
function f16(a : int): int { f15(f15(a)) }
function f17(a : int): int { f16(f16(a)) }
function f18(a : int): int { f17(f17(a)) }
function f19(a : int): int { f18(f18(a)) }
function f20(a : int): int { f19(f19(a)) }
function f21(a : int): int { f20(f20(a)) }
function f22(a : int): int { f21(f21(a)) }
function f23(a : int): int { f22(f22(a)) }
function f24(a : int): int { f23(f23(a)) }
function f25(a : int): int { f24(f24(a)) }
function f26(a : int): int { f25(f25(a)) }
function f27(a : int): int { f26(f26(a)) }
function f28(a : int): int { f27(f27(a)) }
function f29(a : int): int { f28(f28(a)) }
function f30(a : int): int { f29(f29(a)) }
function P(x : int): bool;

axiom [deep]: forall x : int :: { f30(x) } P(x);
axiom [shallow]: forall x : int :: { f3(x) } P(x);
#end

/--
info: in the trigger group {f30(x)}, the pattern f30(x) is a bare variable once the solver expands the functions defined with a body
in the trigger group {f3(x)}, the pattern f3(x) is a bare variable once the solver expands the functions defined with a body
-/
#guard_msgs (whitespace := lax) in
#eval filterResult doublingChainPgm

/-! A chain of 50 functions, each calling the one before it once, expands in full. -/

private def linearChainPgm :=
#strata
program Core;

function l0(a : int): int { a }
function l1(a : int): int { l0(a) }
function l2(a : int): int { l1(a) }
function l3(a : int): int { l2(a) }
function l4(a : int): int { l3(a) }
function l5(a : int): int { l4(a) }
function l6(a : int): int { l5(a) }
function l7(a : int): int { l6(a) }
function l8(a : int): int { l7(a) }
function l9(a : int): int { l8(a) }
function l10(a : int): int { l9(a) }
function l11(a : int): int { l10(a) }
function l12(a : int): int { l11(a) }
function l13(a : int): int { l12(a) }
function l14(a : int): int { l13(a) }
function l15(a : int): int { l14(a) }
function l16(a : int): int { l15(a) }
function l17(a : int): int { l16(a) }
function l18(a : int): int { l17(a) }
function l19(a : int): int { l18(a) }
function l20(a : int): int { l19(a) }
function l21(a : int): int { l20(a) }
function l22(a : int): int { l21(a) }
function l23(a : int): int { l22(a) }
function l24(a : int): int { l23(a) }
function l25(a : int): int { l24(a) }
function l26(a : int): int { l25(a) }
function l27(a : int): int { l26(a) }
function l28(a : int): int { l27(a) }
function l29(a : int): int { l28(a) }
function l30(a : int): int { l29(a) }
function l31(a : int): int { l30(a) }
function l32(a : int): int { l31(a) }
function l33(a : int): int { l32(a) }
function l34(a : int): int { l33(a) }
function l35(a : int): int { l34(a) }
function l36(a : int): int { l35(a) }
function l37(a : int): int { l36(a) }
function l38(a : int): int { l37(a) }
function l39(a : int): int { l38(a) }
function l40(a : int): int { l39(a) }
function l41(a : int): int { l40(a) }
function l42(a : int): int { l41(a) }
function l43(a : int): int { l42(a) }
function l44(a : int): int { l43(a) }
function l45(a : int): int { l44(a) }
function l46(a : int): int { l45(a) }
function l47(a : int): int { l46(a) }
function l48(a : int): int { l47(a) }
function l49(a : int): int { l48(a) }
function l50(a : int): int { l49(a) }
function P(x : int): bool;

axiom [deep]: forall x : int :: { l50(x) } P(x);
#end

/--
info: in the trigger group {l50(x)}, the pattern l50(x) is a bare variable once the solver expands the functions defined with a body
-/
#guard_msgs (whitespace := lax) in
#eval filterResult linearChainPgm

/-! A pattern whose SMT encoding has an if-then-else or a Boolean connective is dropped: z3
ignores it, and cvc5 never matches it. A `!` at the root of a pattern, equality and the
Boolean `<==>` are kept. Truncating division and remainder are encoded as an if-then-else,
signed-division overflow as an `and`, and unsigned-negation overflow as a `!`, which counts
even at the root. -/

private def connectivePgm :=
#strata
program Core;

function f(x : int): int;
function p(x : int): bool;
function q(x : int): bool;
function h(b : bool): int;
function P(a : bv W8): bool;

axiom [ite]: forall x : int :: { if p(x) then f(x) else 0 } int.gt(f(x), 0);
axiom [and]: forall x : int :: { h(p(x) && q(x)) } int.gt(f(x), 0);
axiom [or]: forall x : int :: { h(p(x) || q(x)) } int.gt(f(x), 0);
axiom [implies]: forall x : int :: { h(p(x) ==> q(x)) } int.gt(f(x), 0);
axiom [notBelow]: forall x : int :: { h(!p(x)) } int.gt(f(x), 0);
axiom [divT]: forall x : int :: { f(int.divT(x, 2)) } int.gt(f(x), 0);
axiom [modT]: forall x : int :: { f(int.modT(x, 2)) } int.gt(f(x), 0);
axiom [sDivOverflow]: forall a : bv W8 :: { h(bv8.sDivOverflow(a, a)) } P(a);
axiom [uNegOverflow]: forall a : bv W8 :: { bv8.uNegOverflow(a) } P(a);
axiom [notRoot]: forall x : int :: { !p(x) } int.gt(f(x), 0);
axiom [eq]: forall x : int :: { h(p(x) == q(x)) } int.gt(f(x), 0);
axiom [equiv]: forall x : int :: { h(p(x) <==> q(x)) } int.gt(f(x), 0);
#end

/--
info: in the trigger group {if p(x) then f(x) else 0}, the pattern if p(x) then f(x) else 0 has an if-then-else or a Boolean connective in its SMT encoding, which solvers do not match on
in the trigger group {h(p(x) && q(x))}, the pattern h(p(x) && q(x)) has an if-then-else or a Boolean connective in its SMT encoding, which solvers do not match on
in the trigger group {h(p(x) || q(x))}, the pattern h(p(x) || q(x)) has an if-then-else or a Boolean connective in its SMT encoding, which solvers do not match on
in the trigger group {h(p(x) ==> q(x))}, the pattern h(p(x) ==> q(x)) has an if-then-else or a Boolean connective in its SMT encoding, which solvers do not match on
in the trigger group {h(!(p(x)))}, the pattern h(!(p(x))) has an if-then-else or a Boolean connective in its SMT encoding, which solvers do not match on
in the trigger group {f(int.divT(x, 2))}, the pattern f(int.divT(x, 2)) has an if-then-else or a Boolean connective in its SMT encoding, which solvers do not match on
in the trigger group {f(int.modT(x, 2))}, the pattern f(int.modT(x, 2)) has an if-then-else or a Boolean connective in its SMT encoding, which solvers do not match on
in the trigger group {h(bv8.sDivOverflow(a, a))}, the pattern h(bv8.sDivOverflow(a, a)) has an if-then-else or a Boolean connective in its SMT encoding, which solvers do not match on
in the trigger group {bv8.uNegOverflow(a)}, the pattern bv8.uNegOverflow(a) has an if-then-else or a Boolean connective in its SMT encoding, which solvers do not match on
-/
#guard_msgs (whitespace := lax) in
#eval filterResult connectivePgm

/-! Only the group with the connective is dropped; a group with one among other patterns is
dropped whole. A group that has a connective and misses a bound variable is reported for the
connective. -/

private def connectiveGroupsPgm :=
#strata
program Core;

function f(x : int): int;
function p(x : int): bool;
function q(x : int): bool;
function h(b : bool): int;

axiom [twoGroups]: forall x : int :: { f(x) } { h(p(x) && q(x)) } int.gt(f(x), 0);
axiom [onePattern]: forall x : int :: { f(x), h(p(x) && q(x)) } int.gt(f(x), 0);
axiom [missing]: forall x : int, y : int :: { h(p(x) && q(x)) } int.gt(f(y), 0);
#end

/--
info: program Core;

function f (x : int) : int;
function p (x : int) : bool;
function q (x : int) : bool;
function h (b : bool) : int;
axiom [twoGroups]: forall x : int ::  { f(x) }
  int.gt(f(x), 0);
axiom [onePattern]: forall x : int :: int.gt(f(x), 0);
axiom [missing]: forall x : int :: forall y : int :: int.gt(f(y), 0);
-/
#guard_msgs (whitespace := lax) in
#eval filteredProgram connectiveGroupsPgm

/--
info: in the trigger group {h(p(x) && q(x))}, the pattern h(p(x) && q(x)) has an if-then-else or a Boolean connective in its SMT encoding, which solvers do not match on
in the trigger group {f(x), h(p(x) && q(x))}, the pattern h(p(x) && q(x)) has an if-then-else or a Boolean connective in its SMT encoding, which solvers do not match on
in the trigger group {h(p(x) && q(x))}, the pattern h(p(x) && q(x)) has an if-then-else or a Boolean connective in its SMT encoding, which solvers do not match on
-/
#guard_msgs (whitespace := lax) in
#eval filterResult connectiveGroupsPgm

/-! A connective inside a function with a body counts once the solver expands the function. -/

private def definedConnectivePgm :=
#strata
program Core;

function f(x : int): int;
function p(x : int): bool;
function q(x : int): bool;
function both(a : int): bool { p(a) && q(a) }
function absf(a : int): int { if int.lt(a, 0) then int.neg(a) else a }
function h(b : bool): int;

axiom [viaBoth]: forall x : int :: { h(both(x)) } int.gt(f(x), 0);
axiom [viaAbs]: forall x : int :: { f(absf(x)) } int.gt(f(x), 0);
#end

/--
info: in the trigger group {h(both(x))}, the pattern h(both(x)) has an if-then-else or a Boolean connective in its SMT encoding once the solver expands the functions defined with a body
in the trigger group {f(absf(x))}, the pattern f(absf(x)) has an if-then-else or a Boolean connective in its SMT encoding once the solver expands the functions defined with a body
-/
#guard_msgs (whitespace := lax) in
#eval filterResult definedConnectivePgm

/-! cvc5 does not match a pattern with a connective, and uses none of its own triggers while
the group is there; with the group dropped, cvc5 proves the obligation. -/

private def connectiveVerifyPgm :=
#strata
program Core;

function f(x : int): int;
function p(x : int): bool;
function q(x : int): bool;
function h(b : bool): int;

axiom [pos]: forall x : int :: { h(p(x) && q(x)) } int.gt(f(x), 0);

procedure P()
{
  assert [a]: int.gt(f(1), 0);
};
#end

/-- info:
Obligation: a
Property: assert
Result: ✅ pass -/
#guard_msgs (whitespace := lax) in
#eval Core.verify connectiveVerifyPgm
  (options := { Core.VerifyOptions.quiet with solver := "cvc5" })

/-! A trigger that is not built from the trigger operators is malformed, and dropped whole. -/

/--
info: malformed trigger ((~Triggers.addGroup : (arrow TriggerGroup (arrow Triggers Triggers))) #1
  (~Triggers.empty : Triggers))
-/
#guard_msgs (whitespace := lax) in
#eval
  let m : Core.ExpressionMetadata := default
  let tr : Core.Expression.Expr :=
    .app m (.app m Core.addTriggerGroupOp (.intConst m 1)) Core.emptyTriggersOp
  match (Core.filterTriggers {} (.quant m .all "x" (some .int) tr (.boolConst m true))).2 with
  | [(_, problem)] => IO.println (problem.format.pretty 1000)
  | _ => IO.println "unexpected"

/-! A function whose only abstraction is a redex, such as a `have` binding, can be
called in a pattern. -/

private def haveBodyPgm :=
#strata
program Core;

function g(x : int): int;
function k(i : int): int { have c : int = i in g(c) }

axiom [ok]: forall x : int :: { k(x) } int.gt(k(x), 0);
#end

/-- info: nothing dropped -/
#guard_msgs in
#eval filterResult haveBodyPgm

/-! A call that only beta reduction exposes is expanded too: function bodies are stored in
beta-normal form, so `k(x)` expands to `incr(x)` and then to the bare `x`. -/

private def haveBodyBarePgm :=
#strata
program Core;

function incr(a : int): int { a }
function k(i : int): int { have c : int = i in incr(c) }

axiom [bad]: forall x : int :: { k(x) } int.gt(k(x), 0);
#end

/--
info: in the trigger group {k(x)}, the pattern k(x) is a bare variable once the solver expands the functions defined with a body
-/
#guard_msgs (whitespace := lax) in
#eval filterResult haveBodyBarePgm

private def haveBodyVerifyPgm :=
#strata
program Core;

function g(x : int): int;
function k(i : int): int { have c : int = i in g(c) }

axiom [pos]: forall x : int :: { k(x) } int.gt(k(x), 0);

procedure P()
{
  assert [a]: int.gt(k(1), 0);
};
#end

/-- info:
Obligation: a
Property: assert
Result: ✅ pass -/
#guard_msgs in
#eval Core.verify haveBodyVerifyPgm (options := Core.VerifyOptions.quiet)

/-! With `{ x }` the query z3 gets has `:pattern (x)`, which z3 rejects. With the group dropped
z3 proves the obligation. -/

private def bareVarVerifyPgm :=
#strata
program Core;

function f(x : int): int;

axiom [pos]: forall x : int :: { x } int.gt(f(x), 0);

procedure P()
{
  assert [a]: int.gt(f(1), 0);
};
#end

/-- info:
Obligation: a
Property: assert
Result: ✅ pass -/
#guard_msgs (whitespace := lax) in
#eval Core.verify bareVarVerifyPgm (options := { Core.VerifyOptions.quiet with solver := "z3" })

/-! A dropped group never makes a false goal pass: with `{ x }` dropped, `a` still passes and
`b`, which the axiom does not imply, is not proved, on z3 and on cvc5. -/

private def bareVarFalseGoalPgm :=
#strata
program Core;

function f(x : int): int;

axiom [pos]: forall x : int :: { x } int.gt(f(x), 0);

procedure P()
{
  assert [a]: int.gt(f(1), 0);
  assert [b]: int.gt(f(1), 1);
};
#end

/-- info:
Obligation: a
Property: assert
Result: ✅ pass

Obligation: b
Property: assert
Result: ❓ unknown -/
#guard_msgs (whitespace := lax) in
#eval Core.verify bareVarFalseGoalPgm (options := { Core.VerifyOptions.quiet with solver := "z3" })

/-- info:
Obligation: a
Property: assert
Result: ✅ pass

Obligation: b
Property: assert
Result: ❓ unknown -/
#guard_msgs (whitespace := lax) in
#eval Core.verify bareVarFalseGoalPgm
  (options := { Core.VerifyOptions.quiet with solver := "cvc5" })

/-! A trigger on a function declared inside a procedure: `incr(x)` is the bare `x` once `incr`
is inlined or expanded, so the encoder drops the group, and z3 proves the obligation. -/

private def localFunctionVerifyPgm :=
#strata
program Core;

function g(x : int): int;

procedure P(c : int)
{
  function incr(a : int): int { a }
  assume [h]: forall x : int :: { incr(x) } int.gt(g(incr(x)), 0);
  assert [a]: int.gt(g(5), 0);
};
#end

/-- info:
Obligation: a
Property: assert
Result: ✅ pass -/
#guard_msgs (whitespace := lax) in
#eval Core.verify localFunctionVerifyPgm
  (options := { Core.VerifyOptions.quiet with solver := "z3" })

/-! At the default verbosity, a run prints one warning per group dropped from the program as
type checking returns it, with the location of its quantifier (this embedded program has no
source locations). -/

/--
info: [Strata.Core] Type checking succeeded.

[warning] dropped a trigger group: in the trigger group {x}, the pattern x is a bare variable
---
info:
Obligation: a
Property: assert
Result: ✅ pass
-/
#guard_msgs (whitespace := lax) in
#eval Core.verify bareVarVerifyPgm (options := { Core.VerifyOptions.default with solver := "z3" })

/-! The debug line for the dropped group of `bareVarVerifyPgm`, which `--verbose debug`
prints. -/

/-- info: <synthesized:value>:0-0: dropped a trigger group: in the trigger group {x}, the pattern x is a bare variable -/
#guard_msgs (whitespace := lax) in
#eval withChecked bareVarVerifyPgm fun prog => do
  let drops := prog.droppedTriggerGroups
  -- The default location, so the line does not depend on where the axiom sits in this file.
  drops.forM fun (_, problem) => IO.println (Core.droppedTriggerGroupLine (default, problem))

/-! The statistic counts the groups dropped from each obligation's goal and path condition, on
the per-obligation back end and on the incremental one. `dropStats` prints both, and how many
goals the incremental back end sent alone (`incremental.sentAlone`). -/

/-- The dropped-trigger-group statistic of `p` on each back end, and the incremental back end's
    count of goals sent alone. -/
private def dropStats (p : StrataDDM.Program) : IO Unit :=
  withChecked p fun prog => do
    let statsOf (solver : Core.CoreSMTSolver) : IO Statistics := do
      match ← (solver Core.Factory prog).toBaseIO with
      | .ok (_, stats) => pure stats
      | .error e => throw (IO.userError s!"{e.format none}")
    let key := s!"{Core.Evaluator.Stats.smtDroppedTriggerGroups}"
    let counter ← IO.mkRef 0
    let pctx ← (Strata.Pipeline.PipelineContext.create (outputMode := .quiet) : BaseIO _)
    let perObligation ← IO.FS.withTempDir fun dir =>
      statsOf (Core.mkDefaultCoreSMTSolver Core.VerifyOptions.quiet counter dir (pctx := pctx))
    let incremental ← statsOf (Core.IncrementalSolve.coreSMTSolver 1
      { Core.VerifyOptions.quiet with incremental := true })
    IO.println s!"per-obligation: {perObligation.get key}, incremental: {incremental.get key}, \
      sent alone: {incremental.get "incremental.sentAlone"}"

/-! The axiom with `{ x }` is in the path condition of both obligations, so it counts twice;
the incremental back end checks both goals in one session. -/

private def bareVarTwicePgm :=
#strata
program Core;

function f(x : int): int;

axiom [pos]: forall x : int :: { x } int.gt(f(x), 0);

procedure P()
{
  assert [a]: int.gt(f(1), 0);
  assert [b]: int.gt(f(2), 0);
};
#end

/-- info: per-obligation: 2, incremental: 2, sent alone: 0 -/
#guard_msgs in
#eval dropStats bareVarTwicePgm

/-! A program with one goal: the incremental back end sends it alone, and still counts its
dropped group. -/

/-- info: per-obligation: 1, incremental: 1, sent alone: 1 -/
#guard_msgs in
#eval dropStats bareVarVerifyPgm

/-! A datatype tester is emitted as an SMT-LIB tester, not as a `define-fun`, so a group on
`Shape..isCircle(x)` is kept, and z3 proves `g` with it. A function whose body is the tester
is expanded to the tester, and its group is kept too. `bad` does not follow from the axioms. -/

private def testerPgm :=
#strata
program Core;

datatype Shape { Circle(r : int), Square(s : int) };

function R(x : Shape): bool;
function Q(x : Shape): bool;
function circ(x : Shape): bool { Shape..isCircle(x) }

axiom [a1]: forall x : Shape :: { Shape..isCircle(x) } R(x);
axiom [a2]: forall x : Shape :: { R(x) } Q(x);
axiom [a3]: forall x : Shape :: { circ(x) } R(x);

procedure P(c : Shape)
{
  assume [h]: Shape..isCircle(c);
  assert [g]: Q(c);
  assert [bad]: Shape..isSquare(c);
};
#end

/-- info: nothing dropped -/
#guard_msgs in
#eval filterResult testerPgm

/-- info: per-obligation: 0, incremental: 0, sent alone: 0 -/
#guard_msgs in
#eval dropStats testerPgm

/-- info:
Obligation: g
Property: assert
Result: ✅ pass

Obligation: bad
Property: assert
Result: ❓ unknown -/
#guard_msgs (whitespace := lax) in
#eval Core.verify testerPgm (options := { Core.VerifyOptions.quiet with solver := "z3" })

/-! ## Triggers in a procedure body -/

private def procPgm :=
#strata
program Core;

function g(x : int, y : int): int;

procedure P(x : int, out r : int)
{
  r := x;
  assert [a]: forall y : int, z : int :: { g(y, y) } int.gt(g(y, z), 0);
};
#end

/--
info: in the trigger group {g(y, y)}, no pattern of the group mentions the bound variable z
-/
#guard_msgs (whitespace := lax) in
#eval filterResult procPgm

private def ensuresPgm :=
#strata
program Core;

function f(x : int): int;

procedure P(x : int, out r : int)
spec {
  ensures [post]: forall y : int :: { r } int.gt(f(y), r);
}
{
  r := x;
};
#end

/-- info: in the trigger group {r}, the pattern r is a bare variable -/
#guard_msgs in
#eval filterResult ensuresPgm

end Strata.TriggerWFTests
