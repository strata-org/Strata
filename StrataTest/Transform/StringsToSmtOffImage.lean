/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
meta import Strata.Transform.StringsToSmt
import StrataDDM.Integration.Lean.HashCommands
meta import StrataTest.Transform.StringsToSmtTestUtil

meta section

/-!
# `stringsToSmt` off the encodings' image and off a precondition

The encoded program ranges over every SMT-LIB string, the source over the encodings only, and a
conversion with a precondition is not fixed by the source off it (its evaluator declines). These
tests check that the phase leaves the translation free where the source is, and keeps the
equations it emits satisfiable outside the image (`Strata.Transform.StringsToSmt`):

* `u16str.cast_u8` of a non-literal off its precondition is read through
  `StringsToSmt.CastU8Off`, which the phase declares: an assertion that pins its value off the
  precondition does not pass, one that holds on it does; the translation is printed;
* a conversion with a precondition applied to a literal off it is not evaluated: `cast_u8` is
  read through `StringsToSmt.CastU8Off`, `cast_smt` fails closed;
* the body of a recursive function over `u8String`, whose equations have no solution at an
  SMT-LIB string outside the bytes' range (`f(xs, y) = f(xs, y) + 1` there), is guarded by the
  constraint of `y` and falls back to a declared uninterpreted function: a true property of it
  verifies and a false one fails, where the same program written unguarded over SMT-LIB strings
  proves the false one; the translation is printed;
* an axiom of a function (`Function.axioms`) gets the constraints of its free variables of a
  non-SMT string type as premises.
-/

namespace Strata.Test.StringsToSmtOffImage

open Strata Lambda Strata.Test.StringsToSmtUtil

/-! ## `cast_u8` of a non-literal -/

-- Off its precondition (`latin1`) the value of `cast_u8(x)` is any byte string in the source:
-- `offPinned`, which a translation with the empty string there makes valid, fails, and so does
-- the obligation of the precondition where nothing assumes it. On the precondition the cast is
-- the identity on the encodings (`onPre`), and everywhere its value is a byte string (`inRange`):
-- the value read through `StringsToSmt.CastU8Off` is kept in the bytes' range.
private def castPgm : StrataDDM.Program :=
#strata
program Core;
procedure C(x : u16String)
{
  assert [onPre]: u16str.latin1(x) ==> u8str.len(u16str.cast_u8(x)) == u16str.len(x);
  assert [offPinned]: !u16str.latin1(x) ==> u8str.len(u16str.cast_u8(x)) == 0;
  assert [inRange]: int.lt(u8str.to_code(u8str.at(u16str.cast_u8(x), 0)), 256);
};
#end

/--
info: assert_onPre_calls_U16Str.CastU8_0: ✅ pass
onPre: ✅ pass
assert_offPinned_calls_U16Str.CastU8_0: ❌ fail
offPinned: ❌ fail
assert_inRange_calls_U16Str.CastU8_0: ❌ fail
inRange: ✅ pass
-/
#guard_msgs in
#eval run castPgm

/--
info: program Core;

function StringsToSmt.CastU8Off (x : smtString) : smtString;
procedure C ()
{
  assume [stringsToSmt_range_x@0_0]: str.in.re(x@0, re.*(re.range("\0", "\u{ffff}")));
  assert [assert_onPre_calls_U16Str.CastU8_0]: true;
  assert [onPre]: str.in.re(x@0, re.*(re.union(re.range("\0", "ÿ"), re.none()))) ==> str.len(if str.in.re(x@0, re.*(re.range("\0", "ÿ"))) then x@0 else if str.in.re(StringsToSmt.CastU8Off(x@0), re.*(re.range("\0", "ÿ"))) then StringsToSmt.CastU8Off(x@0) else "") == str.len(x@0);
  assert [assert_offPinned_calls_U16Str.CastU8_0]: !(str.in.re(x@0, re.*(re.union(re.range("\0", "ÿ"), re.none())))) ==> str.in.re(x@0, re.*(re.union(re.range("\0", "ÿ"), re.none())));
  assert [offPinned]: !(str.in.re(x@0, re.*(re.union(re.range("\0", "ÿ"), re.none())))) ==> str.len(if str.in.re(x@0, re.*(re.range("\0", "ÿ"))) then x@0 else if str.in.re(StringsToSmt.CastU8Off(x@0), re.*(re.range("\0", "ÿ"))) then StringsToSmt.CastU8Off(x@0) else "") == 0;
  assert [assert_inRange_calls_U16Str.CastU8_0]: str.in.re(x@0, re.*(re.union(re.range("\0", "ÿ"), re.none())));
  assert [inRange]: int.lt(str.to_code(str.at(if str.in.re(x@0, re.*(re.range("\0", "ÿ"))) then x@0 else if str.in.re(StringsToSmt.CastU8Off(x@0), re.*(re.range("\0", "ÿ"))) then StringsToSmt.CastU8Off(x@0) else "", 0)), 256);
};
-/
#guard_msgs in
#eval showTranslatedNamed castPgm ["StringsToSmt.CastU8Off", "C"]

/-! ## A conversion with a precondition, applied to a literal off it -/

-- `u16"\u{100}"` is not `latin1` and `cp"\u{30000}"` not `in_smt`: neither literal is evaluated.
-- `cast_u8` is read through `StringsToSmt.CastU8Off` (`litOffPinned` does not pass), `cast_smt`
-- fails closed.
private def litPgm : StrataDDM.Program :=
#strata
program Core;
procedure L()
{
  assert [litOffPinned]: u8str.len(u16str.cast_u8(u16"\u{100}")) == 0;
  assert [litOffSmt]: str.len(cpstr.cast_smt(cp"\u{30000}")) == 0;
  assert [litOn]: u8str.len(u16str.cast_u8(u16"ab")) == 2;
};
#end

/--
info:

Obligation assert_litOffPinned_calls_U16Str.CastU8_0: failed!

Result obtained during evaluation.


Obligation assert_litOffSmt_calls_CpStr.CastSmt_0: failed!

Result obtained during evaluation.
assert_litOffPinned_calls_U16Str.CastU8_0: ❌ fail
litOffPinned: ❌ fail
assert_litOffSmt_calls_CpStr.CastSmt_0: ❌ fail
litOffSmt: 🚨 SMT Encoding Error! SMT encoding: this obligation holds an expression stringsToSmt could not translate exactly into SMT-LIB strings (it is kept under StringsToSmt.FailClosed); the obligation fails closed
assert_litOn_calls_U16Str.CastU8_0: ✅ pass
litOn: ✅ pass
-/
#guard_msgs in
#eval run litPgm

/-! ## A recursive function over `u8String` -/

/-- cvc5 with model-based quantifier instantiation: the counterexample of `recFalse` and the
    witness of the inconsistency below are found only with it. -/
private def mbqi : Core.VerifyOptions :=
  { Core.VerifyOptions.quiet with solverOptions := #[("mbqi", "true")] }

-- On a byte string `y`, `u8str.to_code(u8str.at(y, 0)) < 256`, so `f(Cons(_, xs), y)` is
-- `f(xs, y)` and `f` is `0`; the termination lemma of the call `f(xs, y)` holds, since that
-- branch is unreachable. `f` reaches the solver as its per-constructor axioms, quantified over
-- every SMT-LIB string `y`: unguarded, the axiom of `Cons` at `y = "\u{100}"` reads
-- `f(Cons(h, t), y) = f(Cons(h, t), y) + 1`, which has no model.
private def recPgm : StrataDDM.Program :=
#strata
program Core;
datatype IntList () { Nil(), Cons(hd: int, tl: IntList) };
rec function f (@[cases] xs : IntList, y : u8String) : int
{
  if IntList..isNil(xs) then 0
  else if int.lt(u8str.to_code(u8str.at(y, 0)), 256) then f(IntList..tl(xs), y)
  else int.add(f(xs, y), 1)
};
procedure R(l : IntList, x : u8String)
{
  assume [one]: IntList..isCons(l) && IntList..isNil(IntList..tl(l));
  assert [recTrue]: f(l, x) == 0;
  assert [recFalse]: f(l, x) == 1;
};
#end

-- With the phase last, the per-constructor axioms of `f` are built from its body, by the
-- evaluator, before the phase guards it; the phase then guards each axiom by the range
-- constraint of its string variable. The axiom of `Cons` comes out as the evaluator's fuel-bounded
-- unfolding of the unreachable branch `f(xs, y) + 1`, and cvc5, with or without model-based
-- instantiation, gives up on `recTrue` at once (`:reason-unknown incomplete`, its quantifier
-- instantiation being incomplete): it is not passed, a loss of completeness, and `recFalse` is
-- not passed either. What the solver answers depends on its version and options (with full
-- saturation of quantifiers, `recTrue` passes and `recFalse` runs to the time limit), so the pins
-- check what holds either way: `recTrue`, true in the source, does not fail, and `recFalse`, false
-- in the source, does not pass.
/--
info: f_terminates_0: ✅ pass
f_terminates_1: ✅ pass
f_body_calls_IntList..tl_0: ✅ pass
assume_one_calls_IntList..tl_0: ✅ pass
-/
#guard_msgs in
#eval do
  let ls ← verdictLines (parse recPgm)
  (ls.filter fun (l : String) =>
    !(l.startsWith "recTrue:" || l.startsWith "recFalse:")).forM IO.println
  unless ls.any (·.startsWith "recTrue:") && ls.any (·.startsWith "recFalse:") do
    throw (IO.userError s!"recTrue or recFalse has no verdict: {ls}")
  if ls.any (·.startsWith "recTrue: ❌") || ls.any (·.startsWith "recFalse: ✅") then
    throw (IO.userError s!"a wrong verdict: {ls}")

/--
info: program Core;

datatype IntList {
  Nil(),
  Cons(hd : int, tl : IntList)
};
function StringsToSmt.RecOff.f (xs : IntList, y : smtString) : int;
function f (xs : IntList, y : smtString) : int {
  if str.in.re(y, re.*(re.range("\0", "ÿ"))) then if IntList..isNil(xs) then 0 else if int.lt(str.to_code(str.at(y, 0)), 256) then f(IntList..tl(xs), y) else int.add(f(xs, y), 1) else StringsToSmt.RecOff.f(xs, y)
}
-/
#guard_msgs in
#eval showTranslatedNamed recPgm ["IntList", "StringsToSmt.RecOff.f", "f"]

-- The fallback's name avoids the functions a datatype generates as well as the declared names:
-- with a constructor named `StringsToSmt.RecOff.f`, the root is padded and the fallback is
-- `StringsToSmt_.RecOff.f`.
private def recCtorPgm : StrataDDM.Program :=
#strata
program Core;
datatype IntList () { Nil(), Cons(hd: int, tl: IntList) };
datatype Tag () { StringsToSmt.RecOff.f() };
rec function f (@[cases] xs : IntList, y : u8String) : int
{
  if IntList..isNil(xs) then 0
  else if int.lt(u8str.to_code(u8str.at(y, 0)), 256) then f(IntList..tl(xs), y)
  else int.add(f(xs, y), 1)
};
procedure R(l : IntList, x : u8String)
{
  assert [recTrue]: f(l, x) == 0;
};
#end

/--
info: program Core;

datatype IntList {
  Nil(),
  Cons(hd : int, tl : IntList)
};
datatype Tag {
  StringsToSmt.RecOff.f()
};
function StringsToSmt_.RecOff.f (xs : IntList, y : smtString) : int;
function f (xs : IntList, y : smtString) : int {
  if str.in.re(y, re.*(re.range("\0", "ÿ"))) then if IntList..isNil(xs) then 0 else if int.lt(str.to_code(str.at(y, 0)), 256) then f(IntList..tl(xs), y) else int.add(f(xs, y), 1) else StringsToSmt_.RecOff.f(xs, y)
}
-/
#guard_msgs in
#eval showTranslatedNamed recCtorPgm ["IntList", "Tag", "StringsToSmt_.RecOff.f", "f"]

-- The fallback's name avoids the operators the program uses, declared or not: with an axiom that
-- uses an undeclared `StringsToSmt.RecOff.f`, the root is padded and the fallback is
-- `StringsToSmt_.RecOff.f`.
#guard
  let before := (withPhase).takeWhile (Core.phaseName · != "stringsToSmt")
  match runPhases before (parse recPgm) with
  | .ok q =>
    let m := ExprSourceLoc.synthesized "test"
    let use : Core.Expression.Expr := .app m (.op m ⟨"StringsToSmt.RecOff.f", ()⟩
      (some (.arrow .int .bool))) (.intConst m 0)
    let q := { q with decls := q.decls ++ [.ax { name := "use", e := use } .empty] }
    match Core.StringsToSmt.stringsToSmtProgram q with
    | .ok (_, out) =>
      let fns := out.decls.flatMap fun d => d.names.map (·.name)
      fns.contains "StringsToSmt_.RecOff.f"
    | .error _ => false
  | .error _ => false

-- The fallbacks of two recursive declarations get two names: with `StringsToSmt.RecOff.f`
-- declared, the root is padded, and `f`'s fallback is `StringsToSmt_.RecOff.f`, `f_0`'s
-- `StringsToSmt_.RecOff.f_0`.
private def recTwoPgm : StrataDDM.Program :=
#strata
program Core;
datatype IntList () { Nil(), Cons(hd: int, tl: IntList) };
datatype Tag () { StringsToSmt.RecOff.f() };
rec function f (@[cases] xs : IntList, y : u8String) : int
{
  if IntList..isNil(xs) then 0 else f(IntList..tl(xs), y)
};
rec function f_0 (@[cases] xs : IntList, y : u8String) : int
{
  if IntList..isNil(xs) then 0 else f_0(IntList..tl(xs), y)
};
#end

#guard match translated recTwoPgm with
  | .ok out =>
    let fns := out.decls.flatMap fun
      | .func f _ => [f.name.name]
      | _ => []
    fns.contains "StringsToSmt_.RecOff.f" && fns.contains "StringsToSmt_.RecOff.f_0" &&
      fns.eraseDups.length == fns.length
  | .error _ => false

-- A recursive function named in the reserved prefix of the `Sequence` fallbacks keeps its fallback
-- under its own prefix, so the phase declares no `Sequence` fallback for it.
private def recSeqNamePgm : StrataDDM.Program :=
#strata
program Core;
datatype IntList () { Nil(), Cons(hd: int, tl: IntList) };
rec function SeqOff.g (@[cases] xs : IntList, y : u8String) : int
{
  if IntList..isNil(xs) then 0 else SeqOff.g(IntList..tl(xs), y)
};
#end

#guard match translated recSeqNamePgm with
  | .ok out =>
    let fns := out.decls.flatMap fun d => d.names.map (·.name)
    fns.contains "StringsToSmt.RecOff.SeqOff.g" &&
      !fns.any (·.startsWith (Core.StringsToSmt.seqOffPrefix Core.StringsToSmt.genRootBase))
  | .error _ => false

-- The translation without the guard, written over SMT-LIB strings: its axioms have no model, and
-- the false `recFalse` passes. (Only the two assertions are run: the termination lemma of this
-- `f`, which recurses forever outside the bytes, times out.)
private def unguardedPgm : StrataDDM.Program :=
#strata
program Core;
datatype IntList () { Nil(), Cons(hd: int, tl: IntList) };
rec function f (@[cases] xs : IntList, y : string) : int
{
  if IntList..isNil(xs) then 0
  else if int.lt(str.to_code(str.at(y, 0)), 256) then f(IntList..tl(xs), y)
  else int.add(f(xs, y), 1)
};
procedure R(l : IntList, x : string)
{
  assume [inU8]: str.in.re(x, re.*(re.range("\u{0}", "\u{ff}")));
  assume [one]: IntList..isCons(l) && IntList..isNil(IntList..tl(l));
  assert [recTrue]: f(l, x) == 0;
  assert [recFalse]: f(l, x) == 1;
};
#end

/--
info: recTrue: ✅ pass
recFalse: ✅ pass
-/
#guard_msgs in
#eval printVerdicts (parse unguardedPgm)
  { mbqi with obligationsToVerify := some ["recTrue", "recFalse"] }

/-! ## The axioms of a function -/

/-- The metadata of the test's expressions. -/
private def m : ExprSourceLoc := ExprSourceLoc.synthesized "test"

/-- `0 <= u8str.len(y)`, `y : u8String` free. -/
private def axFree : Core.Expression.Expr :=
  .app m (.app m (.op m ⟨"Int.Le", ()⟩ (some (.arrow .int (.arrow .int .bool))))
    (.const m (.intConst 0)))
    (.app m (.op m ⟨"U8Str.Length", ()⟩ (some (.arrow (.tcons "u8String" []) .int)))
      (.fvar m ⟨"y", ()⟩ (some (.tcons "u8String" []))))

/-- `0 <= 0`, no free variable. -/
private def axClosed : Core.Expression.Expr :=
  .app m (.app m (.op m ⟨"Int.Le", ()⟩ (some (.arrow .int (.arrow .int .bool))))
    (.const m (.intConst 0))) (.const m (.intConst 0))

/-- An uninterpreted function over `u8String` with the two axioms. -/
private def gFunc : Core.Function where
  name := ⟨"g", ()⟩
  inputs := [(⟨"y", ()⟩, .tcons "u8String" [])]
  output := .int
  axioms := [axFree, axClosed]

/-- The program of `g`. -/
private def axPgm : Core.Program := { decls := [Core.Decl.func gFunc #[]] }

-- The free `y` of the first axiom gets its constraint as a premise; the closed one is kept.
/--
info: str.in.re(y, re.*(re.range("\0", "ÿ"))) ==> int.le(0, str.len(y))
int.le(0, 0)
-/
#guard_msgs in
#eval match Core.StringsToSmt.stringsToSmtProgram axPgm with
  | .ok (_, out) =>
    for d in out.decls do
      match d with
      | Core.Decl.func f _ => for ax in f.axioms do IO.println (Std.format ax).pretty
      | _ => pure ()
  | .error e => IO.println s!"error: {e}"

/-! ## Free variables of an obligation

With the phase last, an obligation's variables are free variables of its body. Each gets the
range constraint of its carrier as an `assume` at the start of the body, when every occurrence
of it carries one annotation; a name annotated at two carriers gets none, which can only lose
models (`Core.StringsToSmt.freeVarsOf`). -/

/-- `0 <= u8str.len(y)` and `0 <= cpstr.len(y)` for the free `y`, annotated `u8String` and,
    in the second, `ty`. -/
private def lenPgm (ty : Lambda.LMonoTy) : Core.Program :=
  let len (op : String) (t : Lambda.LMonoTy) : Core.Expression.Expr :=
    .app m (.app m (.op m ⟨"Int.Le", ()⟩ (some (.arrow .int (.arrow .int .bool))))
      (.const m (.intConst 0)))
      (.app m (.op m ⟨op, ()⟩ (some (.arrow t .int))) (.fvar m ⟨"y", ()⟩ (some t)))
  let opOf : String := if ty == .tcons "cpString" [] then "CpStr.Length" else "U8Str.Length"
  { decls := [Core.Decl.obligationProc ⟨"P", ()⟩
      [.cmd (.cmd (.assert "a" (len "U8Str.Length" (.tcons "u8String" [])) .empty)),
       .cmd (.cmd (.assert "b" (len opOf ty) .empty))]] }

/-- The labels of the `assume`s at the start of the translated body of `p`. -/
private def entryAssumes (p : Core.Program) : IO Unit :=
  match Core.StringsToSmt.stringsToSmtProgram p with
  | .ok (_, out) =>
    for d in out.decls do
      match d with
      | .proc q _ =>
        match q.body with
        | .structured ss _ =>
          IO.println (ss.filterMap fun
            | .cmd (.cmd (.assume l _ _)) => some l
            | _ => none)
        | _ => pure ()
      | _ => pure ()
  | .error e => IO.println s!"error: {e}"

-- One annotation: one `assume`. Two carriers: none.
/--
info: [stringsToSmt_range_y_0]
[]
-/
#guard_msgs in
#eval do
  entryAssumes (lenPgm (.tcons "u8String" []))
  entryAssumes (lenPgm (.tcons "cpString" []))

end Strata.Test.StringsToSmtOffImage

end
