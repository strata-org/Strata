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
# `stringsToSmt`: every string becomes an SMT-LIB string

The phase writes `u8String` and `u16String` values as SMT-LIB strings of the same elements, under
the range constraint `inU8`/`inU16`, and `cpString` and `u32String` values as two characters per
element, under `PAIRS` (`Strata.Transform.StringsToSmt`). These tests run programs over each
carrier through a pipeline with the phase, with cvc5:

* for each carrier, a valid obligation (one that needs the range constraint included) passes and
  an invalid one fails;
* `exists s : u8String :: P(s)` and `exists s : cpString :: P(s)` with an unsatisfiable `P` do
  not pass, so the constraint is a conjunct under `exists`;
* the pair encoding of `cp"é😀\u{e007f}"`, its length, `contains`, `indexof`, `substr`, `at` and
  `<`, against the solver;
* a `forall` over `cpString`, used as an assertion and as an axiom;
* the `u8String`/`u16String` constraints of a quantifier, a parameter, an `init` and a `havoc`;
* a datatype with a `cpString` field is translated; a type constructor other than a
  function type, a map, a sequence and a set applied to `cpString`, a recursive function whose
  output type is not `eqSafe` or with a parameter of a type holding a non-SMT string other than
  a string type, and a function axiom with a free variable of such a type are kept as they are,
  and the run fails;
* a construct with no exact translation is read through an uninterpreted function the phase
  declares: its obligation is decided, its counterexamples validated, and the program's other
  obligations get their verdicts;
* a string literal outside SMT-LIB's alphabet is a parse error unless it is a `cpString` literal,
  which the phase translates;
* a counterexample that depends on an uninterpreted function over `cpString` is demoted to
  unknown.
-/

namespace Strata.Test.StringsToSmt

open Strata Lambda Strata.Test.StringsToSmtUtil

/-! ## Each carrier: a valid and an invalid obligation -/

private def carriers : StrataDDM.Program :=
#strata
program Core;
procedure U8(x : u8String)
{
  check [u8Valid]: int.lt(u8str.to_code(u8str.at(x, 0)), 256) &&
    u8str.len(u8str.concat(x, u8"ab")) == int.add(u8str.len(x), 2);
  check [u8Invalid]: u8str.len(x) == 1;
};
procedure U16(x : u16String)
{
  check [u16Valid]: int.lt(u16str.to_code(u16str.at(x, 0)), 65536) &&
    u16str.prefixof(x, u16str.concat(x, u16"\u{d800}"));
  check [u16Invalid]: u16str.contains(x, u16"a");
};
procedure Cp(x : cpString)
{
  check [cpValid]: int.lt(cpstr.to_code(cpstr.at(x, 0)), 1114112) &&
    cpstr.len(cpstr.concat(x, cp"é😀")) == int.add(cpstr.len(x), 2);
  check [cpInvalid]: int.lt(cpstr.to_code(cpstr.at(x, 0)), 65536);
};
procedure U32(x : u32String)
{
  check [u32Valid]: int.le(int.neg(1), u32str.to_code(x)) &&
    int.lt(u32str.to_code(x), 4294967296);
  check [u32Invalid]: u32str.to_code(x) == int.neg(1);
};
#end

/--
info: u8Valid: ✅ pass
u8Invalid: ❌ fail
u16Valid: ✅ pass
u16Invalid: ❌ fail
cpValid: ✅ pass
cpInvalid: ❌ fail
u32Valid: ✅ pass
u32Invalid: ❌ fail
-/
#guard_msgs in
#eval run carriers

-- With the phase, it runs last, right before the back end.
#guard ((withPhase).map Core.phaseName).take 5 ==
    ["typeCheck", "desugarAsserts", "eraseAscriptions", "assertNoCFGBodies", "callElim"] &&
  ((withPhase).map Core.phaseName).getLast? == some "stringsToSmt"

/-! ## The range constraint is a conjunct under `exists` -/

-- No byte is 300, and no code point is `0x110000`: neither assertion holds, and neither passes.
-- Encoded without its conjunct, each would hold (an SMT-LIB string `"\u{12c}"`, a pair `0x440`,
-- `0x10000`). cvc5 decides none of the four, the witnesses that exist included: it reports
-- `unknown` on these quantified string goals. The translation below shows the conjunct.
private def existsPgm : StrataDDM.Program :=
#strata
program Core;
procedure E()
{
  check [exU8None]: exists s : u8String :: u8str.to_code(s) == 300;
  check [exCpNone]: exists s : cpString :: cpstr.to_code(s) == 1114112;
  check [exU8Some]: exists s : u8String :: u8str.to_code(s) == 200;
  check [exCpSome]: exists s : cpString :: cpstr.to_code(s) == 1114111;
};
#end

/--
info: exU8None: ❓ unknown
exCpNone: ❓ unknown
exU8Some: ❓ unknown
exCpSome: ❓ unknown
-/
#guard_msgs in
#eval run existsPgm

/--
info: program Core;

procedure E ()
{
  check [exU8None]: exists s : smtString :: str.in.re(s, re.*(re.range("\0", "ÿ"))) && str.to_code(s) == 300;
  check [exCpNone]: exists s : smtString :: str.in.re(s, re.*(re.concat(re.range("\0", "п"), re.range("𐀀", "𐏿")))) && int.mod(str.len(s), 2) == 0 && (if str.len(s) == 2 then int.sub(int.add(int.mul(str.to_code(str.at(s, 0)), 1024), str.to_code(str.at(s, 1))), 65536) else int.neg(1)) == 1114112;
  check [exU8Some]: exists s : smtString :: str.in.re(s, re.*(re.range("\0", "ÿ"))) && str.to_code(s) == 200;
  check [exCpSome]: exists s : smtString :: str.in.re(s, re.*(re.concat(re.range("\0", "п"), re.range("𐀀", "𐏿")))) && int.mod(str.len(s), 2) == 0 && (if str.len(s) == 2 then int.sub(int.add(int.mul(str.to_code(str.at(s, 0)), 1024), str.to_code(str.at(s, 1))), 65536) else int.neg(1)) == 1114111;
};
-/
#guard_msgs in
#eval showTranslatedProc existsPgm "E"

/-! ## The pair encoding of `cp"é😀\u{e007f}"` -/

-- Each element is a high character `u / 0x400` and a low one `0x10000 + u % 0x400`.
/-- info: [0, 65769, 125, 66048, 896, 65663] -/
#guard_msgs in
#eval (Strata.Str.StrOf.toSmtEnc (c := .codePoints)
  (Strata.Str.StrOf.mk [0xE9, 0x1F600, 0xE007F] (by decide))).val

-- The solver reads the encoding of a variable equal to it.
private def pairPgm : StrataDDM.Program :=
#strata
program Core;
procedure Pair(s : cpString)
spec {
  requires [lit]: s == cp"é😀\u{e007f}";
}
{
  check [len]: cpstr.len(s) == 3;
  check [contains]: cpstr.contains(s, cp"😀\u{e007f}");
  check [notContains]: !cpstr.contains(s, cp"\u{e007f}é");
  check [indexof]: cpstr.indexof(s, cp"\u{e007f}", 0) == 2;
  check [indexofFrom]: cpstr.indexof(s, cp"😀", 2) == int.neg(1);
  check [indexofNeg]: cpstr.indexof(s, cp"", int.neg(1)) == int.neg(1);
  check [substr]: cpstr.substr(s, 1, 1) == cp"😀";
  check [substrNeg]: cpstr.substr(s, int.neg(1), 2) == cp"";
  check [at]: cpstr.at(s, 2) == cp"\u{e007f}";
  check [atOut]: cpstr.at(s, 3) == cp"";
  check [lt]: cpstr.lt(cp"é", s) && cpstr.lt(s, cp"ê");
  check [toCode]: cpstr.to_code(cpstr.at(s, 1)) == 128512;
  check [fromCode]: cpstr.from_code(917631) == cpstr.at(s, 2);
  check [wrong]: cpstr.len(s) == 6;
};
#end

/--
info: len: ✅ pass
contains: ✅ pass
notContains: ✅ pass
indexof: ✅ pass
indexofFrom: ✅ pass
indexofNeg: ✅ pass
substr: ✅ pass
substrNeg: ✅ pass
at: ✅ pass
atOut: ✅ pass
lt: ✅ pass
toCode: ✅ pass
fromCode: ✅ pass
wrong: ❌ fail
-/
#guard_msgs in
#eval run pairPgm

/-! ## A `forall` over `cpString` -/

-- `cpForall` needs the premise: an SMT-LIB string of length two outside the pairs has a
-- `to_code` up to `0x2FFFF * 0x400`. The axiom is assumed with its premise.
private def forallPgm : StrataDDM.Program :=
#strata
program Core;
function f(s : cpString) : int;
axiom [fNonNeg]: forall s : cpString :: int.le(0, f(s));
procedure A(x : cpString)
{
  check [cpForall]: forall s : cpString :: int.lt(cpstr.to_code(s), 1114112);
  check [fromAxiom]: int.le(0, f(x));
  check [cpForallWrong]: forall s : cpString :: int.lt(cpstr.len(s), 2);
};
#end

/--
info: cpForall: ✅ pass
fromAxiom: ✅ pass
cpForallWrong: ❓ unknown
-/
#guard_msgs in
#eval run forallPgm

/-! ## `u8String` and `u16String` constraints: quantifier, parameter, `init` and `havoc` -/

private def placesPgm : StrataDDM.Program :=
#strata
program Core;
procedure Places(p : u16String)
{
  var x : u8String;
  var y : u16String;
  y := u16"\u{ffff}";
  havoc y;
  check [inQuantifier]: forall s : u8String :: int.lt(u8str.to_code(s), 256);
  check [inParameter]: int.lt(u16str.to_code(p), 65536);
  check [afterInit]: int.lt(u8str.to_code(x), 256);
  check [afterHavoc]: int.lt(u16str.to_code(y), 65536);
  check [afterHavocWrong]: int.lt(u16str.to_code(y), 256);
};
#end

/--
info: inQuantifier: ✅ pass
inParameter: ✅ pass
afterInit: ✅ pass
afterHavoc: ✅ pass
afterHavocWrong: ❌ fail
-/
#guard_msgs in
#eval run placesPgm

/-! ## A datatype with a `cpString` field is translated

`Named` is declared at `smtString` fields, under a name of the phase's root, and `named` gets its
verdict. -/

private def datatypePgm : StrataDDM.Program :=
#strata
program Core;
datatype Named () { MkNamed(name: cpString) };
procedure D(n : Named)
{
  check [named]: cpstr.len(Named..name(n)) == cpstr.len(Named..name(n));
};
#end

/--
info: named: ✅ pass
-/
#guard_msgs in
#eval run datatypePgm

/-! ## A type constructor applied to a non-SMT string

An abstract type constructor applied to a type holding a non-SMT string would be written over
`string`, though nothing relates its values to their encodings: the phase keeps what writes it as
it is, and the run fails. An instance of a datatype is translated
at the translated arguments (`Opt cpString` as `Opt smtString`): its values are its constructors
applied to their fields, encoded one to one. -/

private def abstractInstPgm : StrataDDM.Program :=
#strata
program Core;
type Box (a : Type);
procedure B(x : Box cpString, y : Box cpString)
{
  check [refl]: x == x;
  check [boxOpen]: x == y;
};
#end

-- `B` writes `T cpString`, so the run fails, `refl` included.
/--
info: error: stringsToSmt: these declarations hold, or read, a value of a string type other than SMT-LIB's that the phase cannot translate: B
-/
#guard_msgs in
#eval run abstractInstPgm

private def datatypeInstPgm : StrataDDM.Program :=
#strata
program Core;
datatype Opt (a : Type) { Nothing(), Just(v : a) };
procedure O(x : Opt cpString)
{
  check [either]: Opt..isJust(x) || Opt..isNothing(x);
  check [justOpen]: Opt..isJust(x);
};
#end

-- `either` is decided before the phase, which runs last; `justOpen` reaches it, and `x` is
-- constrained by the membership predicate of `Opt cpString`, so it fails.
/--
info: either: ✅ pass
justOpen: ❌ fail
-/
#guard_msgs in
#eval run datatypeInstPgm

/-! ## Recursive functions and function axioms the encoding cannot cover

A recursive function whose output type is not `eqSafe`, or one of whose parameters has a type
holding a non-SMT string without being a string type, has no translation (`recFuncRefusal?`),
and neither has a function with an axiom with a free variable of such a type (`axiomRefusal?`).
Such a function is declared with no body when its translated signature is first-order and its
axioms translate (`bodilessDecl`), and kept as it is otherwise. The phase is run on the
declarations directly (an axiom of a function has no surface syntax). -/

/-- The metadata of the expressions built here. -/
private def tm : ExprSourceLoc := ExprSourceLoc.synthesized "test"

private def cpTy : LMonoTy := .tcons "cpString" []
private def u8Ty : LMonoTy := .tcons "u8String" []

/-- A bodiless recursive function `f` of `n : int` to `out`, declared alone (`isRecursive`). -/
private def recOut (out : LMonoTy) : Core.Decl :=
  .func { name := ⟨"f", ()⟩, isRecursive := true, inputs := [(⟨"n", ()⟩, .int)], output := out }
    #[]

/-- The datatype `Box a` with one field of type `a`. -/
private def boxPgm : StrataDDM.Program :=
#strata
program Core;
datatype Box (a : Type) { MkBox(v : a) };
#end

/--
info: kept
-/
#guard_msgs in
#eval IO.println (keptOrTranslated { decls := [recOut (.arrow cpTy .int)] })

/--
info: kept
-/
#guard_msgs in
#eval IO.println (keptOrTranslated { decls := [recOut (.arrow .int (.arrow u8Ty .bool))] })

-- The arrow is a field of the datatype instance the function returns.
/--
info: kept
-/
#guard_msgs in
#eval IO.println (keptOrTranslated
  { decls := (parse boxPgm).decls ++ [recOut (.tcons "Box" [.arrow cpTy .int])] })

-- A member of a recursive block, with a parameter of type `Sequence cpString`: declared with no
-- body, at the first-order signature `Sequence smtString -> int -> int`.
/--
info: translated
-/
#guard_msgs in
#eval IO.println (keptOrTranslated { decls := [.recFuncBlock
  [{ name := ⟨"g", ()⟩, isRecursive := true,
     inputs := [(⟨"s", ()⟩, .tcons "Sequence" [cpTy]), (⟨"n", ()⟩, .int)], output := .int,
     body := some (.read tm ⟨"n", ()⟩ (some .int)) }] #[]] })

/-- `m == m`, `m : Map int u8String` free. -/
private def mapAx : Core.Expression.Expr :=
  .eq tm (.read tm ⟨"m", ()⟩ (some (.tcons "Map" [.int, u8Ty])))
    (.read tm ⟨"m", ()⟩ (some (.tcons "Map" [.int, u8Ty])))

/--
info: kept
-/
#guard_msgs in
#eval IO.println (keptOrTranslated { decls := [.func
  { name := ⟨"h", ()⟩, inputs := [(⟨"y", ()⟩, u8Ty)], output := .int, axioms := [mapAx] } #[]] })

-- A function with axioms is read by every obligation, used or not: its axioms are assumptions of
-- each, and may constrain other names. So the run fails on the kept `h` though nothing applies
-- it.
/--
info: stringsToSmt: these declarations hold, or read, a value of a string type other than SMT-LIB's that the phase cannot translate: h
-/
#guard_msgs in
#eval IO.println (match Core.StringsToSmt.translateOrFail { decls := [.func
  { name := ⟨"h", ()⟩, inputs := [(⟨"y", ()⟩, u8Ty)], output := .int, axioms := [mapAx] } #[]] } with
  | .ok _ => "translated"
  | .error e => e)

/-! ## What has no exact translation is read through an uninterpreted function -/

-- `cpstr.encode_utf8` and `cpstr.to_int` of a variable have no exact translation: each is read
-- through an uninterpreted function of `s`, in the goal (`utf8`) or in an assumption
-- (`afterAssume`), and every obligation is decided: `utf8` holds of any string the function
-- returns, and `afterAssume` does not read the assumption. The precondition of
-- `cpstr.encode_utf8`, `cpstr.scalar(s)`, is translated (a regex over the pairs) and fails:
-- `s` may hold a surrogate.
private def abstractedPgm : StrataDDM.Program :=
#strata
program Core;
procedure F(s : cpString)
{
  check [utf8]: int.le(0, u8str.len(cpstr.encode_utf8(s)));
  check [decided]: int.le(0, cpstr.len(s));
  assume [h]: cpstr.to_int(s) == 0;
  check [afterAssume]: int.le(0, cpstr.len(s));
};
#end

/--
info: assert_utf8_calls_CpStr.EncodeUtf8_0: ❌ fail
utf8: ✅ pass
decided: ✅ pass
afterAssume: ✅ pass
-/
#guard_msgs in
#eval run abstractedPgm

/-! ## A string literal outside SMT-LIB's alphabet

An unprefixed literal is an SMT-LIB string, so one with a code point at or above U+30000 (here
U+E0001, invisible between `a` and `b` in `"ab"` below) is a parse error, and the program is not
verified. Written as the `cpString` literal it is, the phase translates it: both obligations reach
the solver and are proved. -/

/--
error: U+E0001 is outside the SMT-LIB string alphabet, which stops below 0x30000
-/
#guard_msgs in
private def outsideRefused : StrataDDM.Program :=
#strata
program Core;
procedure O(s : cpString)
{
  check [outside]: str.len("a󠀁b") == 3;
  check [decided]: int.le(0, cpstr.len(s));
};
#end

private def outsideCpPgm : StrataDDM.Program :=
#strata
program Core;
procedure O(s : cpString)
{
  check [outside]: cpstr.len(cp"a\u{e0001}b") == 3;
  check [decided]: int.le(0, cpstr.len(s));
};
#end

/--
info: outside: ✅ pass
decided: ✅ pass
-/
#guard_msgs in
#eval run outsideCpPgm

/-! ## Counterexamples through an uninterpreted function are validated -/

-- `g`'s results get no range constraint, so a counterexample may rest on a value outside the
-- encoding's image: it is demoted to unknown rather than reported as a failure.
private def ufPgm : StrataDDM.Program :=
#strata
program Core;
function g(s : cpString) : cpString;
procedure U(x : cpString)
{
  check [viaUf]: cpstr.len(g(x)) == 0;
};
#end

/-- info: viaUf: ❓ unknown -/
#guard_msgs in
#eval run ufPgm

-- A postcondition is checked as an `assert` is, so its counterexamples are validated too: the
-- same claim over `g()` is `unknown` in the body and in the `ensures`, not refuted by an encoding
-- of `g()` off the image.
private def postPgm : StrataDDM.Program :=
#strata
program Core;
function g() : cpString;
procedure P(x : int, out r : int)
spec { ensures [post]: int.lt(cpstr.to_code(g()), 1114112); }
{
  r := x;
  check [inBody]: int.lt(cpstr.to_code(g()), 1114112);
};
#end

/--
info: inBody: ❓ unknown
post: ❓ unknown
-/
#guard_msgs in
#eval run postPgm

end Strata.Test.StringsToSmt

end
