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
# `stringsToSmt` on datatypes holding non-SMT strings

A datatype with a field holding a non-SMT string, directly or through another datatype, is
translated with each field at its translated type (`MkNamed(name : cpString)` becomes
`MkNamed(name : smtString)`), when equality is decided on the encodings at every field
(`eqDatatypes`): a value's encoding is its constructor applied to its fields' encodings, one to
one. A datatype with a field where it is not (`cpString -> int`) is kept as it is, and the run
fails, naming the declarations kept.

A translated datatype whose fields are string types, types holding no non-SMT string, or such
datatypes gets a membership predicate (`StringsToSmt.In.<name>`), true exactly of the encodings of
source values: a quantifier over it is guarded by the predicate, in an assertion and in an
assumption alike, and a variable of it is constrained by it, as a string variable is by its range
constraint, so a false claim over one does not pass. So do an instance (`Opt cpString`) and a sequence or
map of such types. A type holding a non-SMT string with no predicate (a map keyed by a non-SMT
string, or a value holding one) is read through an uninterpreted function under a quantifier, and
an obligation reading a variable of it reports `unknown` rather than `fail`.
-/

namespace Strata.Test.StringsToSmtDatatypes

open Strata Lambda Strata.Test.StringsToSmtUtil

private def wpOpts : Core.VerifyOptions := { Core.VerifyOptions.quiet with vcgen := .wp }
private def symOpts : Core.VerifyOptions := { Core.VerifyOptions.quiet with vcgen := .symbolic }

/-- The verdicts under `wp` and `symbolic`. -/
private def both (p : StrataDDM.Program) : IO Unit := do
  for (n, o) in [("wp", wpOpts), ("symbolic", symOpts)] do
    for l in ← verdictLines (parse p) o do IO.println s!"{n}: {l}"

/-! ## Fields, constructors, selectors and testers -/

private def namedPgm : StrataDDM.Program :=
#strata
program Core;
datatype Named () { MkNamed(name: cpString), Anon() };
procedure D(n : Named, x : cpString)
{
  check [sel]: Named..name(MkNamed(x)) == x;
  check [selLen]: cpstr.len(Named..name(MkNamed(cpstr.concat(x, cp"é😀")))) ==
    int.add(cpstr.len(x), 2);
  check [eqField]: n == MkNamed(x) ==> cpstr.len(Named..name(n)) == cpstr.len(x);
  check [inj]: MkNamed(x) == MkNamed(cp"a") ==> x == cp"a";
  check [tester]: Named..isMkNamed(n) || Named..isAnon(n);
  check [litNe]: !(MkNamed(cp"a") == MkNamed(cp"b"));
  check [bad]: cpstr.len(Named..name(n)) == 1;
  // False of every value, over no variable of a translated datatype: a real failure.
  check [realBug]: Named..isAnon(MkNamed(x));
};
#end

/--
info: program Core;

datatype StringsToSmt.Dt.Named {
  StringsToSmt.Dt.MkNamed(name : smtString),
  StringsToSmt.Dt.Anon()
};
function StringsToSmt.In.Named (x : StringsToSmt.Dt.Named) : bool {
  StringsToSmt.Dt.Named..isMkNamed(x) && (str.in.re(StringsToSmt.Dt.Named..name(x), re.*(re.concat(re.range("\0", "п"), re.range("𐀀", "𐏿")))) && int.mod(str.len(StringsToSmt.Dt.Named..name(x)), 2) == 0) || StringsToSmt.Dt.Named..isAnon(x)
}
axiom [StringsToSmt.In.Named_other_StringsToSmt.Dt.Anon]: str.in.re(StringsToSmt.Dt.Named..name(StringsToSmt.Dt.Anon), re.*(re.concat(re.range("\0", "п"), re.range("𐀀", "𐏿")))) && int.mod(str.len(StringsToSmt.Dt.Named..name(StringsToSmt.Dt.Anon)), 2) == 0;
procedure D ()
{
  assume [stringsToSmt_range_x@1_0]: str.in.re(x@1, re.*(re.concat(re.range("\0", "п"), re.range("𐀀", "𐏿")))) && int.mod(str.len(x@1), 2) == 0;
  assume [stringsToSmt_range_n@0_1]: StringsToSmt.In.Named(n@0);
  check [assert_sel_calls_Named..name_0]: true;
  check [sel]: true;
  check [assert_selLen_calls_Named..name_0]: true;
  check [selLen]: int.div(str.len(str.concat(x@1, "\0𐃩}𐈀")), 2) == int.add(int.div(str.len(x@1), 2), 2);
  check [assert_eqField_calls_Named..name_0]: true;
  check [eqField]: true;
  check [inj]: true;
  check [tester]: true;
  check [litNe]: true;
  check [assert_bad_calls_Named..name_0]: StringsToSmt.Dt.Named..isMkNamed(n@0);
  check [bad]: int.div(str.len(StringsToSmt.Dt.Named..name(n@0)), 2) == 1;
  check [realBug]: false;
};
-/
#guard_msgs in
#eval showTranslatedDecls namedPgm (fun _ => true)
-- `bad` is false of some source value: `n` is constrained by `Named`'s membership predicate
-- (`StringsToSmt.In.Named`), so its counterexample is one of a source value, and `bad` fails.
/--
info: wp: assert_sel_calls_Named..name_0: ✅ pass
wp: sel: ✅ pass
wp: assert_selLen_calls_Named..name_0: ✅ pass
wp: selLen: ✅ pass
wp: assert_eqField_calls_Named..name_0: ✅ pass
wp: eqField: ✅ pass
wp: inj: ✅ pass
wp: tester: ✅ pass
wp: litNe: ✅ pass
wp: assert_bad_calls_Named..name_0: ❌ fail
wp: bad: ❌ fail
wp: realBug: ❌ fail
symbolic: assert_sel_calls_Named..name_0: ✅ pass
symbolic: sel: ✅ pass
symbolic: assert_selLen_calls_Named..name_0: ✅ pass
symbolic: selLen: ✅ pass
symbolic: assert_eqField_calls_Named..name_0: ✅ pass
symbolic: eqField: ✅ pass
symbolic: inj: ✅ pass
symbolic: tester: ✅ pass
symbolic: litNe: ✅ pass
symbolic: assert_bad_calls_Named..name_0: ❌ fail
symbolic: bad: ❌ fail
symbolic: realBug: ❌ fail
-/
#guard_msgs in
#eval both namedPgm

/-! A failing claim over a variable of a translated datatype fails, with the model the solver
gives, in the encoding and at the translated datatype's names. -/

private def cexPgm : StrataDDM.Program :=
#strata
program Core;
datatype Named () { MkNamed(name: cpString), Anon() };
procedure P(n : Named)
{
  check [isAnon]: Named..isAnon(n);
};
#end

/--
info: Obligation: isAnon
Property: assert
Result: ❌ fail
Model:
(n@0, StringsToSmt.Dt.MkNamed(""))
-/
#guard_msgs in
#eval Core.verify cexPgm (options := { Core.VerifyOptions.quiet with verbose := .models })

/-! ## Nested, recursive and mutual datatypes; other carriers -/

private def nestedPgm : StrataDDM.Program :=
#strata
program Core;
datatype Inner () { MkInner(b: u8String) };
datatype Outer () { MkOuter(i: Inner, tag: int) };
datatype CpList () { Nil(), Cons(hd: cpString, tl: CpList) };
datatype Tree { Leaf(), Node(f: Forest) }
datatype Forest { FNil(), FCons(t: Tree, label: u16String) };
procedure N(o : Outer, l : CpList, y : u8String)
{
  check [nestSel]: Inner..b(Outer..i(MkOuter(MkInner(y), 3))) == y;
  check [nestRange]: int.lt(u8str.len(Inner..b(Outer..i(o))), 0) == false;
  check [consHd]: CpList..hd(Cons(cp"😀", Nil())) == cp"😀";
  check [consLen]: cpstr.len(CpList..hd(Cons(cp"😀", l))) == 1;
  check [mutual]: Forest..label(FCons(Leaf(), u16"\u{d800}")) == u16"\u{d800}";
};
#end

/--
info: program Core;

datatype StringsToSmt.Dt.Inner {
  StringsToSmt.Dt.MkInner(b : smtString)
};
function StringsToSmt.In.Inner (x : StringsToSmt.Dt.Inner) : bool {
  StringsToSmt.Dt.Inner..isMkInner(x) && str.in.re(StringsToSmt.Dt.Inner..b(x), re.*(re.range("\0", "ÿ")))
}
datatype StringsToSmt.Dt.Outer {
  StringsToSmt.Dt.MkOuter(i : StringsToSmt.Dt.Inner, tag : int)
};
function StringsToSmt.In.Outer (x : StringsToSmt.Dt.Outer) : bool {
  StringsToSmt.Dt.Outer..isMkOuter(x) && StringsToSmt.In.Inner(StringsToSmt.Dt.Outer..i(x))
}
datatype StringsToSmt.Dt.CpList {
  StringsToSmt.Dt.Nil(),
  StringsToSmt.Dt.Cons(hd : smtString, tl : StringsToSmt.Dt.CpList)
};
function StringsToSmt.In.CpList (x : StringsToSmt.Dt.CpList) : bool;
axiom [StringsToSmt.In.CpList_StringsToSmt.Dt.Nil]: StringsToSmt.In.CpList(StringsToSmt.Dt.Nil) == true;
axiom [StringsToSmt.In.CpList_StringsToSmt.Dt.Cons]: forall __q0 : smtString :: forall __q1 : StringsToSmt.Dt.CpList ::  { StringsToSmt.In.CpList(StringsToSmt.Dt.Cons(__q0, __q1)) }
  StringsToSmt.In.CpList(StringsToSmt.Dt.Cons(__q0, __q1)) == (str.in.re(__q0, re.*(re.concat(re.range("\0", "п"), re.range("𐀀", "𐏿")))) && int.mod(str.len(__q0), 2) == 0 && StringsToSmt.In.CpList(__q1));
axiom [StringsToSmt.In.CpList_other_StringsToSmt.Dt.Nil]: str.in.re(StringsToSmt.Dt.CpList..hd(StringsToSmt.Dt.Nil), re.*(re.concat(re.range("\0", "п"), re.range("𐀀", "𐏿")))) && int.mod(str.len(StringsToSmt.Dt.CpList..hd(StringsToSmt.Dt.Nil)), 2) == 0 && StringsToSmt.In.CpList(StringsToSmt.Dt.CpList..tl(StringsToSmt.Dt.Nil));
datatype StringsToSmt.Dt.Tree {
  StringsToSmt.Dt.Leaf(),
  StringsToSmt.Dt.Node(f : StringsToSmt.Dt.Forest)
}
datatype StringsToSmt.Dt.Forest {
  StringsToSmt.Dt.FNil(),
  StringsToSmt.Dt.FCons(t : StringsToSmt.Dt.Tree, label : smtString)
};
function StringsToSmt.In.Tree (x : StringsToSmt.Dt.Tree) : bool;
function StringsToSmt.In.Forest (x : StringsToSmt.Dt.Forest) : bool;
axiom [StringsToSmt.In.Tree_StringsToSmt.Dt.Leaf]: StringsToSmt.In.Tree(StringsToSmt.Dt.Leaf) == true;
axiom [StringsToSmt.In.Tree_StringsToSmt.Dt.Node]: forall __q0 : StringsToSmt.Dt.Forest ::  { StringsToSmt.In.Tree(StringsToSmt.Dt.Node(__q0)) }
  StringsToSmt.In.Tree(StringsToSmt.Dt.Node(__q0)) == StringsToSmt.In.Forest(__q0);
axiom [StringsToSmt.In.Tree_other_StringsToSmt.Dt.Leaf]: StringsToSmt.In.Forest(StringsToSmt.Dt.Tree..f(StringsToSmt.Dt.Leaf));
axiom [StringsToSmt.In.Forest_StringsToSmt.Dt.FNil]: StringsToSmt.In.Forest(StringsToSmt.Dt.FNil) == true;
axiom [StringsToSmt.In.Forest_StringsToSmt.Dt.FCons]: forall __q0 : StringsToSmt.Dt.Tree :: forall __q1 : smtString ::  { StringsToSmt.In.Forest(StringsToSmt.Dt.FCons(__q0, __q1)) }
  StringsToSmt.In.Forest(StringsToSmt.Dt.FCons(__q0, __q1)) == (StringsToSmt.In.Tree(__q0) && str.in.re(__q1, re.*(re.range("\0", "\u{ffff}"))));
axiom [StringsToSmt.In.Forest_other_StringsToSmt.Dt.FNil]: StringsToSmt.In.Tree(StringsToSmt.Dt.Forest..t(StringsToSmt.Dt.FNil)) && str.in.re(StringsToSmt.Dt.Forest..label(StringsToSmt.Dt.FNil), re.*(re.range("\0", "\u{ffff}")));
procedure N ()
{
  assume [stringsToSmt_range_o@0_0]: StringsToSmt.In.Outer(o@0);
  check [nestSel]: true;
  check [nestRange]: int.lt(str.len(StringsToSmt.Dt.Inner..b(StringsToSmt.Dt.Outer..i(o@0))), 0) == false;
  check [assert_consHd_calls_CpList..hd_0]: true;
  check [consHd]: true;
  check [assert_consLen_calls_CpList..hd_0]: true;
  check [consLen]: true;
  check [assert_mutual_calls_Forest..label_0]: true;
  check [mutual]: true;
};
-/
#guard_msgs in
#eval showTranslatedDecls nestedPgm (fun _ => true)
/--
info: wp: nestSel: ✅ pass
wp: nestRange: ✅ pass
wp: assert_consHd_calls_CpList..hd_0: ✅ pass
wp: consHd: ✅ pass
wp: assert_consLen_calls_CpList..hd_0: ✅ pass
wp: consLen: ✅ pass
wp: assert_mutual_calls_Forest..label_0: ✅ pass
wp: mutual: ✅ pass
symbolic: nestSel: ✅ pass
symbolic: nestRange: ✅ pass
symbolic: assert_consHd_calls_CpList..hd_0: ✅ pass
symbolic: consHd: ✅ pass
symbolic: assert_consLen_calls_CpList..hd_0: ✅ pass
symbolic: consLen: ✅ pass
symbolic: assert_mutual_calls_Forest..label_0: ✅ pass
symbolic: mutual: ✅ pass
-/
#guard_msgs in
#eval both nestedPgm

/-! ## Containers of datatypes -/

private def containersPgm : StrataDDM.Program :=
#strata
program Core;
datatype Named () { MkNamed(name: cpString) };
procedure C(t : Sequence Named, m : Map int Named, x : cpString)
{
  var s : Sequence Named;
  s := Sequence.build(Sequence.empty<Named>(), MkNamed(cp"a"));
  check [seqLen]: t == s ==> Sequence.length(t) == 1;
  check [seqSel]: t == s ==> cpstr.len(Named..name(Sequence.select!(t, 0))) == 1;
  check [seqBad]: t == s ==> Sequence.length(t) == 2;
  check [mapUpd]: Named..name(m[1 := MkNamed(x)][1]) == x;
};
procedure K(m : Map Named int, m2 : Map Named int)
{
  check [mapKey]: m == m2 ==> m[MkNamed(cp"a")] == m2[MkNamed(cp"a")];
};
#end

-- A map keyed by a datatype holding a non-SMT string is written at the translated key type, its
-- equality read on the keys `Named`'s membership predicate admits: `mapKey` passes.
-- A folded literal of `Sequence Named` is written as the applications that build it, with the
-- program's copies at `Sequence Named` (`expandCarrierLits`), so `seqLen` and `seqSel` pass.
/--
info: wp: seqLen: ✅ pass
wp: seqSel: ✅ pass
wp: seqBad: ❓ unknown
wp: mapUpd: ✅ pass
wp: mapKey: ✅ pass
symbolic: seqLen: ✅ pass
symbolic: seqSel: ✅ pass
symbolic: seqBad: ❓ unknown
symbolic: mapUpd: ✅ pass
symbolic: mapKey: ✅ pass
-/
#guard_msgs in
#eval both containersPgm

/-! ## Quantifiers, axioms and functions over such a datatype -/

private def quantPgm : StrataDDM.Program :=
#strata
program Core;
datatype Named () { MkNamed(name: cpString) };
function f(n : Named) : int { cpstr.len(Named..name(n)) }
procedure Q(n : Named)
{
  check [allGoal]: forall k : Named :: int.le(0, cpstr.len(Named..name(k)));
  check [fn]: f(MkNamed(cp"ab")) == 2;
  // True of every source value; false, once translated, of a name of two characters that are no
  // pair (its `to_code` is negative), which no source value encodes. Were the quantifier
  // translated, the assumption would rule those values out and prove `false`.
  assume [allAssume]: forall k : Named ::
    cpstr.len(Named..name(k)) != 1 || int.le(0, cpstr.to_code(Named..name(k)));
  check [afterAssume]: false;
};
#end

-- Each quantifier over `Named` is guarded by its membership predicate: `allGoal` is proved, and
-- `allAssume`, guarded, holds of every encoding, so `afterAssume` does not pass.
/--
info: wp: allGoal: ✅ pass
wp: fn: ✅ pass
wp: afterAssume: ❓ unknown
symbolic: allGoal: ✅ pass
symbolic: fn: ✅ pass
symbolic: afterAssume: ❓ unknown
-/
#guard_msgs in
#eval both quantPgm

/-! ## Datatypes the phase still refuses -/

private def refusedPgm : StrataDDM.Program :=
#strata
program Core;
datatype Fn () { MkFn(g: cpString -> int) };
type T (a : Type);
datatype FnOf (a : Type) { MkFnOf(h: a -> int) };
procedure R(f : Fn, g : Fn, x : T cpString, y : T cpString, p : FnOf cpString)
{
  check [fnField]: f == g ==> Fn..g(f) == Fn..g(g);
  check [abstractInst]: x == y;
  check [fnParam]: FnOf..isMkFnOf(p);
};
#end

-- `Fn` has a field at which equality is not decided on the encodings, so it is kept as it is,
-- and the run fails (a run fails on the first such program, and names every declaration kept).
-- An abstract type constructor applied to a non-SMT string (`T cpString`) is refused: nothing
-- relates its values to their encodings, and `T cpString` and `T smtString` must stay apart.
-- `FnOf cpString` puts its parameter in a function's argument, where the encoding fixes a
-- function on the image only, so its instances are refused too.
-- (`fnParam` is decided under `wp` before the phase, which runs last: `FnOf` has one constructor.)
/--
info: wp: error: stringsToSmt: these declarations hold, or read, a value of a string type other than SMT-LIB's that the phase cannot translate: Fn; R
symbolic: error: stringsToSmt: these declarations hold, or read, a value of a string type other than SMT-LIB's that the phase cannot translate: Fn; R
-/
#guard_msgs in
#eval both refusedPgm

/-! ## Instances of datatypes with type parameters

An instance of a datatype with type parameters at a type holding a non-SMT string
(`Opt cpString`, `Opt Box`) is written at the translated arguments (`Opt smtString`,
`Opt StringsToSmt.Dt.Box`): the datatype's values are its constructors applied to their fields,
so the encoding of a value is a function of the encodings of the arguments, one to one. A
quantified assumption over such an instance, true of every source value but false of a target
value that encodes none, is read through an uninterpreted function, so `assert false` after it
does not pass. -/

private def instPgm : StrataDDM.Program :=
#strata
program Core;
datatype Box () { MkBox(v: cpString) };
datatype Opt (a : Type) { None(), Some(x : a) };
procedure I(o : Opt cpString, q : Opt cpString, x : cpString)
{
  check [instSel]: Opt..x(Some(x)) == x;
  check [instLen]: cpstr.len(Opt..x(Some(cpstr.concat(x, cp"é")))) == int.add(cpstr.len(x), 1);
  check [instEq]: o == q ==> (Opt..isSome(o) ==> cpstr.len(Opt..x(o)) == cpstr.len(Opt..x(q)));
  check [instTester]: Opt..isSome(o) || Opt..isNone(o);
  check [instBad]: Opt..isSome(o);
};
procedure K(o : Opt Box)
{
  assume [allOpt]: forall p : Opt Box :: Opt..isNone(p) ||
    cpstr.len(Box..v(Opt..x(p))) != 1 || int.le(0, cpstr.to_code(Box..v(Opt..x(p))));
  check [afterAllOpt]: false;
};
procedure T(b : Box)
{
  check [translated]: cpstr.len(Box..v(MkBox(cp"ab"))) == 2;
};
#end

/--
info: wp: assert_instSel_calls_Opt..x_0: ✅ pass
wp: instSel: ✅ pass
wp: assert_instLen_calls_Opt..x_0: ✅ pass
wp: instLen: ✅ pass
wp: assert_instEq_calls_Opt..x_0: ✅ pass
wp: assert_instEq_calls_Opt..x_1: ✅ pass
wp: instEq: ✅ pass
wp: instTester: ✅ pass
wp: instBad: ❌ fail
wp: assume_allOpt_calls_Opt..x_0: ✅ pass
wp: assume_allOpt_calls_Opt..x_1: ✅ pass
wp: afterAllOpt: ❓ unknown
wp: translated: ✅ pass
symbolic: assert_instSel_calls_Opt..x_0: ✅ pass
symbolic: instSel: ✅ pass
symbolic: assert_instLen_calls_Opt..x_0: ✅ pass
symbolic: instLen: ✅ pass
symbolic: assert_instEq_calls_Opt..x_0: ✅ pass
symbolic: assert_instEq_calls_Opt..x_1: ✅ pass
symbolic: instEq: ✅ pass
symbolic: instTester: ✅ pass
symbolic: instBad: ❌ fail
symbolic: assume_allOpt_calls_Opt..x_0: ✅ pass
symbolic: assume_allOpt_calls_Opt..x_1: ✅ pass
symbolic: afterAllOpt: ❓ unknown
symbolic: translated: ✅ pass
-/
#guard_msgs in
#eval both instPgm

/-! Two source instances with one translation (`Opt cpString` and `Opt smtString`, both written
`Opt smtString`) would share `Opt`'s selectors (`mergedInstPgm` below), so the run fails. The
claims `merged`, `lens` and `lensLit`, about copies of `g` and of `Sequence.length` at the two
instances, get no verdict. -/

private def twoInstPgm : StrataDDM.Program :=
#strata
program Core;
datatype Opt (a : Type) { None(), Some(x : a) };
function g<a> (o : Opt a) : int;
procedure M(s : Sequence (Opt cpString), t : Sequence (Opt smtString))
{
  check [merged]: g(Some(cp"a")) == g(Some("\0𐁡"));
  check [lens]: Sequence.length(s) == Sequence.length(t);
};
procedure L(s : Sequence (Opt cpString), t : Sequence (Opt smtString))
{
  var u : Sequence (Opt cpString);
  var w : Sequence (Opt smtString);
  u := Sequence.build(Sequence.empty<Opt cpString>(), Some(cp"a"));
  w := Sequence.build(Sequence.empty<Opt smtString>(), Some("a"));
  check [lensLit]: s == u && t == w ==> Sequence.length(s) == Sequence.length(t);
};
#end

/--
info: wp: error: stringsToSmt: these declarations hold, or read, a value of a string type other than SMT-LIB's that the phase cannot translate: $__mono#g#cpString; M; L
symbolic: error: stringsToSmt: these declarations hold, or read, a value of a string type other than SMT-LIB's that the phase cannot translate: $__mono#g#cpString; M
-/
#guard_msgs in
#eval both twoInstPgm

/-! ## Values of a datatype the phase keeps

A value of a datatype that holds a non-SMT string but is kept as it is (`Fn`, whose field
`cpString -> int` is one at which equality is not decided on the encodings) has no translation,
so what holds it is kept as it is too; a value of a translated datatype (`Named`) is written at
the translated names. -/

private def keptAndTranslated : List (Lambda.LDatatype Unit) :=
  (parse #strata
    program Core;
    datatype Named () { MkNamed(name: cpString) };
    datatype Fn () { MkFn(g: cpString -> int), NoFn() };
    #end).decls.flatMap fun
    | .type (.data block) _ => block
    | _ => []

private def dtCtx : Core.StringsToSmt.Ctx :=
  Core.StringsToSmt.Ctx.ofDatatypes "R" (keptAndTranslated.map ([·]))

-- `Fn` holds a non-SMT string and is not translated; `Named` is.
#guard dtCtx.dt.dts.contains "Fn" && !dtCtx.dt.eqDts.contains "Fn" && dtCtx.dt.eqDts.contains "Named"

private def cpA : LConst := .strConst .codePoints (Strata.Str.StrOf.mk [97] (by decide))

-- `NoFn()` holds no string, but has a sort that holds one: no translation.
#guard (Core.StringsToSmt.trConst? dtCtx.dt (.dataConst "NoFn" [] (.tcons "Fn" []) #[])).isNone

/-- info: some "R.Dt.MkNamed" -/
#guard_msgs in
#eval IO.println (repr ((Core.StringsToSmt.trConst? dtCtx.dt
  (.dataConst "MkNamed" [.strOf .codePoints] (.tcons "Named" []) #[cpA])).map fun
    | .dataConst n _ _ _ => n
    | _ => ""))

/-! A literal of `Sequence (Opt cpString)` beside native literals of `Sequence (Opt smtString)`
uses two instances of `Opt` with one translation, so the run fails (`mergedInstPgm`). -/

private def mixedLitPgm : StrataDDM.Program :=
#strata
program Core;
datatype Opt (a : Type) { None(), Some(x : a) };
procedure X(s : Sequence (Opt cpString), t : Sequence (Opt smtString))
{
  var u : Sequence (Opt cpString);
  var w : Sequence (Opt smtString);
  u := Sequence.build(Sequence.empty<Opt cpString>(), Some(cp"a"));
  w := Sequence.build(Sequence.empty<Opt smtString>(), Some("\u{0}\u{10061}"));
  check [nativeLen]: t == w ==> Sequence.length(t) == 1;
  check [cpLen]: s == u ==> Sequence.length(s) == 1;
  check [mixed]: s == u && t == w ==> Sequence.length(s) == Sequence.length(t);
};
#end

/--
info: wp: error: stringsToSmt: these declarations hold, or read, a value of a string type other than SMT-LIB's that the phase cannot translate: X
symbolic: error: stringsToSmt: these declarations hold, or read, a value of a string type other than SMT-LIB's that the phase cannot translate: X
-/
#guard_msgs in
#eval both mixedLitPgm

/-! A variable of a container of a translated datatype (`Sequence Named`) has no membership
predicate: its elements are not constrained to be encodings, so a claim that only an element
encoding no source value falsifies (a name of length 1 whose code is negative) does not fail,
and reads unknown. A variable of an instance with a predicate (`Opt Named`, whose predicate reads
`Named`'s at the payload) is constrained: a false claim over it does not pass, and fails when the
solver decides it. -/

private def containerCexPgm : StrataDDM.Program :=
#strata
program Core;
datatype Named () { MkNamed(name: cpString), Anon() };
datatype Opt (a : Type) { None(), Some(x : a) };
procedure S(s : Sequence Named, o : Opt Named)
{
  check [seqElem]: int.lt(0, Sequence.length(s)) ==>
    (Named..isMkNamed(Sequence.select!(s, 0)) ==>
      (cpstr.len(Named..name(Sequence.select!(s, 0))) != 1 ||
        int.le(0, cpstr.to_code(Named..name(Sequence.select!(s, 0))))));
  check [optPayload]: Opt..isSome(o) ==>
    (Named..isMkNamed(Opt..x(o)) ==> cpstr.len(Named..name(Opt..x(o))) != 1);
};
#end

/--
info: wp: assert_seqElem_calls_Named..name_0: ✅ pass
wp: assert_seqElem_calls_Named..name_1: ✅ pass
wp: seqElem: ❓ unknown
wp: assert_optPayload_calls_Opt..x_0: ✅ pass
wp: assert_optPayload_calls_Opt..x_1: ✅ pass
wp: assert_optPayload_calls_Named..name_2: ✅ pass
wp: optPayload: ❓ unknown
symbolic: assert_seqElem_calls_Named..name_0: ✅ pass
symbolic: assert_seqElem_calls_Named..name_1: ✅ pass
symbolic: seqElem: ✅ pass
symbolic: assert_optPayload_calls_Opt..x_0: ✅ pass
symbolic: assert_optPayload_calls_Opt..x_1: ✅ pass
symbolic: assert_optPayload_calls_Named..name_2: ✅ pass
symbolic: optPayload: ❓ unknown
-/
#guard_msgs in
#eval both containerCexPgm

/-! ## Maps keyed by a non-SMT string

A map keyed by a type with a range constraint or a membership predicate (`Map cpString int`,
`Map Named int`) is written at the translated key type, and its equality is read on the encodings
of the keys: `m1 == m2` becomes `forall k :: C(k) ==> m1[k] == m2[k]`, `C` the key type's
constraint. A map's entries at keys that encode no source key are arbitrary, so a variable of such
a map stays unconstrained, and a failing claim over one reads unknown. -/

private def mapKeyPgm : StrataDDM.Program :=
#strata
program Core;
datatype Named () { MkNamed(name: cpString) };
procedure M(m : Map cpString int, n : Map cpString int, x : cpString, q : Map Named int)
{
  check [upd]: m[x := 3][x] == 3;
  check [updOther]: x != cp"a" ==> m[x := 3][cp"a"] == m[cp"a"];
  check [extEq]: m == n ==> m[x] == n[x];
  check [updEq]: m[x := m[x]] == m;
  check [namedKey]: q[MkNamed(x) := 1][MkNamed(x)] == 1;
  check [mapBad]: m[x] == 0;
};
#end

/--
info: wp: upd: ✅ pass
wp: updOther: ✅ pass
wp: extEq: ✅ pass
wp: updEq: ✅ pass
wp: namedKey: ✅ pass
wp: mapBad: ❓ unknown
symbolic: upd: ✅ pass
symbolic: updOther: ✅ pass
symbolic: extEq: ✅ pass
symbolic: updEq: ✅ pass
symbolic: namedKey: ✅ pass
symbolic: mapBad: ❓ unknown
-/
#guard_msgs in
#eval both mapKeyPgm

-- A value holding a map keyed by a non-SMT string has no membership predicate either, so a
-- solver model may differ from every source one only at the keys off the image. `seqMapEq` holds
-- in the source (the sequences have one element each, and those agree at every key): its
-- counterexamples, which can differ only there, are not reported.
private def mapInsidePgm : StrataDDM.Program :=
#strata
program Core;
procedure S(s : Sequence (Map cpString int), t : Sequence (Map cpString int))
{
  assume [len]: Sequence.length(s) == 1 && Sequence.length(t) == 1;
  assume [agree]: forall k : cpString :: Sequence.select(s, 0)[k] == Sequence.select(t, 0)[k];
  check [seqMapEq]: s == t;
};
#end

/--
info: wp: assume_agree_calls_Sequence.select_0: ✅ pass
wp: assume_agree_calls_Sequence.select_1: ✅ pass
wp: seqMapEq: ❓ unknown
symbolic: assume_agree_calls_Sequence.select_0: ✅ pass
symbolic: assume_agree_calls_Sequence.select_1: ✅ pass
symbolic: seqMapEq: ❓ unknown
-/
#guard_msgs in
#eval both mapInsidePgm

-- A datatype with a field of such a map is not translated (its equality is not decided on the
-- encodings): the run fails.
private def mapFieldPgm : StrataDDM.Program :=
#strata
program Core;
datatype Tbl () { MkTbl(m : Map cpString int) };
procedure T(a : Tbl, b : Tbl)
{
  assume [agree]: forall k : cpString :: Tbl..m(a)[k] == Tbl..m(b)[k];
  check [tblEq]: a == b;
};
#end

/--
info: wp: error: stringsToSmt: these declarations hold, or read, a value of a string type other than SMT-LIB's that the phase cannot translate: Tbl; T
symbolic: error: stringsToSmt: these declarations hold, or read, a value of a string type other than SMT-LIB's that the phase cannot translate: Tbl; T
-/
#guard_msgs in
#eval both mapFieldPgm

-- A mutual block whose member `Tag` holds no non-SMT string but sits beside a translated one
-- (`Rec` refers to `Tag`): `Rec` is declared under its new name, and `Tag` keeps its own, in a
-- block of its own, so a map keyed by it keeps its key type, and a false claim over `Tag` values
-- fails with a model (`tagBad`). An instance datatype beside a translated one (`O`, beside `A`)
-- keeps its name too, so the membership predicate of `O cpString` reads its own functions.
private def mixedBlockPgm : StrataDDM.Program :=
#strata
program Core;
datatype Rec { MkRec(name : cpString, tag : Tag) }
datatype Tag { T1(), T2() };
procedure M(m : Map Tag int, r : Rec)
{
  check [keyed]: m[T1() := 3][T1()] == 3;
  check [field]: Rec..tag(MkRec(cp"a", T2())) == T2();
};
procedure B(t : Tag, u : Tag)
{
  check [tagBad]: t == u;
};
#end

private def instSiblingPgm : StrataDDM.Program :=
#strata
program Core;
datatype A (a : Type) { MkA(s : cpString, v : a) }
datatype O (a : Type) { N(), S(x : a) };
procedure P(o : O cpString, y : cpString)
{
  check [sel]: O..x(S(y)) == y;
  check [bad]: O..isS(o);
  check [vac]: false;
};
#end

/--
info: wp: assert_sel_calls_O..x_0: ✅ pass
wp: sel: ✅ pass
wp: bad: ❌ fail
wp: vac: ❌ fail
symbolic: assert_sel_calls_O..x_0: ✅ pass
symbolic: sel: ✅ pass
symbolic: bad: ❌ fail
symbolic: vac: ❌ fail
-/
#guard_msgs in
#eval both instSiblingPgm

/--
info: wp: keyed: ✅ pass
wp: field: ✅ pass
wp: tagBad: ❌ fail
symbolic: keyed: ✅ pass
symbolic: field: ✅ pass
symbolic: tagBad: ❌ fail
-/
#guard_msgs in
#eval both mixedBlockPgm

/-! ## A declaration no obligation reads

A declaration the phase cannot translate fails the run only when an obligation may read it: a
root (a procedure, lemma, axiom or `distinct`), or a function or type a root applies or writes,
transitively. One that none reads is dropped, which removes no assumption of any goal:
`unusedPgm`'s `intOnly` and `strOnly` get their verdicts. `Fn` mentioned in an axiom (`axiomPgm`)
or in a procedure (`usedPgm`) is read, so the run fails. -/

private def unusedPgm : StrataDDM.Program :=
#strata
program Core;
datatype Fn () { MkFn(g: cpString -> int) };
procedure P(x : int)
{
  check [intOnly]: int.add(x, 0) == x;
};
procedure Q(y : cpString)
{
  check [strOnly]: cpstr.len(y) == cpstr.len(y);
};
#end

/--
info: wp: intOnly: ✅ pass
wp: strOnly: ✅ pass
symbolic: intOnly: ✅ pass
symbolic: strOnly: ✅ pass
-/
#guard_msgs in
#eval both unusedPgm

-- A declaration no obligation reads that refers to a dropped one is dropped too (`W` holds an
-- `Fn`, `gg` takes one), so the output declares every name it uses.
private def unusedChainPgm : StrataDDM.Program :=
#strata
program Core;
datatype Fn () { MkFn(g: cpString -> int) };
datatype W () { MkW(f: Fn) };
function gg(f : Fn) : int;
procedure P(x : int)
{
  check [intOnly]: int.add(x, 0) == x;
};
#end

/-- info: program Core; -/
#guard_msgs in
#eval showTranslatedDecls unusedChainPgm fun
  | .type .. | .func .. => true
  | _ => false

/--
info: wp: intOnly: ✅ pass
symbolic: intOnly: ✅ pass
-/
#guard_msgs in
#eval both unusedChainPgm

private def axiomPgm : StrataDDM.Program :=
#strata
program Core;
datatype Fn () { MkFn(g: cpString -> int) };
axiom [fnAx]: forall f : Fn :: Fn..g(f) == Fn..g(f);
procedure P(x : int)
{
  check [intOnly]: int.add(x, 0) == x;
};
#end

/--
info: wp: error: stringsToSmt: these declarations hold, or read, a value of a string type other than SMT-LIB's that the phase cannot translate: Fn; fnAx
symbolic: error: stringsToSmt: these declarations hold, or read, a value of a string type other than SMT-LIB's that the phase cannot translate: Fn; P
-/
#guard_msgs in
#eval both axiomPgm

private def usedPgm : StrataDDM.Program :=
#strata
program Core;
datatype Fn () { MkFn(g: cpString -> int) };
procedure P(x : int, f : Fn, g : Fn)
{
  check [intOnly]: int.add(x, 0) == x;
  check [fnNe]: !(f == g);
};
#end

/--
info: wp: error: stringsToSmt: these declarations hold, or read, a value of a string type other than SMT-LIB's that the phase cannot translate: Fn
symbolic: error: stringsToSmt: these declarations hold, or read, a value of a string type other than SMT-LIB's that the phase cannot translate: Fn
-/
#guard_msgs in
#eval both usedPgm

-- A mutual block with a translated member (`Txt`) and one that holds a non-SMT string but is not
-- translated (`Cb`, a `cpString -> int` field) is kept as it is whole: `Txt` is not translated
-- either. Read, the block fails the run (`mixedUntrPgm`); unread, it is dropped
-- (`mixedUntrUnusedPgm`).
private def mixedUntrPgm : StrataDDM.Program :=
#strata
program Core;
datatype Txt { MkTxt(s : cpString) }
datatype Cb { MkCb(g : cpString -> int) };
procedure P(t : Txt, u : Txt)
{
  check [txtEq]: t == u;
};
#end

/--
info: wp: error: stringsToSmt: these declarations hold, or read, a value of a string type other than SMT-LIB's that the phase cannot translate: Txt, Cb
symbolic: error: stringsToSmt: these declarations hold, or read, a value of a string type other than SMT-LIB's that the phase cannot translate: Txt, Cb
-/
#guard_msgs in
#eval both mixedUntrPgm

private def mixedUntrUnusedPgm : StrataDDM.Program :=
#strata
program Core;
datatype Txt { MkTxt(s : cpString) }
datatype Cb { MkCb(g : cpString -> int) };
procedure P(x : int)
{
  check [intOnly]: int.add(x, 0) == x;
};
#end

/--
info: wp: intOnly: ✅ pass
symbolic: intOnly: ✅ pass
-/
#guard_msgs in
#eval both mixedUntrUnusedPgm

-- The context leaves both members of such a block untranslated, so neither is renamed.
#guard
  let blocks := (parse mixedUntrPgm).decls.filterMap fun
    | .type (.data b) _ => some b
    | _ => none
  let C := Core.StringsToSmt.Ctx.ofDatatypes "R" blocks
  !C.dt.eqDts.contains "Txt" && !C.dt.eqDts.contains "Cb" && C.dt.tyRen.isEmpty

/-! ## Two instances with one translation

`Opt cpString` and `Opt smtString` would both be written `Opt smtString`, sharing `Opt`'s
selectors, where in the source `Opt..x!(None())` is an unspecified value at each instance, of
each type, independently. So a datatype used at two such instances has no instance translated,
and the run fails: `w1`, `w5` and the two axioms are false or consistent in the source, and none
passes. -/

private def mergedInstPgm : StrataDDM.Program :=
#strata
program Core;
datatype Opt (a : Type) { None(), Some(x : a) };
procedure H(a : Opt cpString, b : Opt smtString)
{
  check [w1]: (Opt..isNone(a) && Opt..isNone(b) && Opt..x!(a) == cp"q") ==> Opt..x!(b) == "\0𐁱";
};
procedure W(a : Opt u16String, b : Opt smtString)
{
  check [w5]: (Opt..isNone(a) && Opt..isNone(b) && Opt..x!(a) == u16"q") ==> Opt..x!(b) == "q";
};
#end

/--
info: wp: error: stringsToSmt: these declarations hold, or read, a value of a string type other than SMT-LIB's that the phase cannot translate: H; W
symbolic: error: stringsToSmt: these declarations hold, or read, a value of a string type other than SMT-LIB's that the phase cannot translate: H
-/
#guard_msgs in
#eval both mergedInstPgm

private def mergedAxPgm : StrataDDM.Program :=
#strata
program Core;
datatype Opt (a : Type) { None(), Some(x : a) };
axiom [cpNone]: forall o : Opt cpString :: Opt..isNone(o) ==> Opt..x!(o) == cp"";
axiom [smtNone]: forall o : Opt smtString :: Opt..isNone(o) ==> Opt..x!(o) == "z";
procedure P()
{
  check [vac]: false;
};
#end

/--
info: wp: error: stringsToSmt: these declarations hold, or read, a value of a string type other than SMT-LIB's that the phase cannot translate: cpNone
symbolic: error: stringsToSmt: these declarations hold, or read, a value of a string type other than SMT-LIB's that the phase cannot translate: P
-/
#guard_msgs in
#eval both mergedAxPgm

-- Instances whose argument is a map keyed by a container of a non-SMT string clash too: the run
-- fails.
private def mergedMapKeyPgm : StrataDDM.Program :=
#strata
program Core;
datatype Opt (a : Type) { None(), Some(x : a) };
procedure H(a : Opt (Map (Sequence cpString) int), b : Opt (Map (Sequence smtString) int))
{
  check [w]: Opt..isNone(a) ==> Opt..isNone(b);
};
#end

/--
info: wp: error: stringsToSmt: these declarations hold, or read, a value of a string type other than SMT-LIB's that the phase cannot translate: H
symbolic: error: stringsToSmt: these declarations hold, or read, a value of a string type other than SMT-LIB's that the phase cannot translate: H
-/
#guard_msgs in
#eval both mergedMapKeyPgm

-- A clash in a function no obligation reads does not fail the run: no obligation reads `unread`.
private def mergedUnreadPgm : StrataDDM.Program :=
#strata
program Core;
datatype Opt (a : Type) { None(), Some(x : a) };
function unread(a : Opt cpString, b : Opt smtString) : int;
procedure P(o : Opt cpString)
{
  check [sel]: Opt..isSome(Some(cp"a"));
  check [bad]: Opt..isSome(o);
};
#end

/--
info: wp: sel: ✅ pass
wp: bad: ❌ fail
symbolic: sel: ✅ pass
symbolic: bad: ❌ fail
-/
#guard_msgs in
#eval both mergedUnreadPgm

-- A datatype kept as it is (`WrapM`, a field `Map Named int` at which equality is not decided)
-- that names a datatype the phase would translate (`Named`) keeps that one untranslated too, so
-- no kept declaration names a renamed one: the run fails.
private def keptNamesTrPgm : StrataDDM.Program :=
#strata
program Core;
datatype Named () { MkNamed(name: cpString) };
datatype WrapM () { MkWrapM(m: Map Named int) };
procedure P(w : WrapM, v : WrapM, n : Named)
{
  check [isMk]: w == v ==> Named..isMkNamed(n);
};
#end

/--
info: wp: isMk: ✅ pass
symbolic: error: stringsToSmt: these declarations hold, or read, a value of a string type other than SMT-LIB's that the phase cannot translate: Named
-/
#guard_msgs in
#eval both keptNamesTrPgm

-- A selector applied to a value of another constructor is a source value of its field's type:
-- `E..s(x)` with `x` a `B8()` is some `u8String`, so `exT8` holds, and must not fail.
private def wrongCtorPgm : StrataDDM.Program :=
#strata
program Core;
datatype E () { A8(s: u8String), B8() };
procedure P(x : E)
{
  assume [isB]: E..isB8(x);
  check [exT8]: exists t : u8String :: t == E..s!(x);
};
#end

/--
info: wp: exT8: ✅ pass
symbolic: exT8: ✅ pass
-/
#guard_msgs in
#eval both wrongCtorPgm

-- Existentials over values built from nullary constructors pass: the constraints on the other
-- constructors' selectors are axioms of their own, so the predicates stay least fixpoints.
private def exNullaryPgm : StrataDDM.Program :=
#strata
program Core;
datatype CpList () { Nil(), Cons(hd: cpString, tl: CpList) };
datatype Named () { MkNamed(name: cpString), Anon() };
datatype Two () { A(s: cpString), B(t: cpString) };
datatype Opt (a : Type) { None(), Some(x : a) };
procedure P()
{
  check [exNil]: exists l : CpList :: l == Nil();
  check [exAnon]: exists n : Named :: n == Anon();
  check [exA]: exists v : Two :: v == A(cp"a");
  check [exNone]: exists o : Opt cpString :: o == None();
};
#end

/--
info: wp: exNil: ✅ pass
wp: exAnon: ✅ pass
wp: exA: ✅ pass
wp: exNone: ✅ pass
symbolic: exNil: ✅ pass
symbolic: exAnon: ✅ pass
symbolic: exA: ✅ pass
symbolic: exNone: ✅ pass
-/
#guard_msgs in
#eval both exNullaryPgm

-- A kept datatype no obligation reads (`WrapM`) does not keep `Named` untranslated: it is
-- dropped, and `isMk` gets its verdict.
private def keptUnreadPgm : StrataDDM.Program :=
#strata
program Core;
datatype Named () { MkNamed(name: cpString) };
datatype WrapM () { MkWrapM(m: Map Named int) };
procedure P(n : Named)
{
  check [isMk]: Named..isMkNamed(n);
};
#end

/--
info: wp: isMk: ✅ pass
symbolic: isMk: ✅ pass
-/
#guard_msgs in
#eval both keptUnreadPgm

-- The output declares no `WrapM`: it is unread and names the renamed `Named`.
/--
info: program Core;

datatype StringsToSmt.Dt.Named {
  StringsToSmt.Dt.MkNamed(name : smtString)
};
function StringsToSmt.In.Named (x : StringsToSmt.Dt.Named) : bool {
  StringsToSmt.Dt.Named..isMkNamed(x) && (str.in.re(StringsToSmt.Dt.Named..name(x), re.*(re.concat(re.range("\0", "п"), re.range("𐀀", "𐏿")))) && int.mod(str.len(StringsToSmt.Dt.Named..name(x)), 2) == 0)
}
procedure P ()
{
  check [isMk]: true;
};
-/
#guard_msgs in
#eval showTranslatedDecls keptUnreadPgm (fun _ => true)

-- A kept mutual block one of whose members is read (`A`) keeps the datatypes every member names
-- (`Named`, through `B`) untranslated: the block is emitted whole, so the run fails naming them.
-- `A` and `B` do not refer to each other, so `B` is reached only as a member of the block. Both
-- datatypes have two constructors, so that no tester folds to `true` and wp reads them too.
private def keptMutualPgm : StrataDDM.Program :=
#strata
program Core;
datatype Named () { MkNamed(name: cpString), Anon() };
datatype A { MkA(i: int), A0() }
datatype B { MkB(m: Map Named int) };
procedure P(a : A, a2 : A, n : Named)
{
  check [isMk]: a == a2 ==> Named..isMkNamed(n);
};
#end

/--
info: wp: error: stringsToSmt: these declarations hold, or read, a value of a string type other than SMT-LIB's that the phase cannot translate: Named
symbolic: error: stringsToSmt: these declarations hold, or read, a value of a string type other than SMT-LIB's that the phase cannot translate: Named
-/
#guard_msgs in
#eval both keptMutualPgm

-- An instance's selectors are shared by `Opt cpString` and `Opt smtString`, both translated to
-- `Opt smtString`. The constraint on `Opt..x(None())` that the predicate of `Opt cpString` would
-- give holds only for the unread `g`, so it is not stated, and `F_len` and `F` fail.
private def instOtherPgm : StrataDDM.Program :=
#strata
program Core;
datatype Opt (a : Type) { None(), Some(x : a) };
function g() : bool { exists o : Opt cpString :: o == None() }
procedure P(o : Opt smtString)
{
  assume [n]: Opt..isNone(o);
  assume [z]: Opt..x!(o) == "z";
  check [F_len]: str.len(Opt..x!(o)) == 2;
  check [F]: false;
};
#end

/--
info: wp: F_len: ❌ fail
wp: F: ❌ fail
symbolic: F_len: ❌ fail
symbolic: F: ❌ fail
-/
#guard_msgs in
#eval both instOtherPgm

-- A selector applied to a variable known to be of another constructor (`Two..t!(v)` with
-- `Two..isA(v)`) is not constrained: the axioms on the other constructors' selectors trigger only
-- on constructor applications (`wrongCtorAxioms`), so this true existential is not proved. No
-- false claim about such a value passes (`quantAxPgm`).
private def selVarPgm : StrataDDM.Program :=
#strata
program Core;
datatype Two () { A(s: cpString), B(t: cpString) };
procedure P(v : Two)
{
  assume [a]: Two..isA(v);
  check [exT]: exists t : cpString :: t == Two..t!(v);
};
#end

-- `exT` is not proved, under `wp` and `symbolic`. The verdict itself (unknown, or a timeout)
-- depends on the solver and the time limit, so only that `exT` gets a verdict that is not a
-- pass (not a run error or a refusal) is checked, with a
-- short limit; the solver's own progress lines are dropped.
#guard_msgs (drop info) in
#eval do
  for (n, o) in [("wp", { wpOpts with solverTimeout := 2 }),
      ("symbolic", { symOpts with solverTimeout := 2 })] do
    let ls ← verdictLines (parse selVarPgm) o
    unless (match ls with
        | [l] => l.startsWith "exT: " && !l.endsWith "✅ pass"
        | _ => false) do
      throw <| IO.userError s!"{n}: {ls}"

-- The same with instance predicates whose names share a prefix (`Opt W` and `Opt (W_P a)`): the
-- axioms of `Opt (W_P cpString)`, read only by the unread `g`, are not kept on account of the read
-- `Opt W`, so `F` is not proved.
private def instPrefixPgm : StrataDDM.Program :=
#strata
program Core;
datatype Opt (a : Type) { None(), Some(x : a) };
datatype W () { MkW(w: cpString) };
datatype W_P (a : Type) { MkWP(v : a) };
function g() : bool { exists o : Opt (W_P cpString) :: o == None() }
procedure P(o : Opt (W_P smtString), q : Opt W, q2 : Opt W)
{
  assume [n]: Opt..isNone(o);
  assume [z]: W_P..v(Opt..x!(o)) == "z";
  check [F]: q == q2 ==> false;
};
#end

/--
info: wp: F: ❓ unknown
symbolic: F: ❓ unknown
-/
#guard_msgs in
#eval both instPrefixPgm

-- A read instance reads the instances of its fields: `W cpString` reads `Opt cpString` through
-- its predicate, so with a read `Opt smtString` the two clash, and `Opt..x(None())` is not
-- constrained by `Opt cpString`'s axioms; `F` is not proved.
private def instFieldClashPgm : StrataDDM.Program :=
#strata
program Core;
datatype Opt (a : Type) { None(), Some(x : a) };
datatype W (a : Type) { MkW(f : Opt a) };
procedure P(w : W cpString, w2 : W cpString, o : Opt smtString)
{
  assume [n]: Opt..isNone(o);
  assume [z]: Opt..x!(o) == "z";
  check [F]: w == w2 ==> false;
};
#end

/--
info: wp: F: ❓ unknown
symbolic: F: ❓ unknown
-/
#guard_msgs in
#eval both instFieldClashPgm

-- `instOtherPgm` with a constructor that has fields: the axiom on `Two..t` at `A(s)` values of
-- the unread `Two cpString` is not stated, so `F` is not proved.
private def instOtherFieldsPgm : StrataDDM.Program :=
#strata
program Core;
datatype Two (a : Type) { A(s : a), B(t : a) };
function g() : bool { exists v : Two cpString :: v == A(cp"a") }
procedure P(v : Two smtString)
{
  assume [a]: v == A("q");
  assume [z]: Two..t!(v) == "z";
  check [F]: false;
};
#end

/--
info: wp: F: ❌ fail
symbolic: F: ❌ fail
-/
#guard_msgs in
#eval both instOtherFieldsPgm

-- False claims over a datatype one of whose constructors has fields while another's selectors are
-- constrained: its axioms on those selectors (`wrongCtorAxioms`) are quantified, so the solver
-- reports `unknown` where a counterexample exists. None passes.
private def quantAxPgm : StrataDDM.Program :=
#strata
program Core;
datatype Two () { A(s: cpString), B(t: cpString) };
procedure P(x : Two, y : Two)
{
  check [falseEq]: x == y;
  check [falseA]: Two..isA(x);
};
#end

/--
info: wp: falseEq: ❓ unknown
wp: falseA: ❓ unknown
symbolic: falseEq: ❓ unknown
symbolic: falseA: ❓ unknown
-/
#guard_msgs in
#eval both quantAxPgm

-- A function named like a type the translation writes (`string`, which `u8String` becomes) is
-- read only through its name, not through that type: `string()`, unread, keeps no axiom on the
-- selectors `Opt cpString` shares with the read `Opt u8String`, and `F` fails.
private def tyNamedFnPgm : StrataDDM.Program :=
#strata
program Core;
datatype Opt (a : Type) { None(), Some(x : a) };
function string() : bool { exists o : Opt cpString :: Opt..isNone(o) }
procedure P(o : Opt u8String)
{
  assume [n]: Opt..isNone(o);
  assume [z]: Opt..x!(o) == u8"a";
  check [F]: false;
};
#end

/--
info: wp: F: ❌ fail
symbolic: F: ❌ fail
-/
#guard_msgs in
#eval both tyNamedFnPgm

-- The same with `int`, which the range constraints write.
private def intNamedFnPgm : StrataDDM.Program :=
#strata
program Core;
datatype Opt (a : Type) { None(), Some(x : a) };
function int() : bool { exists o : Opt cpString :: Opt..isNone(o) }
procedure P(o : Opt smtString)
{
  assume [q]: forall s : cpString :: s == s;
  assume [n]: Opt..isNone(o);
  assume [z]: Opt..x!(o) == "z";
  check [F]: false;
};
#end

/--
info: wp: F: ❌ fail
symbolic: F: ❌ fail
-/
#guard_msgs in
#eval both intNamedFnPgm

-- The same with `regex`, which the range constraints write too.
private def regexNamedFnPgm : StrataDDM.Program :=
#strata
program Core;
datatype Opt (a : Type) { None(), Some(x : a) };
function regex() : bool { exists o : Opt cpString :: Opt..isNone(o) }
procedure P(o : Opt smtString)
{
  assume [q]: forall s : cpString :: s == s;
  assume [n]: Opt..isNone(o);
  assume [z]: Opt..x!(o) == "z";
  check [F]: false;
};
#end

/--
info: wp: F: ❌ fail
symbolic: F: ❌ fail
-/
#guard_msgs in
#eval both regexNamedFnPgm

end Strata.Test.StringsToSmtDatatypes

end
