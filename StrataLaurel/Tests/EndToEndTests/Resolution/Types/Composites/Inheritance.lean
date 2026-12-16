/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
meta import StrataLaurel.Tests.Util.TestLaurel

open StrataTest.Util
open Strata

#eval testLaurelExecution { skipCoreInterpreter := true, skipLaurelInterpreter := true } <|
#strata
program Laurel;
composite Top {
  var xValue: int
}

composite Left extends Top {}
composite Right extends Top {}
composite Bottom extends Left, Right {}

procedure diamondField(b: Bottom)
  opaque
  modifies b
{
  b#xValue := 1
//  ^^^^^^ error: fields that are inherited multiple times can not be accessed.
};
// current cortex-verify: fails Laurel resolution failed: [fields that are inherited multiple times can not be accessed.]
#end

/-! ## The diamond check reaches every position a field access can occupy

The case above reads the ambiguous field from a statement in a top-level procedure — the
position the check was originally written for. It also has to reach three others, because
the driver walks whole procedures and the walk is total:

* inside an INSTANCE METHOD's body (methods are only lifted to `staticProcedures` later, so
  a driver that looked at `staticProcedures` alone would miss them);
* inside a QUANTIFIER body (a sub-expression, not a statement);
* inside a `requires` CLAUSE (a procedure position that is not the body at all).

Each rejection is paired with a UNIQUELY-inherited twin in the same position. Without the
twins, a check that rejected every inherited access — not just the ambiguous ones — would
look correct here.

The ambiguous halves are rejected — the diamond check fires during Laurel→Core, so there is
no program left to run and they stay verification-only. Of the twins, the instance-method one
below gets an `entry` and runs; the quantifier and `requires` twins do not, because the
position they pin is one no interpreter evaluates (the harness ignores `assume`s, and a
precondition is checked against whatever state a driver would have had to set up itself). -/

-- Ambiguous read inside an instance method's body.
-- Verification-only: the diamond check rejects this program during Laurel→Core, so neither
-- interpreter has anything to run. Its accepting twin below does run.
#eval testLaurelExecution { skipCoreInterpreter := true, skipLaurelInterpreter := true } <|
#strata
program Laurel;
composite Top2<T> { var f: T }
composite L2<T> extends Top2<T> { }
composite R2<T> extends Top2<T> { }
composite D2<T> extends L2<T>, R2<T> {
  procedure getF(self: D2<T>) returns (r: T)
    opaque
    ensures 1 == 1
  {
    r := self#f
//            ^ error: fields that are inherited multiple times can not be accessed.
  };
}
procedure useD2()
  opaque
  modifies *
{
  var d: D2<int> := new D2<int>;
  check 1 == 1
};
// current cortex-verify: fails Laurel resolution failed: [fields that are inherited multiple times can not be accessed.]
#end

-- Twin: the same read, but `f` is inherited through ONE path, so it must be accepted.
#eval testLaurelExecution {} <|
#strata
program Laurel;
composite Top3<T> { var f: T }
composite Mid3<T> extends Top3<T> { }
composite D3<T> extends Mid3<T> {
  procedure getF(self: D3<T>) returns (r: T)
    opaque
    ensures 1 == 1
  {
    r := self#f
  };
}
procedure useD3()
  entry
  opaque
  modifies *
{
  var d: D3<int> := new D3<int>;
  check 1 == 1
};
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite allocation, Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite types, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites]
// current cortex-interpret: fails Laurel to Cortex translation failed: [Cortex does not support generic composite types, Cortex does not support generic composite allocation]
#end

-- Ambiguous read inside a QUANTIFIER body: a sub-expression position, reached because the
-- check traverses with `mapStmtExprM` rather than matching statement forms.
-- Verification-only: the program is rejected during Laurel→Core.
#eval testLaurelExecution { skipCoreInterpreter := true, skipLaurelInterpreter := true } <|
#strata
program Laurel;
composite Top4 { var f: int }
composite L4 extends Top4 { }
composite R4 extends Top4 { }
composite D4 extends L4, R4 { }
procedure quantifiedDiamondRead(d: D4)
  opaque
{
  assume forall(i: int) => d#f >= 0;
//                           ^ error: fields that are inherited multiple times can not be accessed.
  check 1 == 1
};
// current cortex-verify: fails Laurel resolution failed: [fields that are inherited multiple times can not be accessed.]
#end

-- Twin: uniquely inherited, same quantifier position.
-- Verification-only even though this twin is ACCEPTED: the read it pins sits inside a
-- quantifier under an `assume`, and the interpreter paths evaluate neither (the harness ignores
-- assumes, and a quantifier is not evaluated at all), so a driver would execute
-- nothing of the position under test.
#eval testLaurelExecution { skipCoreInterpreter := true, skipLaurelInterpreter := true } <|
#strata
program Laurel;
composite Top5 { var f: int }
composite Mid5 extends Top5 { }
composite D5 extends Mid5 { }
procedure quantifiedUniqueRead(d: D5)
  opaque
{
  assume forall(i: int) => d#f >= 0;
  check 1 == 1
};
#end

-- Ambiguous read in a `requires` clause: a procedure position outside the body entirely.
-- Verification-only: the program is rejected during Laurel→Core.
#eval testLaurelExecution { skipCoreInterpreter := true, skipLaurelInterpreter := true } <|
#strata
program Laurel;
composite Top6 { var f: int }
composite L6 extends Top6 { }
composite R6 extends Top6 { }
composite D6 extends L6, R6 { }
procedure preconditionDiamondRead(d: D6)
  requires d#f >= 0
//           ^ error: fields that are inherited multiple times can not be accessed.
  opaque
  ensures 1 == 1
{ };
// current cortex-verify: fails Laurel resolution failed: [fields that are inherited multiple times can not be accessed.]
#end

-- Twin: uniquely inherited, same precondition position.
-- Verification-only even though this twin is ACCEPTED: the read it pins is in a `requires`
-- clause of a procedure that takes the object as a parameter, so the only way to reach it is a
-- driver that first writes the field itself — which would pin the driver's state, not the
-- inherited read.
#eval testLaurelExecution { skipCoreInterpreter := true, skipLaurelInterpreter := true } <|
#strata
program Laurel;
composite Top7 { var f: int }
composite Mid7 extends Top7 { }
composite D7 extends Mid7 { }
procedure preconditionUniqueRead(d: D7)
  requires d#f >= 0
  opaque
  ensures 1 == 1
{ };
#end

-- Both at once: an ambiguous read in an INSTANCE METHOD's precondition — a non-body position
-- of a not-yet-lifted procedure, which needs the walk to be total in both dimensions.
-- Verification-only: the program is rejected during Laurel→Core.
#eval testLaurelExecution { skipCoreInterpreter := true, skipLaurelInterpreter := true } <|
#strata
program Laurel;
composite Top8 { var f: int }
composite L8 extends Top8 { }
composite R8 extends Top8 { }
composite E8 extends L8, R8 {
  procedure m(self: E8) returns (r: int)
    requires self#f >= 0
//                ^ error: fields that are inherited multiple times can not be accessed.
    opaque
    ensures 1 == 1
  { r := 0 };
}
procedure callerE8(e: E8)
  opaque
{
  check 1 == 1
};
// current cortex-verify: fails Laurel resolution failed: [fields that are inherited multiple times can not be accessed.]
#end

-- Only the AMBIGUOUS field is rejected, not inheritance on a diamond-shaped hierarchy as
-- such: `lf` is declared on the `L` side alone, so on a `D<int>` that also has an ambiguous
-- `f` available it still reads back the value written to it.
#eval testLaurelExecution {} <|
#strata
program Laurel;
composite Top9<T> { var f: T }
composite L9<T> extends Top9<T> { var lf: int }
composite R9<T> extends Top9<T> { }
composite D9<T> extends L9<T> { var df: int }
procedure uniquelyInheritedOnDiamondShape()
  entry
  opaque
  modifies *
{
  var d: D9<int> := new D9<int>;
  d#lf := 5;
  check d#lf == 5
};
// current cortex-verify: fails Laurel to Cortex translation failed: [Cortex does not support generic composite types, Cortex does not support generic composite allocation, Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite types, Cortex does not support generic composite types, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites]
// current cortex-interpret: fails Laurel to Cortex translation failed: [Cortex does not support generic composite types, Cortex does not support generic composite allocation, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites, generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites]
#end

-- Ambiguous read on a method's result, typed by the method's own type parameter: `second(d)`
-- is a `Bottom`, as `d` is. Verification-only: the program is rejected.
#eval testLaurelExecution { skipCoreInterpreter := true, skipLaurelInterpreter := true } <|
#strata
program Laurel;
composite Top6 { var f: int }
composite L6 extends Top6 { }
composite R6 extends Top6 { }
composite D6 extends L6, R6 { }
composite Box6<T> {
  var element: T
  procedure second<U>(self: Box6<T>, u: U) returns (r: U) opaque ensures r == u { r := u };
}
procedure viaMethodTypeParam() opaque modifies * {
  var b: Box6<int> := new Box6<int>;
  var d: D6 := new D6;
  var x: int := b#second(d)#f
//                          ^ error: fields that are inherited multiple times can not be accessed.
};
// current cortex-verify: fails Laurel resolution failed: [fields that are inherited multiple times can not be accessed.]
#end

/-! ## Upcasting to the WRONG supertype

A child's supertype is computed by applying the `extends` remap — `substitutedAncestors` —
not by pairing the child's type arguments with the parent's parameters positionally. The
three shapes below are the ones where those two answers differ, so each is a case a
non-substituting check would wrongly ACCEPT:

* same base name, different argument: `Box<int>`'s parent is `Base<int>`, not `Base<bool>`;
* a remap: `P2<int, bool>`'s parent is `Pair<bool, int>` — the plausible-looking
  `Pair<int, bool>` is precisely what a positional check would produce;
* a concretization: `Box<bool>`'s parent is `Base<int>`, since the parent's argument does not
  depend on the child's at all.

Each accepting counterpart — reading a value back THROUGH the correct parent-typed variable —
is in `Execution/Types/Composites/Inheritance.lean`. -/

#eval testLaurelResolution <|
#strata
program Laurel;
composite BaseU<T> { var tag: T }
composite BoxU2<T> extends BaseU<T> { var val: T }

procedure upcastWrongInstantiation()
  opaque
  modifies *
{
  var b: BoxU2<int> := new BoxU2<int>;
  var p: BaseU<bool> := b;
//                      ^ error: expected 'BaseU<bool>', got 'BoxU2<int>'
  check 1 == 1
};
// current cortex-resolve: missing L10 error: expected 'BaseU<bool>', got 'BoxU2<int>'
// current cortex-resolve: extra L10 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L9 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L9 not-yet-implemented: Cortex does not support generic composite allocation
// current cortex-resolve: extra L3 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L2 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L9 strata-bug: generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites
#end

#eval testLaurelResolution <|
#strata
program Laurel;
composite PairU<A, B> { var fst: A
 var snd: B }
composite P2U<A, B> extends PairU<B, A> { var extra: int }

procedure upcastWrongRemapTarget()
  opaque
  modifies *
{
  var x: P2U<int, bool> := new P2U<int, bool>;
  var p: PairU<int, bool> := x;
//                           ^ error: expected 'PairU<int, bool>', got 'P2U<int, bool>'
  check 1 == 1
};
// current cortex-resolve: missing L11 error: expected 'PairU<int, bool>', got 'P2U<int, bool>'
// current cortex-resolve: extra L11 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L10 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L10 not-yet-implemented: Cortex does not support generic composite allocation
// current cortex-resolve: extra L4 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L2 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L10 strata-bug: generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites
#end

#eval testLaurelResolution <|
#strata
program Laurel;
composite BaseV<S> { var b: S }
composite BoxV<T> extends BaseV<int> { var v: T }

procedure upcastWrongConcretizationTarget()
  opaque
  modifies *
{
  var x: BoxV<bool> := new BoxV<bool>;
  var p: BaseV<bool> := x;
//                      ^ error: expected 'BaseV<bool>', got 'BoxV<bool>'
  check 1 == 1
};
// current cortex-resolve: missing L10 error: expected 'BaseV<bool>', got 'BoxV<bool>'
// current cortex-resolve: extra L10 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L9 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L9 not-yet-implemented: Cortex does not support generic composite allocation
// current cortex-resolve: extra L3 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L2 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L9 strata-bug: generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites
#end

-- An UNRELATED target: `Other<int>` is not an ancestor of `BoxU2<int>` at all. The control
-- for the three cases above, which all involve a genuine ancestor at the wrong arguments —
-- without it, a check that rejected every upcast would look correct.
#eval testLaurelResolution <|
#strata
program Laurel;
composite Other<T> { var o: T }
composite BaseW<T> { var tag: T }
composite BoxW2<T> extends BaseW<T> { var val: T }

procedure upcastToUnrelatedType()
  opaque
  modifies *
{
  var b: BoxW2<int> := new BoxW2<int>;
  var p: Other<int> := b;
//                     ^ error: expected 'Other<int>', got 'BoxW2<int>'
  check 1 == 1
};
// current cortex-resolve: missing L11 error: expected 'Other<int>', got 'BoxW2<int>'
// current cortex-resolve: extra L11 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L10 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L10 not-yet-implemented: Cortex does not support generic composite allocation
// current cortex-resolve: extra L4 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L3 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L2 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L10 strata-bug: generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites
#end

/-! ## A CONCRETE composite extending a generic INSTANTIATION

`IntBox extends Box<int>` is the other direction from the cases above: the child has no type
parameters, but its parent is a monomorph, so a concrete composite inherits from a generated one —
and transitively, through a `Super extends IntBox extends Box<int>` chain where the monomorph is
two levels up.

Subtyping compares the SUBSTITUTED ancestor with invariant arguments, so `IntBox`'s only
`Box` supertype is `Box<int>`; `Box<bool>` and a swapped `Pair<bool, int>` are both rejected.
The accepting cases are in `Execution/Types/Composites/Inheritance.lean`. -/

#eval testLaurelResolution <|
#strata
program Laurel;
composite BoxI<T> { var val: T }
composite IntBox extends BoxI<int> { var w: int }

procedure concreteChildUpcastWrongInstantiation()
  opaque
  modifies *
{
  var ib: IntBox := new IntBox;
  var b: BoxI<bool> := ib;
//                     ^^ error: expected 'BoxI<bool>', got 'IntBox'
  check 1 == 1
};
// current cortex-resolve: missing L10 error: expected 'BoxI<bool>', got 'IntBox'
// current cortex-resolve: extra L10 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L2 not-yet-implemented: Cortex does not support generic composite types
#end

#eval testLaurelResolution <|
#strata
program Laurel;
composite PairS<A, B> { var a: A
 var b: B }
composite W extends PairS<int, bool> { var w: int }

procedure concreteChildUpcastSwappedArguments()
  opaque
  modifies *
{
  var x: W := new W;
  var p: PairS<bool, int> := x;
//                           ^ error: expected 'PairS<bool, int>', got 'W'
  check 1 == 1
};
// current cortex-resolve: missing L11 error: expected 'PairS<bool, int>', got 'W'
// current cortex-resolve: extra L11 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L2 not-yet-implemented: Cortex does not support generic composite types
#end

-- A diamond-inherited field read on a GENERIC receiver. The receiver's type is `.Applied`
-- (`D<int>`), so the diamond check has to peel it to the base name before looking at the
-- ancestors. Missing that, the access slips past pre-monomorphization and resurfaces as an
-- internal error when the monomorph re-resolves — a rejection reported as a compiler bug.
#eval testLaurelResolution <|
#strata
program Laurel;
composite TopG<T> { var f: T }
composite LG<T> extends TopG<T> { }
composite RG<T> extends TopG<T> { }
composite DG<T> extends LG<T>, RG<T> { }

procedure diamondFieldOnGenericReceiver()
  opaque
  modifies *
{
  var d: DG<int> := new DG<int>;
  var x: int := d#f;
//                ^ error: fields that are inherited multiple times can not be accessed.
  check 1 == 1
};
// current cortex-resolve: missing L12 error: fields that are inherited multiple times can not be accessed.
// current cortex-resolve: extra L11 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L11 not-yet-implemented: Cortex does not support generic composite allocation
// current cortex-resolve: extra L5 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L4 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L3 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L2 not-yet-implemented: Cortex does not support generic composite types
// current cortex-resolve: extra L11 strata-bug: generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites
#end

/-! ## An inherited generic METHOD on a diamond

`DG<int>` reaches `GBaseG` at both `GBaseG<bool>` and `GBaseG<int>`, so `innerG` has no single
type argument at it, however the receiver is typed: through a constrained type, a generic field or
a generic call's result (also one with a hole argument), and under an `if`, a block, an assignment
or an `old`, unless the assignment is to an upcast variable, field or declaration. The error is at
the receiver, and once for a generic body cloned twice. A parameter that mentions no type variable takes the diamond by an
upcast. An unused `var h: H<…>` makes its procedure monomorphized, without which neither of the
last two cases would be checked. -/

#eval testLaurelVerification <|
#strata
program Laurel;
composite GBaseG<T> { var v: T }
composite MidG extends GBaseG<bool> { }
composite LG<X> extends GBaseG<X> { }
composite DG<X> extends MidG, LG<X> { }
constrained CD = d: DG<int> where true witness <??>
composite H<X> { var d: DG<X> }
composite K<X> { var h: H<X> }
composite HG<X> { var u: GBaseG<X> }
procedure mkDG<X>(x: X) returns (r: DG<X>) opaque;
procedure mkDGh<X>(x: X, y: X) returns (r: DG<X>) opaque;
procedure innerG<T>(p: GBaseG<T>) returns (r: T) opaque { r := p#v };

procedure constrainedReceiver(c: CD) opaque {
  var g: int := innerG(c)
//                     ^ error: 'CD' reaches 'GBaseG' at both 'GBaseG<bool>' and 'GBaseG<int>'
};

procedure fieldReceiver(k: K<int>) opaque {
  var g: int := innerG(k#h#d)
//                         ^ error: 'DG<int>' reaches 'GBaseG' at both 'GBaseG<bool>' and 'GBaseG<int>'
};

procedure callResultReceiver() opaque {
  var g: int := innerG(mkDG(1))
//                     ^^^^^^^ error: 'DG<int>' reaches 'GBaseG' at both 'GBaseG<bool>' and 'GBaseG<int>'
};

procedure holeBuiltReceiver() opaque {
  var g: int := innerG(mkDGh(1, <?>))
//                     ^^^^^^^^^^^^^ error: 'DG<int>' reaches 'GBaseG' at both 'GBaseG<bool>' and 'GBaseG<int>'
};

procedure ifCallReceiver(b: bool) opaque {
  var g: int := innerG(
    if b then mkDG(1) else mkDG(1))
//  ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^ error: 'DG<int>' reaches 'GBaseG' at both 'GBaseG<bool>' and 'GBaseG<int>'
};

procedure holeBranchReceiver(b: bool, d: DG<int>) opaque {
  var g: int := innerG(
    if b then <?> else d)
//  ^^^^^^^^^^^^^^^^^^^^ error: 'DG<int>' reaches 'GBaseG' at both 'GBaseG<bool>' and 'GBaseG<int>'
};

procedure blockFieldReceiver(h: H<int>) opaque {
  var g: int := innerG({ h#d })
//                     ^^^^^^^ error: 'DG<int>' reaches 'GBaseG' at both 'GBaseG<bool>' and 'GBaseG<int>'
};

procedure assignCallReceiver() opaque {
  var e: DG<int>;
  var g: int := innerG(e := mkDG(1))
//                     ^^^^^^^^^^^^ error: 'DG<int>' reaches 'GBaseG' at both 'GBaseG<bool>' and 'GBaseG<int>'
};

procedure assignUpcastReceiver(h: HG<int>) opaque modifies h {
  var e: GBaseG<int>;
  var g: int := innerG(e := mkDG(1));
  var u: int := innerG(h#u := mkDG(1));
  var w: int := innerG(var f: GBaseG<int> := mkDG(1))
};

procedure oldFieldReceiver(h: H<int>) opaque modifies h {
  h#d := mkDG(2);
  var g: int := innerG(old(h#d))
//                     ^^^^^^^^ error: 'DG<int>' reaches 'GBaseG' at both 'GBaseG<bool>' and 'GBaseG<int>'
};

procedure inGenericBody<S>(x: S, d: DG<int>) returns (r: S) opaque {
  var h: H<S>;
  var g: int := innerG(d);
//                     ^ error: 'DG<int>' reaches 'GBaseG' at both 'GBaseG<bool>' and 'GBaseG<int>'
  r := x
};

procedure callsItTwice(d: DG<int>) opaque {
  var a: int := inGenericBody(1, d);
  var b: bool := inGenericBody(true, d)
};

procedure upcastOnly<T>(b: GBaseG<bool>, x: T) returns (r: T)
  opaque ensures r == x { var h: H<T>; r := x };

procedure noTypeArgumentAtStake(d: DG<int>) opaque {
  var r: int := upcastOnly(d, 1);
  check r == 1
};
// current cortex-verify: fails Laurel resolution failed: ['if' branches have incompatible types 'GBaseG<int>' and 'DG<int>']
#end

-- An `extends` cycle is rejected at the parent that closes it, a self cycle included.
#eval testLaurelResolution <|
#strata
program Laurel;
composite A extends B { var x: int }
composite B extends A { var y: int }
//                  ^ error: a composite type can not inherit from itself
composite C extends C { var z: int }
//                  ^ error: a composite type can not inherit from itself
// current cortex-resolve: missing L3 error: a composite type can not inherit from itself
// current cortex-resolve: missing L5 error: a composite type can not inherit from itself
#end
