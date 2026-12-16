/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
/-
Tests that the resolution pass detects kind mismatches — e.g. using a variable
where a type is expected, or calling a type as if it were a procedure.
-/

meta import StrataLaurel.Tests.Util.TestLaurel

open StrataTest.Util
open Strata

/-! ## Using a variable name where a type is expected -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure foo() opaque {
  var x: int := 1;
  var y: x := 2
//       ^ error: 'x' resolves to variable, but expected composite type, constrained type, datatype definition, type alias
};
// current cortex-resolve: missing L4 error: 'x' resolves to variable, but expected composite type, constrained type, datatype definition, type alias
// current cortex-resolve: extra L4 strata-bug: cannot translate Unknown type to Core
#end

/-! ## Using a procedure name where a type is expected -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure bar() opaque { };
procedure foo() opaque {
  var y: bar := 1
//       ^^^ error: 'bar' resolves to static procedure, but expected composite type, constrained type, datatype definition, type alias
};
// current cortex-resolve: missing L4 error: 'bar' resolves to static procedure, but expected composite type, constrained type, datatype definition, type alias
// current cortex-resolve: extra L4 strata-bug: cannot translate Unknown type to Core
#end

/-! ## Calling a composite type as a static call -/

#eval testLaurelResolution <|
#strata
program Laurel;
composite Foo { }
procedure bar() opaque {
  var x: int := Foo()
//              ^^^^^ error: 'Foo' resolves to composite type, but expected parameter, static procedure, datatype constructor, datatype destructor, constant
};
// current cortex-resolve: missing L4 error: 'Foo' resolves to composite type, but expected parameter, static procedure, datatype constructor, datatype destructor, constant
// current cortex-resolve: extra L1 error: procedure bar: Function names: #[Int.Add, Int.Sub, Int.Mul, Int.Div, Int.SafeDiv, Int.Mod, Int.SafeMod, Int.DivT, Int.SafeDivT, Int.ModT, Int.SafeModT, Int.Neg, Int.Lt, Int.Le, Int.Gt, Int.Ge, Real.Add, Real.Sub, Real.Mul, Real.Div, Real.Neg, Real.Lt, Real.Le, Real.Gt, Real.Ge, Bool.And, Bool.Or, Bool.Implies, Bool.Equiv, Bool.Not, Str.Length, Str.Concat, Str.Substr, Str.ToRegEx, Str.InRegEx, Str.PrefixOf, Str.SuffixOf, Str.Contains, Str.IndexOf, Str.Replace, Str.At, Str.Lt, Str.Le, Str.ToCode, Str.FromCode, Str.FromInt, Str.ToInt, Re.All, Re.AllChar, Re.Range, Re.Concat, Re.Star, Re.Plus, Re.Loop, Re.Union, Re.Inter, Re.Comp, Re.None, mapConst, select, update, Map.split, Map.sepConj, Map.sepImp, Set.empty, Set.contains, Set#diff, Set.insert, Set.remove, Set.union, Set.intersect, Set.difference, Sequence.length, Sequence.empty, Sequence.append, Sequence.select, Sequence.select!, Sequence.build, Sequence.update, Sequence.update!, Sequence.contains, Sequence.take, Sequence.take!, Sequence.drop, Sequence.drop!, Triggers.empty, Triggers.addGroup, TriggerGroup.empty, TriggerGroup.addTrigger, Bv8.Concat, Bv16.Concat, Bv32.Concat, Bv1.ToUInt, Bv8.ToUInt, Bv16.ToUInt, Bv32.ToUInt, Bv64.ToUInt, Bv128.ToUInt, Bv1.ToInt, Bv8.ToInt, Bv16.ToInt, Bv32.ToInt, Bv64.ToInt, Bv128.ToInt, Int.ToBv1, Int.ToBv8, Int.ToBv16, Int.ToBv32, Int.ToBv64, Int.ToBv128, Bv8.Extract_7_7, Bv16.Extract_15_15, Bv16.Extract_7_0, Bv32.Extract_31_31, Bv32.Extract_15_0, Bv32.Extract_7_0, Bv64.Extract_31_0, Bv64.Extract_15_0, Bv64.Extract_7_0, Bv1.Neg, Bv1.Add, Bv1.Sub, Bv1.Mul, Bv1.UDiv, Bv1.UMod, Bv1.SDiv, Bv1.SMod, Bv1.Not, Bv1.And, Bv1.Or, Bv1.Xor, Bv1.Shl, Bv1.UShr, Bv1.SShr, Bv1.ULt, Bv1.ULe, Bv1.UGt, Bv1.UGe, Bv1.SLt, Bv1.SLe, Bv1.SGt, Bv1.SGe, Bv1.SNegOverflow, Bv1.SAddOverflow, Bv1.SSubOverflow, Bv1.SMulOverflow, Bv1.SDivOverflow, Bv1.UNegOverflow, Bv1.UAddOverflow, Bv1.USubOverflow, Bv1.UMulOverflow, Bv8.Neg, Bv8.Add, Bv8.Sub, Bv8.Mul, Bv8.UDiv, Bv8.UMod, Bv8.SDiv, Bv8.SMod, Bv8.Not, Bv8.And, Bv8.Or, Bv8.Xor, Bv8.Shl, Bv8.UShr, Bv8.SShr, Bv8.ULt, Bv8.ULe, Bv8.UGt, Bv8.UGe, Bv8.SLt, Bv8.SLe, Bv8.SGt, Bv8.SGe, Bv8.SNegOverflow, Bv8.SAddOverflow, Bv8.SSubOverflow, Bv8.SMulOverflow, Bv8.SDivOverflow, Bv8.UNegOverflow, Bv8.UAddOverflow, Bv8.USubOverflow, Bv8.UMulOverflow, Bv16.Neg, Bv16.Add, Bv16.Sub, Bv16.Mul, Bv16.UDiv, Bv16.UMod, Bv16.SDiv, Bv16.SMod, Bv16.Not, Bv16.And, Bv16.Or, Bv16.Xor, Bv16.Shl, Bv16.UShr, Bv16.SShr, Bv16.ULt, Bv16.ULe, Bv16.UGt, Bv16.UGe, Bv16.SLt, Bv16.SLe, Bv16.SGt, Bv16.SGe, Bv16.SNegOverflow, Bv16.SAddOverflow, Bv16.SSubOverflow, Bv16.SMulOverflow, Bv16.SDivOverflow, Bv16.UNegOverflow, Bv16.UAddOverflow, Bv16.USubOverflow, Bv16.UMulOverflow, Bv32.Neg, Bv32.Add, Bv32.Sub, Bv32.Mul, Bv32.UDiv, Bv32.UMod, Bv32.SDiv, Bv32.SMod, Bv32.Not, Bv32.And, Bv32.Or, Bv32.Xor, Bv32.Shl, Bv32.UShr, Bv32.SShr, Bv32.ULt, Bv32.ULe, Bv32.UGt, Bv32.UGe, Bv32.SLt, Bv32.SLe, Bv32.SGt, Bv32.SGe, Bv32.SNegOverflow, Bv32.SAddOverflow, Bv32.SSubOverflow, Bv32.SMulOverflow, Bv32.SDivOverflow, Bv32.UNegOverflow, Bv32.UAddOverflow, Bv32.USubOverflow, Bv32.UMulOverflow, Bv64.Neg, Bv64.Add, Bv64.Sub, Bv64.Mul, Bv64.UDiv, Bv64.UMod, Bv64.SDiv, Bv64.SMod, Bv64.Not, Bv64.And, Bv64.Or, Bv64.Xor, Bv64.Shl, Bv64.UShr, Bv64.SShr, Bv64.ULt, Bv64.ULe, Bv64.UGt, Bv64.UGe, Bv64.SLt, Bv64.SLe, Bv64.SGt, Bv64.SGe, Bv64.SNegOverflow, Bv64.SAddOverflow, Bv64.SSubOverflow, Bv64.SMulOverflow, Bv64.SDivOverflow, Bv64.UNegOverflow, Bv64.UAddOverflow, Bv64.USubOverflow, Bv64.UMulOverflow, Bv128.Neg, Bv128.Add, Bv128.Sub, Bv128.Mul, Bv128.UDiv, Bv128.UMod, Bv128.SDiv, Bv128.SMod, Bv128.Not, Bv128.And, Bv128.Or, Bv128.Xor, Bv128.Shl, Bv128.UShr, Bv128.SShr, Bv128.ULt, Bv128.ULe, Bv128.UGt, Bv128.UGe, Bv128.SLt, Bv128.SLe, Bv128.SGt, Bv128.SGe, Bv128.SNegOverflow, Bv128.SAddOverflow, Bv128.SSubOverflow, Bv128.SMulOverflow, Bv128.SDivOverflow, Bv128.UNegOverflow, Bv128.UAddOverflow, Bv128.USubOverflow, Bv128.UMulOverflow, Bv1.SafeAdd, Bv1.SafeSub, Bv1.SafeMul, Bv1.SafeNeg, Bv1.SafeUAdd, Bv1.SafeUSub, Bv1.SafeUMul, Bv1.SafeUNeg, Bv8.SafeAdd, Bv8.SafeSub, Bv8.SafeMul, Bv8.SafeNeg, Bv8.SafeUAdd, Bv8.SafeUSub, Bv8.SafeUMul, Bv8.SafeUNeg, Bv16.SafeAdd, Bv16.SafeSub, Bv16.SafeMul, Bv16.SafeNeg, Bv16.SafeUAdd, Bv16.SafeUSub, Bv16.SafeUMul, Bv16.SafeUNeg, Bv32.SafeAdd, Bv32.SafeSub, Bv32.SafeMul, Bv32.SafeNeg, Bv32.SafeUAdd, Bv32.SafeUSub, Bv32.SafeUMul, Bv32.SafeUNeg, Bv64.SafeAdd, Bv64.SafeSub, Bv64.SafeMul, Bv64.SafeNeg, Bv64.SafeUAdd, Bv64.SafeUSub, Bv64.SafeUMul, Bv64.SafeUNeg, Bv128.SafeAdd, Bv128.SafeSub, Bv128.SafeMul, Bv128.SafeNeg, Bv128.SafeUAdd, Bv128.SafeUSub, Bv128.SafeUMul, Bv128.SafeUNeg, Bv1.SafeSDiv, Bv1.SafeSMod, Bv8.SafeSDiv, Bv8.SafeSMod, Bv16.SafeSDiv, Bv16.SafeSMod, Bv32.SafeSDiv, Bv32.SafeSMod, Bv64.SafeSDiv, Bv64.SafeSMod, Bv128.SafeSDiv, Bv128.SafeSMod, CpStr.Length, CpStr.Concat, CpStr.Substr, CpStr.At, CpStr.IndexOf, CpStr.Contains, CpStr.PrefixOf, CpStr.SuffixOf, CpStr.Replace, CpStr.Lt, CpStr.Le, CpStr.ToCode, CpStr.FromCode, CpStr.ToInt, CpStr.FromInt, U16Str.Length, U16Str.Concat, U16Str.Substr, U16Str.At, U16Str.IndexOf, U16Str.Contains, U16Str.PrefixOf, U16Str.SuffixOf, U16Str.Replace, U16Str.Lt, U16Str.Le, U16Str.ToCode, U16Str.FromCode, U16Str.ToInt, U16Str.FromInt, U8Str.Length, U8Str.Concat, U8Str.Substr, U8Str.At, U8Str.IndexOf, U8Str.Contains, U8Str.PrefixOf, U8Str.SuffixOf, U8Str.Replace, U8Str.Lt, U8Str.Le, U8Str.ToCode, U8Str.FromCode, U8Str.ToInt, U8Str.FromInt, U32Str.Length, U32Str.Concat, U32Str.Substr, U32Str.At, U32Str.IndexOf, U32Str.Contains, U32Str.PrefixOf, U32Str.SuffixOf, U32Str.Replace, U32Str.Lt, U32Str.Le, U32Str.ToCode, U32Str.FromCode, U32Str.ToInt, U32Str.FromInt, Str.Scalar, CpStr.Scalar, U32Str.Scalar, CpStr.InSmt, U32Str.InSmt, CpStr.EscOnly, Str.Ascii, CpStr.Ascii, U16Str.Ascii, U8Str.Ascii, U32Str.Ascii, Str.Latin1, CpStr.Latin1, U16Str.Latin1, U32Str.Latin1, Str.NoAstralHigh, CpStr.NoAstralHigh, U16Str.NoAstralHigh, Str.NoPairing, CpStr.NoPairing, U16Str.WfUtf16, U8Str.WfUtf8, U8Str.WfUtf8Pass, U32Str.FitsU16, U32Str.FitsCp, Str.WidenCp, U8Str.WidenU16, U16Str.WidenU32, CpStr.WidenU32, CpStr.CastSmt, U16Str.CastU8, U32Str.CastU16, U32Str.CastCp, CpStr.EncodeUtf16, U16Str.DecodeUtf16, CpStr.EncodeUtf8, CpStr.EncodeUtf8Pass, CpStr.EncodeUtf8Esc, U8Str.DecodeUtf8, U8Str.DecodeUtf8Pass, U8Str.DecodeUtf8Esc, Fp64.Add, Fp64.Sub, Fp64.Mul, Fp64.Div, Fp64.TruncRem, Fp64.Neg, Fp64.Lt, Fp64.Le, Fp64.Gt, Fp64.Ge, Fp64.Eq, Fp32.Add, Fp32.Sub, Fp32.Mul, Fp32.Div, Fp32.TruncRem, Fp32.Neg, Fp32.Lt, Fp32.Le, Fp32.Gt, Fp32.Ge, Fp32.Eq, Fp32.ToFp64, Fp64.ToFp32, Fp64.OfBv32, Fp64.OfBv64, Fp32.OfBv32, Fp32.OfBv64, Fp64.ToBv32Sat, Fp64.ToBv64Sat, Fp32.ToBv32Sat, Fp32.ToBv64Sat, LaurelResolutionErrorPlaceholder$Elim, MkLaurelResolutionErrorPlaceholder, isMkLaurelResolutionErrorPlaceholder, Float#IsNotSupportedYet$Elim, MkFloat64IsNotSupportedYet, isMkFloat64IsNotSupportedYet, LaurelUnit$Elim, MkLaurelUnit, LaurelUnit..isMkLaurelUnit, $MapEntry$Elim, $MapAbsent, $MapPresent, $MapEntry..is$MapAbsent, $MapEntry..is$MapPresent, $MapEntry..value, $MapEntry..value!, NullableRef$Elim, Null, NonNull, NullableRef..isNull, NullableRef..isNonNull, NullableRef..value, NullableRef..value!] Cannot infer the type of this operation: `Foo`
#end

/-! ## Using a procedure name with `new` -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure bar() opaque { };
procedure foo() opaque {
  var x: int := new bar
//              ^^^^^^^ error: 'bar' resolves to static procedure, but expected composite type, datatype definition
};
// current cortex-resolve: missing L4 error: 'bar' resolves to static procedure, but expected composite type, datatype definition
// current cortex-resolve: extra L4 strata-bug: UserDefined type bar could not be resolved to a composite or datatype
// current cortex-resolve: extra L4 strata-bug: UserDefined type bar could not be resolved to a composite or datatype
#end

/-! ## Extending a non-composite type (e.g. a constrained type) -/

#eval testLaurelResolution <|
#strata
program Laurel;
constrained nat = x: int where x >= 0 witness 0
composite Foo extends nat { }
//                    ^^^ error: 'nat' resolves to constrained type, but expected composite type
// current cortex-resolve: missing L3 error: 'nat' resolves to constrained type, but expected composite type
#end

/-! ## Multi-output procedure used in expression position -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure multi(x: int) returns (a: int, b: int) opaque;
procedure test() opaque {
  check multi(1) == 1
//      ^^^^^^^^ error: multi-output call cannot be used as a value here
};
// current cortex-resolve: missing L4 error: multi-output call cannot be used as a value here
// current cortex-resolve: extra L4 not-yet-implemented: Cortex does not support a procedure call with other than one output in expression position
#end

/-! ## Destructor result assigned to wrong type -/

#eval testLaurelResolution <|
#strata
program Laurel;
datatype IntList { Nil(), Cons(head: int, tail: IntList) }
procedure test() opaque {
  var xs: IntList := Cons(1, Nil());
  var x: bool := IntList..head!(xs)
//               ^^^^^^^^^^^^^^^^^^ error: expected 'bool', got 'int'
};
// current cortex-resolve: missing L5 error: expected 'bool', got 'int'
// current cortex-resolve: extra L1 error: procedure test: expression IntList..head!(xs) has type int, expected bool: Impossible to unify int with bool.
#end

/-! ## Duplicate type parameters on a datatype -/

#eval testLaurelResolution <|
#strata
program Laurel;
datatype Foo<T, T> {
//       ^^^ error: duplicate type parameter(s): T
  Mk(x: T)
}
// current cortex-resolve: missing L2 error: duplicate type parameter(s): T
// current cortex-resolve: extra L1 error: Datatype 'Foo': duplicates found in the type arguments! Type Arguments: [T, T]
#end

/-! ## Undeclared type name in a datatype constructor argument -/

-- A name in a constructor arg that is neither a declared type nor one of the
-- datatype's type parameters must still be reported as undefined (not silently
-- treated as a type variable).
#eval testLaurelResolution <|
#strata
program Laurel;
datatype Box<T> {
  Mk(x: Undeclared)
//      ^^^^^^^^^^ error: Resolution failed: 'Undeclared' is not defined
}
// current cortex-resolve: missing L3 error: Resolution failed: 'Undeclared' is not defined
#end

/-! ## Constrained (subset) type as a generic datatype type argument -/

-- A constrained (subset) type is accepted as a direct type argument of a
-- non-recursive generic datatype: `ConstrainedTypeElim` unfolds the constraint
-- constructor by constructor and enforces it wherever a value of the type crosses a
-- procedure boundary. Inside a datatype constructor field there is no such boundary,
-- so it is still rejected there.

-- (1) In a variable's type — accepted.
#eval testLaurelResolution <|
#strata
program Laurel;
constrained int32 = x: int where 0 <= x && x < 100 witness 0
datatype Option<T> {
  Nothing(),
  Some(value: T)
}
procedure foo() opaque {
  var o: Option<int32> := Nothing()
};
#end

-- (2) In a datatype constructor field's type — rejected.
#eval testLaurelResolution <|
#strata
program Laurel;
constrained int32 = x: int where 0 <= x && x < 100 witness 0
datatype Option<T> {
  Nothing(),
  Some(value: T)
}
datatype Wrap {
  W(inner: Option<int32>)
//                ^^^^^ error: constrained (subset) type 'int32' is not yet supported as a generic datatype type argument
}
// current cortex-resolve: missing L8 error: constrained (subset) type 'int32' is not yet supported as a generic datatype type argument
#end

#eval testLaurelResolution <|
#strata
program Laurel;
constrained nat = x: int where x >= 0 witness 0
datatype A<T> { MkA(t: T, b: B<T>), NilA() }
datatype B<T> { MkB(a: A<T>) }
procedure f(a: A<nat>) opaque { check true };
//               ^^^ error: constrained (subset) type 'nat' is not yet supported as a generic datatype type argument
// current cortex-resolve: missing L5 error: constrained (subset) type 'nat' is not yet supported as a generic datatype type argument
#end

-- An argument of a field's type that does not mention the parameter is not unfolded, so it
-- may be any type.
#eval testLaurelResolution <|
#strata
program Laurel;
constrained nat = x: int where x >= 0 witness 0
datatype List<T> { Nil(), Cons(h: T, t: List<T>) }
datatype P2<A, B> { MkP2(a: A, b: B) }
datatype W<T> { MkW(p: P2<T, List<int>>) }
procedure f(w: W<nat>) opaque { check true };
#end

-- A field that holds the parameter inside a recursive datatype or a collection has no
-- per-constructor unfolding, so the constraint could not be enforced there.
#eval testLaurelResolution <|
#strata
program Laurel;
constrained nat = x: int where x >= 0 witness 0
datatype List<T> { Nil(), Cons(h: T, t: List<T>) }
datatype Holder<T> { MkH(l: List<T>) }
procedure f() opaque { var h: Holder<nat> := MkH(Cons(-1, Nil())); check true };
//                                   ^^^ error: constrained (subset) type 'nat' is not yet supported as a generic datatype type argument
// current cortex-resolve: missing L5 error: constrained (subset) type 'nat' is not yet supported as a generic datatype type argument
#end

#eval testLaurelResolution <|
#strata
program Laurel;
constrained nat = x: int where x >= 0 witness 0
datatype Wrap<T> { MkW(m: TotalMap int T) }
procedure f() opaque { var w: Wrap<nat> := MkW(mapConst(-1)); check true };
//                                 ^^^ error: constrained (subset) type 'nat' is not yet supported as a generic datatype type argument
// current cortex-resolve: missing L4 error: constrained (subset) type 'nat' is not yet supported as a generic datatype type argument
#end

/-! ## Malformed generic datatype references and applications

These are detected and reported in Laurel resolution rather than deferred to
Core, so the user gets a diagnostic naming the type and the problem. -/

-- A bare (unapplied) reference to a generic datatype is rejected: its type
-- arguments would otherwise be inferred by first use elsewhere in the program,
-- which is order-dependent. The user must apply it (`Option<int>`).
#eval testLaurelResolution <|
#strata
program Laurel;
datatype Option<T> {
  Nothing(),
  Some(value: T)
}
procedure foo() opaque {
  var o: Option := Nothing()
//       ^^^^^^ error: generic datatype 'Option' must be applied to 1 type argument(s)
};
// current cortex-resolve: missing L7 error: generic datatype 'Option' must be applied to 1 type argument(s)
// current cortex-resolve: extra L7 strata-bug: cannot translate Unknown type to Core
#end

-- Too many type arguments: the application arity must match the datatype's
-- declared type-parameter count.
#eval testLaurelResolution <|
#strata
program Laurel;
datatype Option<T> {
  Nothing(),
  Some(value: T)
}
procedure foo() opaque {
  var o: Option<int, string> := Nothing()
//       ^^^^^^^^^^^^^^^^^^^ error: generic datatype 'Option' expects 1 type argument(s) but 2 were provided
};
// current cortex-resolve: missing L7 error: generic datatype 'Option' expects 1 type argument(s) but 2 were provided
// current cortex-resolve: extra L1 error: procedure foo: expression Nothing has type (Option $__ty#), expected (Option int string): Impossible to unify (Option $__ty#) with (Option int string).
#end

-- Type arguments applied to a non-generic datatype.
#eval testLaurelResolution <|
#strata
program Laurel;
datatype Plain {
  MkPlain()
}
procedure foo() opaque {
  var p: Plain<int> := MkPlain()
//       ^^^^^^^^^^ error: type 'Plain' is not generic and cannot be applied to type arguments
};
// current cortex-resolve: missing L6 error: type 'Plain' is not generic and cannot be applied to type arguments
// current cortex-resolve: extra L1 error: procedure foo: expression MkPlain has type Plain, expected (Plain int): Impossible to unify Plain with (Plain int).
#end

-- Type arguments applied to a non-generic *composite* type. The `appliedType`
-- grammar op accepts any identifier as a base, so `C<int>` parses; resolution
-- rejects it via the applied-type arity check (`C` has 0 declared params)
-- rather than letting it reach Core as an internal-error strata-bug.
#eval testLaurelResolution <|
#strata
program Laurel;
composite C { var v: int }
datatype Wrap {
  W(inner: C<int>)
//         ^^^^^^ error: 'C' expects 0 type argument(s) but 1 were provided
}
// current cortex-resolve: missing L4 error: 'C' expects 0 type argument(s) but 1 were provided
#end

-- Type arguments applied to a constrained (subset) type (`int32<int>`) — a
-- constrained base is never generic, so `checkTypeApplication` rejects it
-- (before the applied-type arity check the composite case hits).
#eval testLaurelResolution <|
#strata
program Laurel;
constrained int32 = x: int where 0 <= x && x < 100 witness 0
datatype Wrap {
  W(inner: int32<int>)
//         ^^^^^^^^^^ error: type 'int32' is not generic and cannot be applied to type arguments
}
// current cortex-resolve: missing L4 error: type 'int32' is not generic and cannot be applied to type arguments
#end

-- A datatype's own type parameter cannot itself be applied to type arguments
-- (`T<int>`): rejected during resolution rather than surfacing as a Core-level
-- strata-bug.
#eval testLaurelResolution <|
#strata
program Laurel;
datatype Bad<T> {
  MkB(x: T<int>)
//       ^^^^^^ error: type parameter 'T' cannot be applied to type arguments
}
// current cortex-resolve: missing L3 error: type parameter 'T' cannot be applied to type arguments
#end

/-! ## A type parameter is scoped to its own datatype

A datatype's type parameter is in scope only while resolving that datatype's
constructor argument types — it is resolved through the normal scope, so it does
not leak into sibling declarations. Referencing `Option`'s parameter `T` from a
procedure signature is therefore an ordinary "not defined" error. -/

#eval testLaurelResolution <|
#strata
program Laurel;
datatype Option<T> {
  Nothing(),
  Some(value: T)
}
procedure foo(x: T) opaque { };
//               ^ error: Resolution failed: 'T' is not defined
// current cortex-resolve: missing L6 error: Resolution failed: 'T' is not defined
// current cortex-resolve: extra L6 strata-bug: cannot translate Unknown type to Core
#end

/-! ## A type parameter shadowing a same-named global constrained type

When a datatype's type parameter `T` shares a name with a global `constrained T`,
the field `x: T` is the type parameter (a polymorphic slot), not the subset type,
so a constructor argument of any type resolves cleanly — `Mk(true)` is accepted
even though the global `T`'s base is `int`. The polymorphic-slot check keys off
the datatype's own type parameters *before* unfolding; otherwise `unfold` (keyed
on type-name text via the global constrained/alias map) would rewrite the field's
`T` to `int` and spuriously reject the argument. Resolution only: the constrained
(subset) type *elimination* pass has its own text-keyed-unfold collision on the
shared name, which is out of scope here and tracked separately. -/

#eval testLaurelResolution <|
#strata
program Laurel;
constrained T = x: int where 0 <= x witness 0
datatype Foo<T> {
  Mk(x: T)
}
procedure useFoo() opaque {
  var f: Foo<bool> := Mk(true)
};
#end

/-! ## A container-typed field over a type parameter is a polymorphic slot

A field is a polymorphic slot when its declared type *mentions* a type parameter
anywhere, not only when it is one. `TotalMap int T` is erased just like `T`, so a
concrete instantiation must be accepted: checking the argument against the
declared type would compare `TotalMap int int` with the phantom `T` and reject every
construction site. -/
#eval testLaurelResolution <|
#strata
program Laurel;
datatype Foo<T> {
  Mk(m: TotalMap int T)
}
procedure buildFoo(m0: TotalMap int int) opaque {
  var f: Foo<int> := Mk(m0)
};
#end

-- Nested in a generic application: the field type `Option<T>` mentions the
-- parameter under an `.Applied`, so it is a slot too.
#eval testLaurelResolution <|
#strata
program Laurel;
datatype Option<T> {
  Nothing(),
  Some(value: T)
}
datatype Wrapper<T> {
  WrapOpt(inner: Option<T>)
}
procedure buildWrapper(o: Option<int>) opaque {
  var w: Wrapper<int> := WrapOpt(o)
};
#end

/-! ## A constrained type under a container inside a type argument

The rejection of constrained types as type arguments inspects the whole argument,
not just its head: smuggling `int32` under a `TotalMap` inside the argument reaches the
same refinement-dropping outcome (`resolveBaseType` over-approximates it and the
elimination pass finds no enforcement point for it), so it is rejected too. -/
#eval testLaurelResolution <|
#strata
program Laurel;
constrained int32 = x: int where 0 <= x && x < 100 witness 0
datatype Option<T> {
  Nothing(),
  Some(value: T)
}
procedure nestedConstrainedArg() opaque {
  var o: Option<TotalMap int int32> := Nothing()
//                           ^^^^^ error: constrained (subset) type 'int32' is not yet supported as a generic datatype type argument
};
// current cortex-resolve: missing L8 error: constrained (subset) type 'int32' is not yet supported as a generic datatype type argument
#end

/-! ## A generic datatype instantiation as a composite field type

A generic datatype instantiation (`Option<int>`) as a composite field resolves
cleanly: `HeapParameterization` boxes it into a per-instantiation `Box` variant
(the `.Applied` boxing arm), so it does not abort the pipeline. -/
#eval testLaurelResolution <|
#strata
program Laurel;
datatype Option<T> {
  Nothing(),
  Some(value: T)
}
composite Holder {
  var o: Option<int>
}
#end
