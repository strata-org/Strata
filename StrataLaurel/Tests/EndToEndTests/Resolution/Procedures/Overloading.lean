/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

/-
Tests for overloaded static procedures: multiple procedures may share a name as
long as their signatures don't conflict. Two signatures conflict when they have
the same arity and every parameter pair's types *overlap* (one is a consistent
subtype of the other in either direction), which is what guarantees no call can
match more than one overload. A call is resolved to the unique overload whose
parameter types accept the argument types.
-/

import StrataLaurel.Tests.Util.TestLaurel

open StrataTest.Util
open Strata

/-! ## Overloads that differ in a parameter type are accepted (no error) -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure foo(x: int) opaque { };
procedure foo(x: bool) opaque { };
#end

/-! ## Multi-parameter overloads select on *all* parameters

Both overloads have arity two, so `signaturesConflict` / `overloadAccepts` must
compare *every* parameter pair rather than passing vacuously after the first.
The parameter lists are swapped (`(int, bool)` vs `(bool, int)`), so no argument
tuple matches both, and `f(1, true)` must resolve to the first overload and
`f(true, 1)` to the second. Each overload returns a different type; picking the
wrong one (or none) would produce a type-mismatch diagnostic on the assignment. -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure f(x: int, y: bool) returns (r: int)
  opaque
  ensures r == x;
procedure f(x: bool, y: int) returns (r: bool)
  opaque
  ensures r == x;
procedure caller()
  opaque
{
  var a: int := f(1, true);
  var b: bool := f(true, 1)
};
// current cortex-resolve: extra L1 error: procedure caller: the target b of the call of f is declared with the type bool, the output has the type int
#end

/-! ## Overloads that differ in arity are accepted (no error) -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure foo() opaque { };
procedure foo(x: int) opaque { };
procedure foo(x: int, y: int) opaque { };
#end

/-! ## A call resolves to the overload whose parameter type matches

Each overload returns a different type. If the call picked the wrong overload
(or failed to pick one), the assignment to the typed target would produce a
type-mismatch diagnostic. No diagnostics means selection worked. -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure f(x: int) returns (r: int)
  opaque
  ensures r == x;
procedure f(x: bool) returns (r: bool)
  opaque
  ensures r == x;
procedure caller()
  opaque
{
  var a: int := f(1);
  var b: bool := f(true)
};
// current cortex-resolve: extra L1 error: procedure caller: the target b of the call of f is declared with the type bool, the output has the type int
#end

/-! ## Two overloads with identical signatures are still rejected

Overloading only relaxes the duplicate-name rule when signatures differ; two
procedures with the same name and the same parameter types still conflict. -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure foo(x: int) opaque { };
procedure foo(x: int) opaque { };
//        ^^^ error: Duplicate definition 'foo' is already defined in this scope
// current cortex-resolve: missing L3 error: Duplicate definition 'foo' is already defined in this scope
#end

/-! ## Overloads with subtype-related parameter types conflict

`Bottom` is a subtype of `Top`, so a value could satisfy either parameter and a
call would be ambiguous. The two signatures therefore conflict even though their
parameter types are not structurally equal. -/

#eval testLaurelResolution <|
#strata
program Laurel;
composite Top {}
composite Bottom extends Top {}
procedure foo(x: Top) opaque { };
procedure foo(x: Bottom) opaque { };
//        ^^^ error: Duplicate definition 'foo' is already defined in this scope
// current cortex-resolve: missing L5 error: Duplicate definition 'foo' is already defined in this scope
#end

/-! ## A call with no matching overload is an error -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure f(x: int) opaque { };
procedure f(x: bool) opaque { };
procedure caller()
  opaque
{
  f("hello")
//^^^^^^^^^^ error: no overload of 'f' matches the argument types
};
// current cortex-resolve: missing L7 error: no overload of 'f' matches the argument types
#end

/-! ## An overloaded procedure name coexists with an unrelated procedure

Selecting among `f` overloads must not disturb resolution of other names. -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure f(x: int) returns (r: int)
  opaque
  ensures r == x;
procedure f(x: bool) returns (r: bool)
  opaque
  ensures r == x;
procedure g(x: int) returns (r: int)
  opaque
  ensures r == x;
procedure caller()
  opaque
{
  var a: int := f(1);
  var b: int := g(2)
};
#end

/-! ## A call matching more than one overload is ambiguous

Registration only rejects *pairwise* parameter overlap, which is not enough to
guarantee a unique match. In the diamond below `Top1` and `Top2` are unrelated
(neither is a subtype of the other), so `f(x: Top1)` and `f(x: Top2)` do not
conflict and both register. But `C extends Top1, Top2`, so a `C` value is a
consistent subtype of both parameter types and `f(c)` matches both overloads.
Rather than silently pick the first declaration, the call is reported as
ambiguous. -/

#eval testLaurelResolution <|
#strata
program Laurel;
composite Top1 {}
composite Top2 {}
composite C extends Top1, Top2 {}
procedure f(x: Top1) returns (r: int) opaque { };
procedure f(x: Top2) returns (r: bool) opaque { };
procedure caller(c: C)
  opaque
{
  var a: int := f(c)
//              ^^^^ error: ambiguous call to 'f': the argument types match more than one overload
};
// current cortex-resolve: missing L10 error: ambiguous call to 'f': the argument types match more than one overload
// current cortex-resolve: extra L1 error: procedure caller: Function names: #[Int.Add, Int.Sub, Int.Mul, Int.Div, Int.SafeDiv, Int.Mod, Int.SafeMod, Int.DivT, Int.SafeDivT, Int.ModT, Int.SafeModT, Int.Neg, Int.Lt, Int.Le, Int.Gt, Int.Ge, Real.Add, Real.Sub, Real.Mul, Real.Div, Real.Neg, Real.Lt, Real.Le, Real.Gt, Real.Ge, Bool.And, Bool.Or, Bool.Implies, Bool.Equiv, Bool.Not, Str.Length, Str.Concat, Str.Substr, Str.ToRegEx, Str.InRegEx, Str.PrefixOf, Str.SuffixOf, Str.Contains, Str.IndexOf, Str.Replace, Str.At, Str.Lt, Str.Le, Str.ToCode, Str.FromCode, Str.FromInt, Str.ToInt, Re.All, Re.AllChar, Re.Range, Re.Concat, Re.Star, Re.Plus, Re.Loop, Re.Union, Re.Inter, Re.Comp, Re.None, mapConst, select, update, Map.split, Map.sepConj, Map.sepImp, Set.empty, Set.contains, Set#diff, Set.insert, Set.remove, Set.union, Set.intersect, Set.difference, Sequence.length, Sequence.empty, Sequence.append, Sequence.select, Sequence.select!, Sequence.build, Sequence.update, Sequence.update!, Sequence.contains, Sequence.take, Sequence.take!, Sequence.drop, Sequence.drop!, Triggers.empty, Triggers.addGroup, TriggerGroup.empty, TriggerGroup.addTrigger, Bv8.Concat, Bv16.Concat, Bv32.Concat, Bv1.ToUInt, Bv8.ToUInt, Bv16.ToUInt, Bv32.ToUInt, Bv64.ToUInt, Bv128.ToUInt, Bv1.ToInt, Bv8.ToInt, Bv16.ToInt, Bv32.ToInt, Bv64.ToInt, Bv128.ToInt, Int.ToBv1, Int.ToBv8, Int.ToBv16, Int.ToBv32, Int.ToBv64, Int.ToBv128, Bv8.Extract_7_7, Bv16.Extract_15_15, Bv16.Extract_7_0, Bv32.Extract_31_31, Bv32.Extract_15_0, Bv32.Extract_7_0, Bv64.Extract_31_0, Bv64.Extract_15_0, Bv64.Extract_7_0, Bv1.Neg, Bv1.Add, Bv1.Sub, Bv1.Mul, Bv1.UDiv, Bv1.UMod, Bv1.SDiv, Bv1.SMod, Bv1.Not, Bv1.And, Bv1.Or, Bv1.Xor, Bv1.Shl, Bv1.UShr, Bv1.SShr, Bv1.ULt, Bv1.ULe, Bv1.UGt, Bv1.UGe, Bv1.SLt, Bv1.SLe, Bv1.SGt, Bv1.SGe, Bv1.SNegOverflow, Bv1.SAddOverflow, Bv1.SSubOverflow, Bv1.SMulOverflow, Bv1.SDivOverflow, Bv1.UNegOverflow, Bv1.UAddOverflow, Bv1.USubOverflow, Bv1.UMulOverflow, Bv8.Neg, Bv8.Add, Bv8.Sub, Bv8.Mul, Bv8.UDiv, Bv8.UMod, Bv8.SDiv, Bv8.SMod, Bv8.Not, Bv8.And, Bv8.Or, Bv8.Xor, Bv8.Shl, Bv8.UShr, Bv8.SShr, Bv8.ULt, Bv8.ULe, Bv8.UGt, Bv8.UGe, Bv8.SLt, Bv8.SLe, Bv8.SGt, Bv8.SGe, Bv8.SNegOverflow, Bv8.SAddOverflow, Bv8.SSubOverflow, Bv8.SMulOverflow, Bv8.SDivOverflow, Bv8.UNegOverflow, Bv8.UAddOverflow, Bv8.USubOverflow, Bv8.UMulOverflow, Bv16.Neg, Bv16.Add, Bv16.Sub, Bv16.Mul, Bv16.UDiv, Bv16.UMod, Bv16.SDiv, Bv16.SMod, Bv16.Not, Bv16.And, Bv16.Or, Bv16.Xor, Bv16.Shl, Bv16.UShr, Bv16.SShr, Bv16.ULt, Bv16.ULe, Bv16.UGt, Bv16.UGe, Bv16.SLt, Bv16.SLe, Bv16.SGt, Bv16.SGe, Bv16.SNegOverflow, Bv16.SAddOverflow, Bv16.SSubOverflow, Bv16.SMulOverflow, Bv16.SDivOverflow, Bv16.UNegOverflow, Bv16.UAddOverflow, Bv16.USubOverflow, Bv16.UMulOverflow, Bv32.Neg, Bv32.Add, Bv32.Sub, Bv32.Mul, Bv32.UDiv, Bv32.UMod, Bv32.SDiv, Bv32.SMod, Bv32.Not, Bv32.And, Bv32.Or, Bv32.Xor, Bv32.Shl, Bv32.UShr, Bv32.SShr, Bv32.ULt, Bv32.ULe, Bv32.UGt, Bv32.UGe, Bv32.SLt, Bv32.SLe, Bv32.SGt, Bv32.SGe, Bv32.SNegOverflow, Bv32.SAddOverflow, Bv32.SSubOverflow, Bv32.SMulOverflow, Bv32.SDivOverflow, Bv32.UNegOverflow, Bv32.UAddOverflow, Bv32.USubOverflow, Bv32.UMulOverflow, Bv64.Neg, Bv64.Add, Bv64.Sub, Bv64.Mul, Bv64.UDiv, Bv64.UMod, Bv64.SDiv, Bv64.SMod, Bv64.Not, Bv64.And, Bv64.Or, Bv64.Xor, Bv64.Shl, Bv64.UShr, Bv64.SShr, Bv64.ULt, Bv64.ULe, Bv64.UGt, Bv64.UGe, Bv64.SLt, Bv64.SLe, Bv64.SGt, Bv64.SGe, Bv64.SNegOverflow, Bv64.SAddOverflow, Bv64.SSubOverflow, Bv64.SMulOverflow, Bv64.SDivOverflow, Bv64.UNegOverflow, Bv64.UAddOverflow, Bv64.USubOverflow, Bv64.UMulOverflow, Bv128.Neg, Bv128.Add, Bv128.Sub, Bv128.Mul, Bv128.UDiv, Bv128.UMod, Bv128.SDiv, Bv128.SMod, Bv128.Not, Bv128.And, Bv128.Or, Bv128.Xor, Bv128.Shl, Bv128.UShr, Bv128.SShr, Bv128.ULt, Bv128.ULe, Bv128.UGt, Bv128.UGe, Bv128.SLt, Bv128.SLe, Bv128.SGt, Bv128.SGe, Bv128.SNegOverflow, Bv128.SAddOverflow, Bv128.SSubOverflow, Bv128.SMulOverflow, Bv128.SDivOverflow, Bv128.UNegOverflow, Bv128.UAddOverflow, Bv128.USubOverflow, Bv128.UMulOverflow, Bv1.SafeAdd, Bv1.SafeSub, Bv1.SafeMul, Bv1.SafeNeg, Bv1.SafeUAdd, Bv1.SafeUSub, Bv1.SafeUMul, Bv1.SafeUNeg, Bv8.SafeAdd, Bv8.SafeSub, Bv8.SafeMul, Bv8.SafeNeg, Bv8.SafeUAdd, Bv8.SafeUSub, Bv8.SafeUMul, Bv8.SafeUNeg, Bv16.SafeAdd, Bv16.SafeSub, Bv16.SafeMul, Bv16.SafeNeg, Bv16.SafeUAdd, Bv16.SafeUSub, Bv16.SafeUMul, Bv16.SafeUNeg, Bv32.SafeAdd, Bv32.SafeSub, Bv32.SafeMul, Bv32.SafeNeg, Bv32.SafeUAdd, Bv32.SafeUSub, Bv32.SafeUMul, Bv32.SafeUNeg, Bv64.SafeAdd, Bv64.SafeSub, Bv64.SafeMul, Bv64.SafeNeg, Bv64.SafeUAdd, Bv64.SafeUSub, Bv64.SafeUMul, Bv64.SafeUNeg, Bv128.SafeAdd, Bv128.SafeSub, Bv128.SafeMul, Bv128.SafeNeg, Bv128.SafeUAdd, Bv128.SafeUSub, Bv128.SafeUMul, Bv128.SafeUNeg, Bv1.SafeSDiv, Bv1.SafeSMod, Bv8.SafeSDiv, Bv8.SafeSMod, Bv16.SafeSDiv, Bv16.SafeSMod, Bv32.SafeSDiv, Bv32.SafeSMod, Bv64.SafeSDiv, Bv64.SafeSMod, Bv128.SafeSDiv, Bv128.SafeSMod, CpStr.Length, CpStr.Concat, CpStr.Substr, CpStr.At, CpStr.IndexOf, CpStr.Contains, CpStr.PrefixOf, CpStr.SuffixOf, CpStr.Replace, CpStr.Lt, CpStr.Le, CpStr.ToCode, CpStr.FromCode, CpStr.ToInt, CpStr.FromInt, U16Str.Length, U16Str.Concat, U16Str.Substr, U16Str.At, U16Str.IndexOf, U16Str.Contains, U16Str.PrefixOf, U16Str.SuffixOf, U16Str.Replace, U16Str.Lt, U16Str.Le, U16Str.ToCode, U16Str.FromCode, U16Str.ToInt, U16Str.FromInt, U8Str.Length, U8Str.Concat, U8Str.Substr, U8Str.At, U8Str.IndexOf, U8Str.Contains, U8Str.PrefixOf, U8Str.SuffixOf, U8Str.Replace, U8Str.Lt, U8Str.Le, U8Str.ToCode, U8Str.FromCode, U8Str.ToInt, U8Str.FromInt, U32Str.Length, U32Str.Concat, U32Str.Substr, U32Str.At, U32Str.IndexOf, U32Str.Contains, U32Str.PrefixOf, U32Str.SuffixOf, U32Str.Replace, U32Str.Lt, U32Str.Le, U32Str.ToCode, U32Str.FromCode, U32Str.ToInt, U32Str.FromInt, Str.Scalar, CpStr.Scalar, U32Str.Scalar, CpStr.InSmt, U32Str.InSmt, CpStr.EscOnly, Str.Ascii, CpStr.Ascii, U16Str.Ascii, U8Str.Ascii, U32Str.Ascii, Str.Latin1, CpStr.Latin1, U16Str.Latin1, U32Str.Latin1, Str.NoAstralHigh, CpStr.NoAstralHigh, U16Str.NoAstralHigh, Str.NoPairing, CpStr.NoPairing, U16Str.WfUtf16, U8Str.WfUtf8, U8Str.WfUtf8Pass, U32Str.FitsU16, U32Str.FitsCp, Str.WidenCp, U8Str.WidenU16, U16Str.WidenU32, CpStr.WidenU32, CpStr.CastSmt, U16Str.CastU8, U32Str.CastU16, U32Str.CastCp, CpStr.EncodeUtf16, U16Str.DecodeUtf16, CpStr.EncodeUtf8, CpStr.EncodeUtf8Pass, CpStr.EncodeUtf8Esc, U8Str.DecodeUtf8, U8Str.DecodeUtf8Pass, U8Str.DecodeUtf8Esc, Fp64.Add, Fp64.Sub, Fp64.Mul, Fp64.Div, Fp64.TruncRem, Fp64.Neg, Fp64.Lt, Fp64.Le, Fp64.Gt, Fp64.Ge, Fp64.Eq, Fp32.Add, Fp32.Sub, Fp32.Mul, Fp32.Div, Fp32.TruncRem, Fp32.Neg, Fp32.Lt, Fp32.Le, Fp32.Gt, Fp32.Ge, Fp32.Eq, Fp32.ToFp64, Fp64.ToFp32, Fp64.OfBv32, Fp64.OfBv64, Fp32.OfBv32, Fp32.OfBv64, Fp64.ToBv32Sat, Fp64.ToBv64Sat, Fp32.ToBv32Sat, Fp32.ToBv64Sat, LaurelResolutionErrorPlaceholder$Elim, MkLaurelResolutionErrorPlaceholder, isMkLaurelResolutionErrorPlaceholder, Float#IsNotSupportedYet$Elim, MkFloat64IsNotSupportedYet, isMkFloat64IsNotSupportedYet, LaurelUnit$Elim, MkLaurelUnit, LaurelUnit..isMkLaurelUnit, $MapEntry$Elim, $MapAbsent, $MapPresent, $MapEntry..is$MapAbsent, $MapEntry..is$MapPresent, $MapEntry..value, $MapEntry..value!, NullableRef$Elim, Null, NonNull, NullableRef..isNull, NullableRef..isNonNull, NullableRef..value, NullableRef..value!] Cannot infer the type of this operation: `f`
#end

/-! ## A procedure name colliding with a non-procedure definition is a duplicate

Overloading only relaxes the duplicate-name rule for two *procedures* with
non-conflicting signatures. A procedure sharing its name with a composite type
(any non-procedure definition) still collides — this exercises the
`nameTaken && existing.isEmpty` arm of `preRegisterStaticProcedure`. -/

#eval testLaurelResolution <|
#strata
program Laurel;
composite foo {}
procedure foo(x: int) opaque { };
//        ^^^ error: Duplicate definition 'foo' is already defined in this scope
// current cortex-resolve: missing L3 error: Duplicate definition 'foo' is already defined in this scope
#end

/-! ## Overloads differing only in return type still conflict

Only parameter types participate in a signature. Two procedures with the same
name and the same parameter types conflict even when their return types differ,
so overloads cannot be distinguished by return type alone. -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure f(x: int) returns (r: int) opaque { };
procedure f(x: int) returns (r: bool) opaque { };
//        ^ error: Duplicate definition 'f' is already defined in this scope
// current cortex-resolve: missing L3 error: Duplicate definition 'f' is already defined in this scope
#end

/-! ## An `Unknown`-typed argument does not make an overloaded call ambiguous

When an argument synthesizes to `.Unknown` (here an untyped hole `<?>`), overload
selection is meaningless — `.Unknown` is a consistent subtype of every parameter
type, so every candidate would "accept" it. The call must therefore *not* report
a spurious ambiguity; the result is treated as `Unknown` and the only diagnostics
are those the argument itself raises (a bare hole raises none). Same behavior for
`f(undefined_id)` and `f(if b then <?> else <?>)`. -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure f(x: int) returns (r: int) opaque ensures r == x;
procedure f(x: bool) returns (r: bool) opaque ensures r == x;
procedure caller() opaque {
  var a: int := f(<?>)
};
// current cortex-resolve: extra L5 strata-bug: cannot translate Unknown type to Core
// current cortex-resolve: extra L5 strata-bug: cannot translate Unknown type to Core
#end

/-! ## A uniquely selected GENERIC overload still has its type arguments inferred

Overloading must not change whether a type argument is inferred or reported. `T`
appears only in the result here, so nothing at the call determines it and the
unannotated `var x` does not either — exactly the situation the non-overloaded
form reports. The selected overload therefore goes through the same generic
inference and completeness check as a single definition would, instead of
reporting its raw declared `T`. -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure choose<T>(tag: int) returns (r: T) opaque;
procedure choose<T>(tag: bool) returns (r: T) opaque;
procedure test() opaque {
  var x := choose(0)
//         ^^^^^^^^^ error: cannot infer type argument 'T' of 'choose'
};
// current cortex-resolve: missing L5 error: cannot infer type argument 'T' of 'choose'
#end

/-! ## Same when the overload set mixes a generic with a monomorphic procedure

The defect was never specific to generic-versus-generic: what matters is that the
*selected* candidate is generic. `pick<T>` is chosen here over the monomorphic
`pick(bool)`, and its `T` is undetermined. -/

#eval testLaurelResolution <|
#strata
program Laurel;
datatype Box<T> { MkBox(v: T) }
procedure pick<T>(x: int) returns (r: Box<T>) opaque;
procedure pick(x: bool) returns (r: int) opaque;
procedure caller() opaque {
  var b := pick(1)
//         ^^^^^^^ error: cannot infer type argument 'T' of 'pick'
};
// current cortex-resolve: missing L6 error: cannot infer type argument 'T' of 'pick'
// current cortex-resolve: extra L3 strata-bug: generic type application reached Core translation (not monomorphized): unsupported generic type, or a type position missing from MonomorphizeComposites
#end

/-! ## An annotation determines the type argument of an overloaded generic

The companion positive case: the same overload pair with an annotation that does
determine `T`. `Box<int>` is matched against the selected overload's declared
`Box<T>` from the return position, binding `T ↦ int`, so the call resolves with
no diagnostic. Without that return-position binding on the overload path this
would report "cannot infer" — the completeness check has no other source for
a type argument that appears only in the result. -/

#eval testLaurelResolution <|
#strata
program Laurel;
datatype Box<T> { MkBox(v: T) }
procedure pick<T>(x: int) returns (r: Box<T>) opaque;
procedure pick(x: bool) returns (r: int) opaque;
procedure caller() opaque {
  var b: Box<int> := pick(1)
};
#end

/-! ## External procedures cannot be overloaded -/

#eval testLaurelResolution <|
#strata
program Laurel;
procedure foo(x: int) external;
procedure foo(x: bool) opaque { };
//        ^^^ error: A set of procedure overloads must not have any external procedures
// current cortex-resolve: missing L3 error: A set of procedure overloads must not have any external procedures
#end
