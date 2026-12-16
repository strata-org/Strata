/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import StrataLaurel.Tests.Util.TestLaurel

open StrataTest.Util
open Strata

/-!
## A hole must not hide a sibling operand's type error

Overload selection runs on argument types, and `Unknown` (an untyped hole `<?>`, an
undefined identifier, …) is a consistent subtype of *every* parameter type. So an
`Unknown` argument can never rule an overload out, and it matches all of them —
which is why `Synth.staticCall` suppresses its "no overload matches" / "ambiguous
call" diagnostics when a hole is involved: the report would either be spurious or
pile on top of an error the argument already reported for itself.

The suppression has to ask whether the hole is *why* selection failed, not merely
whether one is present. A concrete argument that no candidate accepts rules out
every overload on its own, whether or not a hole sits beside it — so `culpritArg`
checks for exactly that, and only a blameless hole silences the report.

`$eq`/`$neq` need matching care in `InferHoleTypes`. `CoreDefinitionsForLaurel`
declares them `procedure $eq<T>(x: T, y: T) : bool external`, so both slots are the
same `T`. Their operands must agree, which makes the first non-hole sibling a sound
guess also where the call records no usable instantiation, as `x == <?>` at a caller's
type variable — so `calleeParamTypes` declines for these two names and
`unresolvedOperatorArgType` supplies it, letting `<?> == "hello"` infer `string`; the
general rule for a generic callee types a slot that mentions a type variable at the
instantiation resolution records on the call, and blanks it where there is none.
-/

-- Baseline, no hole: the operator reports.
#eval testLaurelResolution <|
#strata
program Laurel;
procedure baseline() opaque {
  var y: int := 1 + "hello"
//              ^^^^^^^^^^^ error: no overload of '$add' matches the argument types
};
// current cortex-resolve: missing L3 error: no overload of '$add' matches the argument types
// current cortex-resolve: extra L1 error: procedure baseline: Function names: #[Int.Add, Int.Sub, Int.Mul, Int.Div, Int.SafeDiv, Int.Mod, Int.SafeMod, Int.DivT, Int.SafeDivT, Int.ModT, Int.SafeModT, Int.Neg, Int.Lt, Int.Le, Int.Gt, Int.Ge, Real.Add, Real.Sub, Real.Mul, Real.Div, Real.Neg, Real.Lt, Real.Le, Real.Gt, Real.Ge, Bool.And, Bool.Or, Bool.Implies, Bool.Equiv, Bool.Not, Str.Length, Str.Concat, Str.Substr, Str.ToRegEx, Str.InRegEx, Str.PrefixOf, Str.SuffixOf, Str.Contains, Str.IndexOf, Str.Replace, Str.At, Str.Lt, Str.Le, Str.ToCode, Str.FromCode, Str.FromInt, Str.ToInt, Re.All, Re.AllChar, Re.Range, Re.Concat, Re.Star, Re.Plus, Re.Loop, Re.Union, Re.Inter, Re.Comp, Re.None, mapConst, select, update, Map.split, Map.sepConj, Map.sepImp, Set.empty, Set.contains, Set#diff, Set.insert, Set.remove, Set.union, Set.intersect, Set.difference, Sequence.length, Sequence.empty, Sequence.append, Sequence.select, Sequence.select!, Sequence.build, Sequence.update, Sequence.update!, Sequence.contains, Sequence.take, Sequence.take!, Sequence.drop, Sequence.drop!, Triggers.empty, Triggers.addGroup, TriggerGroup.empty, TriggerGroup.addTrigger, Bv8.Concat, Bv16.Concat, Bv32.Concat, Bv1.ToUInt, Bv8.ToUInt, Bv16.ToUInt, Bv32.ToUInt, Bv64.ToUInt, Bv128.ToUInt, Bv1.ToInt, Bv8.ToInt, Bv16.ToInt, Bv32.ToInt, Bv64.ToInt, Bv128.ToInt, Int.ToBv1, Int.ToBv8, Int.ToBv16, Int.ToBv32, Int.ToBv64, Int.ToBv128, Bv8.Extract_7_7, Bv16.Extract_15_15, Bv16.Extract_7_0, Bv32.Extract_31_31, Bv32.Extract_15_0, Bv32.Extract_7_0, Bv64.Extract_31_0, Bv64.Extract_15_0, Bv64.Extract_7_0, Bv1.Neg, Bv1.Add, Bv1.Sub, Bv1.Mul, Bv1.UDiv, Bv1.UMod, Bv1.SDiv, Bv1.SMod, Bv1.Not, Bv1.And, Bv1.Or, Bv1.Xor, Bv1.Shl, Bv1.UShr, Bv1.SShr, Bv1.ULt, Bv1.ULe, Bv1.UGt, Bv1.UGe, Bv1.SLt, Bv1.SLe, Bv1.SGt, Bv1.SGe, Bv1.SNegOverflow, Bv1.SAddOverflow, Bv1.SSubOverflow, Bv1.SMulOverflow, Bv1.SDivOverflow, Bv1.UNegOverflow, Bv1.UAddOverflow, Bv1.USubOverflow, Bv1.UMulOverflow, Bv8.Neg, Bv8.Add, Bv8.Sub, Bv8.Mul, Bv8.UDiv, Bv8.UMod, Bv8.SDiv, Bv8.SMod, Bv8.Not, Bv8.And, Bv8.Or, Bv8.Xor, Bv8.Shl, Bv8.UShr, Bv8.SShr, Bv8.ULt, Bv8.ULe, Bv8.UGt, Bv8.UGe, Bv8.SLt, Bv8.SLe, Bv8.SGt, Bv8.SGe, Bv8.SNegOverflow, Bv8.SAddOverflow, Bv8.SSubOverflow, Bv8.SMulOverflow, Bv8.SDivOverflow, Bv8.UNegOverflow, Bv8.UAddOverflow, Bv8.USubOverflow, Bv8.UMulOverflow, Bv16.Neg, Bv16.Add, Bv16.Sub, Bv16.Mul, Bv16.UDiv, Bv16.UMod, Bv16.SDiv, Bv16.SMod, Bv16.Not, Bv16.And, Bv16.Or, Bv16.Xor, Bv16.Shl, Bv16.UShr, Bv16.SShr, Bv16.ULt, Bv16.ULe, Bv16.UGt, Bv16.UGe, Bv16.SLt, Bv16.SLe, Bv16.SGt, Bv16.SGe, Bv16.SNegOverflow, Bv16.SAddOverflow, Bv16.SSubOverflow, Bv16.SMulOverflow, Bv16.SDivOverflow, Bv16.UNegOverflow, Bv16.UAddOverflow, Bv16.USubOverflow, Bv16.UMulOverflow, Bv32.Neg, Bv32.Add, Bv32.Sub, Bv32.Mul, Bv32.UDiv, Bv32.UMod, Bv32.SDiv, Bv32.SMod, Bv32.Not, Bv32.And, Bv32.Or, Bv32.Xor, Bv32.Shl, Bv32.UShr, Bv32.SShr, Bv32.ULt, Bv32.ULe, Bv32.UGt, Bv32.UGe, Bv32.SLt, Bv32.SLe, Bv32.SGt, Bv32.SGe, Bv32.SNegOverflow, Bv32.SAddOverflow, Bv32.SSubOverflow, Bv32.SMulOverflow, Bv32.SDivOverflow, Bv32.UNegOverflow, Bv32.UAddOverflow, Bv32.USubOverflow, Bv32.UMulOverflow, Bv64.Neg, Bv64.Add, Bv64.Sub, Bv64.Mul, Bv64.UDiv, Bv64.UMod, Bv64.SDiv, Bv64.SMod, Bv64.Not, Bv64.And, Bv64.Or, Bv64.Xor, Bv64.Shl, Bv64.UShr, Bv64.SShr, Bv64.ULt, Bv64.ULe, Bv64.UGt, Bv64.UGe, Bv64.SLt, Bv64.SLe, Bv64.SGt, Bv64.SGe, Bv64.SNegOverflow, Bv64.SAddOverflow, Bv64.SSubOverflow, Bv64.SMulOverflow, Bv64.SDivOverflow, Bv64.UNegOverflow, Bv64.UAddOverflow, Bv64.USubOverflow, Bv64.UMulOverflow, Bv128.Neg, Bv128.Add, Bv128.Sub, Bv128.Mul, Bv128.UDiv, Bv128.UMod, Bv128.SDiv, Bv128.SMod, Bv128.Not, Bv128.And, Bv128.Or, Bv128.Xor, Bv128.Shl, Bv128.UShr, Bv128.SShr, Bv128.ULt, Bv128.ULe, Bv128.UGt, Bv128.UGe, Bv128.SLt, Bv128.SLe, Bv128.SGt, Bv128.SGe, Bv128.SNegOverflow, Bv128.SAddOverflow, Bv128.SSubOverflow, Bv128.SMulOverflow, Bv128.SDivOverflow, Bv128.UNegOverflow, Bv128.UAddOverflow, Bv128.USubOverflow, Bv128.UMulOverflow, Bv1.SafeAdd, Bv1.SafeSub, Bv1.SafeMul, Bv1.SafeNeg, Bv1.SafeUAdd, Bv1.SafeUSub, Bv1.SafeUMul, Bv1.SafeUNeg, Bv8.SafeAdd, Bv8.SafeSub, Bv8.SafeMul, Bv8.SafeNeg, Bv8.SafeUAdd, Bv8.SafeUSub, Bv8.SafeUMul, Bv8.SafeUNeg, Bv16.SafeAdd, Bv16.SafeSub, Bv16.SafeMul, Bv16.SafeNeg, Bv16.SafeUAdd, Bv16.SafeUSub, Bv16.SafeUMul, Bv16.SafeUNeg, Bv32.SafeAdd, Bv32.SafeSub, Bv32.SafeMul, Bv32.SafeNeg, Bv32.SafeUAdd, Bv32.SafeUSub, Bv32.SafeUMul, Bv32.SafeUNeg, Bv64.SafeAdd, Bv64.SafeSub, Bv64.SafeMul, Bv64.SafeNeg, Bv64.SafeUAdd, Bv64.SafeUSub, Bv64.SafeUMul, Bv64.SafeUNeg, Bv128.SafeAdd, Bv128.SafeSub, Bv128.SafeMul, Bv128.SafeNeg, Bv128.SafeUAdd, Bv128.SafeUSub, Bv128.SafeUMul, Bv128.SafeUNeg, Bv1.SafeSDiv, Bv1.SafeSMod, Bv8.SafeSDiv, Bv8.SafeSMod, Bv16.SafeSDiv, Bv16.SafeSMod, Bv32.SafeSDiv, Bv32.SafeSMod, Bv64.SafeSDiv, Bv64.SafeSMod, Bv128.SafeSDiv, Bv128.SafeSMod, CpStr.Length, CpStr.Concat, CpStr.Substr, CpStr.At, CpStr.IndexOf, CpStr.Contains, CpStr.PrefixOf, CpStr.SuffixOf, CpStr.Replace, CpStr.Lt, CpStr.Le, CpStr.ToCode, CpStr.FromCode, CpStr.ToInt, CpStr.FromInt, U16Str.Length, U16Str.Concat, U16Str.Substr, U16Str.At, U16Str.IndexOf, U16Str.Contains, U16Str.PrefixOf, U16Str.SuffixOf, U16Str.Replace, U16Str.Lt, U16Str.Le, U16Str.ToCode, U16Str.FromCode, U16Str.ToInt, U16Str.FromInt, U8Str.Length, U8Str.Concat, U8Str.Substr, U8Str.At, U8Str.IndexOf, U8Str.Contains, U8Str.PrefixOf, U8Str.SuffixOf, U8Str.Replace, U8Str.Lt, U8Str.Le, U8Str.ToCode, U8Str.FromCode, U8Str.ToInt, U8Str.FromInt, U32Str.Length, U32Str.Concat, U32Str.Substr, U32Str.At, U32Str.IndexOf, U32Str.Contains, U32Str.PrefixOf, U32Str.SuffixOf, U32Str.Replace, U32Str.Lt, U32Str.Le, U32Str.ToCode, U32Str.FromCode, U32Str.ToInt, U32Str.FromInt, Str.Scalar, CpStr.Scalar, U32Str.Scalar, CpStr.InSmt, U32Str.InSmt, CpStr.EscOnly, Str.Ascii, CpStr.Ascii, U16Str.Ascii, U8Str.Ascii, U32Str.Ascii, Str.Latin1, CpStr.Latin1, U16Str.Latin1, U32Str.Latin1, Str.NoAstralHigh, CpStr.NoAstralHigh, U16Str.NoAstralHigh, Str.NoPairing, CpStr.NoPairing, U16Str.WfUtf16, U8Str.WfUtf8, U8Str.WfUtf8Pass, U32Str.FitsU16, U32Str.FitsCp, Str.WidenCp, U8Str.WidenU16, U16Str.WidenU32, CpStr.WidenU32, CpStr.CastSmt, U16Str.CastU8, U32Str.CastU16, U32Str.CastCp, CpStr.EncodeUtf16, U16Str.DecodeUtf16, CpStr.EncodeUtf8, CpStr.EncodeUtf8Pass, CpStr.EncodeUtf8Esc, U8Str.DecodeUtf8, U8Str.DecodeUtf8Pass, U8Str.DecodeUtf8Esc, Fp64.Add, Fp64.Sub, Fp64.Mul, Fp64.Div, Fp64.TruncRem, Fp64.Neg, Fp64.Lt, Fp64.Le, Fp64.Gt, Fp64.Ge, Fp64.Eq, Fp32.Add, Fp32.Sub, Fp32.Mul, Fp32.Div, Fp32.TruncRem, Fp32.Neg, Fp32.Lt, Fp32.Le, Fp32.Gt, Fp32.Ge, Fp32.Eq, Fp32.ToFp64, Fp64.ToFp32, Fp64.OfBv32, Fp64.OfBv64, Fp32.OfBv32, Fp32.OfBv64, Fp64.ToBv32Sat, Fp64.ToBv64Sat, Fp32.ToBv32Sat, Fp32.ToBv64Sat, LaurelResolutionErrorPlaceholder$Elim, MkLaurelResolutionErrorPlaceholder, isMkLaurelResolutionErrorPlaceholder, Float#IsNotSupportedYet$Elim, MkFloat64IsNotSupportedYet, isMkFloat64IsNotSupportedYet, LaurelUnit$Elim, MkLaurelUnit, LaurelUnit..isMkLaurelUnit, $MapEntry$Elim, $MapAbsent, $MapPresent, $MapEntry..is$MapAbsent, $MapEntry..is$MapPresent, $MapEntry..value, $MapEntry..value!, NullableRef$Elim, Null, NonNull, NullableRef..isNull, NullableRef..isNonNull, NullableRef..value, NullableRef..value!] Cannot infer the type of this operation: `$add`
#end

-- With a hole beside the offending operand, the operator still reports: `"hello"`
-- is rejected by every overload of `$add` on its own, so the hole is not to blame.
#eval testLaurelResolution <|
#strata
program Laurel;
procedure holeBesideWrongOperand() opaque {
  var y: int := <?> + "hello"
//              ^^^^^^^^^^^^^ error: no overload of '$add' matches the argument types
};
// current cortex-resolve: missing L3 error: no overload of '$add' matches the argument types
// current cortex-resolve: extra L3 strata-bug: cannot translate Unknown type to Core
// current cortex-resolve: extra L3 strata-bug: cannot translate Unknown type to Core
#end

-- A hole beside a *compatible* operand must stay silent and still select the `int`
-- overload, so `InferHoleTypes` can read its parameter types and type the hole.
-- This is what the suppression exists to protect.
#eval testLaurelResolution <|
#strata
program Laurel;
procedure holeBesideCompatibleOperand() opaque {
  var y: int := 1 + <?>;
  check y == y
};
#end

-- A hole compared against a string takes the sibling's type, so this is an
-- unknown *string* rather than an `int`/`string` mismatch reported as a bug.
#eval testLaurelResolution <|
#strata
program Laurel;
procedure holeComparedToString(s: string) opaque {
  assume <?> == s;
  check true
};
#end

/-! ## A hole in a GENERIC callee's slot

The rule above blanks only the slots whose declared type mentions a type variable the call does
not instantiate, which is what lets a hole in a *concrete* slot of a partly-generic signature
still be typed. Both halves need pinning, because they fail in opposite directions: blanking
every slot turns the first case into "could not infer type", and blanking none makes the second
report Core's internal `$hole_N$asFunction` instead of a user-level error.

`InferHoleTypes` should be part of Laurel resolution. Typing a hole from its context is a
resolution question, and "this hole has no type to take" is the same question answered
negatively. It is not done there today: `inferHoleTypesPass` runs in the lowering pipeline, so
`resolve` says nothing about holes either way. That is why BOTH cases below run the full
pipeline under `testLaurelExecution` — on `testLaurelResolution` neither can fail, the
rejecting one because its diagnostic is never emitted and the accepting one because the pass
whose output it describes never runs. Moving the pass into resolution would let both use
`testLaurelResolution` and mean something.

Only the ACCEPTING case runs: it marks an `entry`, so the typed hole is also executed. The
other is verification-only because it pins a REJECTION — `could not infer type` comes out of
`inferHoleTypesPass` during Laurel→Core, so the Core path stops there, and the standalone Laurel
interpreter never runs that pass at all and so would report nothing while the annotation waited
to fire. -/

-- A hole in the `int` slot of `f<T>(x: int, y: T)`: concrete, so it is typed from the
-- parameter and the program resolves. On the full pipeline, so that blanking every slot in
-- `InferHoleTypes` would actually break it.
#eval testLaurelExecution {} <|
#strata
program Laurel;
procedure f<T>(x: int, y: T) opaque;
procedure holeInConcreteSlotOfGenericCallee() entry opaque {
  var b: bool := true;
  f(<?>, b);
  check 1 == 1
};
// current cortex-verify: fails Cortex lowering failed: CheckerInputs: a variable is declared at a type with a type variable
// current cortex-interpret: fails 'holeInConcreteSlotOfGenericCallee': a call to 'f', which has no body to run (diagnostics: [the interpreter fails here: a call to 'f', which has no body to run])
// current cortex-cfg: fails translation to Core with CFG bodies failed: CheckerInputs: a variable is declared at a type with a type variable
#end

-- A hole in the `T` slot has nothing to take a type from — `T` is uninstantiated at
-- hole-typing time — so it is reported as a user-level inference failure.
-- Verification-only: the annotated rejection comes from `inferHoleTypesPass` (Laurel→Core),
-- which neither interpreter path can report — see the note above.
#eval testLaurelExecution { skipCoreInterpreter := true, skipLaurelInterpreter := true } <|
#strata
program Laurel;
procedure f<T>(x: int, y: T) opaque;
procedure holeInGenericSlot() opaque {
  f(1, <?>);
//     ^^^ error: could not infer type
  check 1 == 1
};
// current cortex-verify: fails Laurel to Cortex translation failed: [cannot translate Unknown type to Core, cannot translate Unknown type to Core]
#end
