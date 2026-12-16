/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import StrataLaurel.Tests.Util.TestLaurel
open StrataTest.Util
open Strata

/-! A constrained field read recovers its range in a LOOP INVARIANT.

    `ConstrainedTypeElim` restates a constrained field's range at each read as a
    value-block `{ assume T$constraint(read); read }`, which covers body and
    postcondition positions. A loop invariant must stay a proposition -- Core
    invariants cannot carry statements, and `LiftImperativeExpressions` deliberately
    refuses to hoist out of a spec position under a binder -- so the block cannot work
    there.

    What makes the invariant below provable is the per-field axiom the same pass
    emits, `forall (o: T) { o#f } => T$constraint(o#f)`, as an `invokeOn` trigger plus
    `ensures` on a generated `$fieldConstraint_T_f`. Being a proposition it holds in
    every position the value-block cannot reach -- a loop invariant here, and across a
    call, where a caller of a transparent procedure sees the body as an expression.

    The negative twin is what makes this non-vacuous: the axiom supplies the field's
    declared range and nothing beyond it, so a strictly stronger claim must still
    fail. -/
#eval testLaurelVerification <|
#strata
program Laurel;
constrained natInv = x: int where x >= 0 witness 0
composite CtrInv {
  var n: natInv
}
procedure invariantReadGap(c: CtrInv)
  opaque
{
  var i: int := 0;
  while (i < 1)
    invariant c#n >= 0
  {
    i := i + 1
  };
  check i >= 0
};

// Must-fail twin: `natInv` bounds `n` below, not above.
procedure invariantReadNoUpperBound(c: CtrInv)
  opaque
{
  var i: int := 0;
  while (i < 1)
    invariant c#n <= 100
//            ^^^^^^^^^^ error: loop invariant 0 on entry could not be proved
  {
    i := i + 1
  };
  check i >= 0
};
// current cortex-verify: fails Core verification failed: <#strata>(#-#) ❌ Type checking error. Procedure 'invariantReadGap': [invariantReadGap]: in metadata `loopInvariant` of block "$loop_head$#": Function names: #[Int.Add, Int.Sub, Int.Mul, Int.Div, Int.SafeDiv, Int.Mod, Int.SafeMod, Int.DivT, Int.SafeDivT, Int.ModT, Int.SafeModT, Int.Neg, Int.Lt, Int.Le, Int.Gt, Int.Ge, Real.Add, Real.Sub, Real.Mul, Real.Div, Real.Neg, Real.Lt, Real.Le, Real.Gt, Real.Ge, Bool.And, Bool.Or, Bool.Implies, Bool.Equiv, Bool.Not, Str.Length, Str.Concat, Str.Substr, Str.ToRegEx, Str.InRegEx, Str.PrefixOf, Str.SuffixOf, Str.Contains, Str.IndexOf, Str.Replace, Str.At, Str.Lt, Str.Le, Str.ToCode, Str.FromCode, Str.FromInt, Str.ToInt, Re.All, Re.AllChar, Re.Range, Re.Concat, Re.Star, Re.Plus, Re.Loop, Re.Union, Re.Inter, Re.Comp, Re.None, mapConst, select, update, Map.split, Map.sepConj, Map.sepImp, Set.empty, Set.contains, Set#diff, Set.insert, Set.remove, Set.union, Set.intersect, Set.difference, Sequence.length, Sequence.empty, Sequence.append, Sequence.select, Sequence.select!, Sequence.build, Sequence.update, Sequence.update!, Sequence.contains, Sequence.take, Sequence.take!, Sequence.drop, Sequence.drop!, Triggers.empty, Triggers.addGroup, TriggerGroup.empty, TriggerGroup.addTrigger, Bv8.Concat, Bv16.Concat, Bv32.Concat, Bv1.ToUInt, Bv8.ToUInt, Bv16.ToUInt, Bv32.ToUInt, Bv64.ToUInt, Bv128.ToUInt, Bv1.ToInt, Bv8.ToInt, Bv16.ToInt, Bv32.ToInt, Bv64.ToInt, Bv128.ToInt, Int.ToBv1, Int.ToBv8, Int.ToBv16, Int.ToBv32, Int.ToBv64, Int.ToBv128, Bv8.Extract_7_7, Bv16.Extract_15_15, Bv16.Extract_7_0, Bv32.Extract_31_31, Bv32.Extract_15_0, Bv32.Extract_7_0, Bv64.Extract_31_0, Bv64.Extract_15_0, Bv64.Extract_7_0, Bv1.Neg, Bv1.Add, Bv1.Sub, Bv1.Mul, Bv1.UDiv, Bv1.UMod, Bv1.SDiv, Bv1.SMod, Bv1.Not, Bv1.And, Bv1.Or, Bv1.Xor, Bv1.Shl, Bv1.UShr, Bv1.SShr, Bv1.ULt, Bv1.ULe, Bv1.UGt, Bv1.UGe, Bv1.SLt, Bv1.SLe, Bv1.SGt, Bv1.SGe, Bv1.SNegOverflow, Bv1.SAddOverflow, Bv1.SSubOverflow, Bv1.SMulOverflow, Bv1.SDivOverflow, Bv1.UNegOverflow, Bv1.UAddOverflow, Bv1.USubOverflow, Bv1.UMulOverflow, Bv8.Neg, Bv8.Add, Bv8.Sub, Bv8.Mul, Bv8.UDiv, Bv8.UMod, Bv8.SDiv, Bv8.SMod, Bv8.Not, Bv8.And, Bv8.Or, Bv8.Xor, Bv8.Shl, Bv8.UShr, Bv8.SShr, Bv8.ULt, Bv8.ULe, Bv8.UGt, Bv8.UGe, Bv8.SLt, Bv8.SLe, Bv8.SGt, Bv8.SGe, Bv8.SNegOverflow, Bv8.SAddOverflow, Bv8.SSubOverflow, Bv8.SMulOverflow, Bv8.SDivOverflow, Bv8.UNegOverflow, Bv8.UAddOverflow, Bv8.USubOverflow, Bv8.UMulOverflow, Bv16.Neg, Bv16.Add, Bv16.Sub, Bv16.Mul, Bv16.UDiv, Bv16.UMod, Bv16.SDiv, Bv16.SMod, Bv16.Not, Bv16.And, Bv16.Or, Bv16.Xor, Bv16.Shl, Bv16.UShr, Bv16.SShr, Bv16.ULt, Bv16.ULe, Bv16.UGt, Bv16.UGe, Bv16.SLt, Bv16.SLe, Bv16.SGt, Bv16.SGe, Bv16.SNegOverflow, Bv16.SAddOverflow, Bv16.SSubOverflow, Bv16.SMulOverflow, Bv16.SDivOverflow, Bv16.UNegOverflow, Bv16.UAddOverflow, Bv16.USubOverflow, Bv16.UMulOverflow, Bv32.Neg, Bv32.Add, Bv32.Sub, Bv32.Mul, Bv32.UDiv, Bv32.UMod, Bv32.SDiv, Bv32.SMod, Bv32.Not, Bv32.And, Bv32.Or, Bv32.Xor, Bv32.Shl, Bv32.UShr, Bv32.SShr, Bv32.ULt, Bv32.ULe, Bv32.UGt, Bv32.UGe, Bv32.SLt, Bv32.SLe, Bv32.SGt, Bv32.SGe, Bv32.SNegOverflow, Bv32.SAddOverflow, Bv32.SSubOverflow, Bv32.SMulOverflow, Bv32.SDivOverflow, Bv32.UNegOverflow, Bv32.UAddOverflow, Bv32.USubOverflow, Bv32.UMulOverflow, Bv64.Neg, Bv64.Add, Bv64.Sub, Bv64.Mul, Bv64.UDiv, Bv64.UMod, Bv64.SDiv, Bv64.SMod, Bv64.Not, Bv64.And, Bv64.Or, Bv64.Xor, Bv64.Shl, Bv64.UShr, Bv64.SShr, Bv64.ULt, Bv64.ULe, Bv64.UGt, Bv64.UGe, Bv64.SLt, Bv64.SLe, Bv64.SGt, Bv64.SGe, Bv64.SNegOverflow, Bv64.SAddOverflow, Bv64.SSubOverflow, Bv64.SMulOverflow, Bv64.SDivOverflow, Bv64.UNegOverflow, Bv64.UAddOverflow, Bv64.USubOverflow, Bv64.UMulOverflow, Bv128.Neg, Bv128.Add, Bv128.Sub, Bv128.Mul, Bv128.UDiv, Bv128.UMod, Bv128.SDiv, Bv128.SMod, Bv128.Not, Bv128.And, Bv128.Or, Bv128.Xor, Bv128.Shl, Bv128.UShr, Bv128.SShr, Bv128.ULt, Bv128.ULe, Bv128.UGt, Bv128.UGe, Bv128.SLt, Bv128.SLe, Bv128.SGt, Bv128.SGe, Bv128.SNegOverflow, Bv128.SAddOverflow, Bv128.SSubOverflow, Bv128.SMulOverflow, Bv128.SDivOverflow, Bv128.UNegOverflow, Bv128.UAddOverflow, Bv128.USubOverflow, Bv128.UMulOverflow, Bv1.SafeAdd, Bv1.SafeSub, Bv1.SafeMul, Bv1.SafeNeg, Bv1.SafeUAdd, Bv1.SafeUSub, Bv1.SafeUMul, Bv1.SafeUNeg, Bv8.SafeAdd, Bv8.SafeSub, Bv8.SafeMul, Bv8.SafeNeg, Bv8.SafeUAdd, Bv8.SafeUSub, Bv8.SafeUMul, Bv8.SafeUNeg, Bv16.SafeAdd, Bv16.SafeSub, Bv16.SafeMul, Bv16.SafeNeg, Bv16.SafeUAdd, Bv16.SafeUSub, Bv16.SafeUMul, Bv16.SafeUNeg, Bv32.SafeAdd, Bv32.SafeSub, Bv32.SafeMul, Bv32.SafeNeg, Bv32.SafeUAdd, Bv32.SafeUSub, Bv32.SafeUMul, Bv32.SafeUNeg, Bv64.SafeAdd, Bv64.SafeSub, Bv64.SafeMul, Bv64.SafeNeg, Bv64.SafeUAdd, Bv64.SafeUSub, Bv64.SafeUMul, Bv64.SafeUNeg, Bv128.SafeAdd, Bv128.SafeSub, Bv128.SafeMul, Bv128.SafeNeg, Bv128.SafeUAdd, Bv128.SafeUSub, Bv128.SafeUMul, Bv128.SafeUNeg, Bv1.SafeSDiv, Bv1.SafeSMod, Bv8.SafeSDiv, Bv8.SafeSMod, Bv16.SafeSDiv, Bv16.SafeSMod, Bv32.SafeSDiv, Bv32.SafeSMod, Bv64.SafeSDiv, Bv64.SafeSMod, Bv128.SafeSDiv, Bv128.SafeSMod, CpStr.Length, CpStr.Concat, CpStr.Substr, CpStr.At, CpStr.IndexOf, CpStr.Contains, CpStr.PrefixOf, CpStr.SuffixOf, CpStr.Replace, CpStr.Lt, CpStr.Le, CpStr.ToCode, CpStr.FromCode, CpStr.ToInt, CpStr.FromInt, U16Str.Length, U16Str.Concat, U16Str.Substr, U16Str.At, U16Str.IndexOf, U16Str.Contains, U16Str.PrefixOf, U16Str.SuffixOf, U16Str.Replace, U16Str.Lt, U16Str.Le, U16Str.ToCode, U16Str.FromCode, U16Str.ToInt, U16Str.FromInt, U8Str.Length, U8Str.Concat, U8Str.Substr, U8Str.At, U8Str.IndexOf, U8Str.Contains, U8Str.PrefixOf, U8Str.SuffixOf, U8Str.Replace, U8Str.Lt, U8Str.Le, U8Str.ToCode, U8Str.FromCode, U8Str.ToInt, U8Str.FromInt, U32Str.Length, U32Str.Concat, U32Str.Substr, U32Str.At, U32Str.IndexOf, U32Str.Contains, U32Str.PrefixOf, U32Str.SuffixOf, U32Str.Replace, U32Str.Lt, U32Str.Le, U32Str.ToCode, U32Str.FromCode, U32Str.ToInt, U32Str.FromInt, Str.Scalar, CpStr.Scalar, U32Str.Scalar, CpStr.InSmt, U32Str.InSmt, CpStr.EscOnly, Str.Ascii, CpStr.Ascii, U16Str.Ascii, U8Str.Ascii, U32Str.Ascii, Str.Latin1, CpStr.Latin1, U16Str.Latin1, U32Str.Latin1, Str.NoAstralHigh, CpStr.NoAstralHigh, U16Str.NoAstralHigh, Str.NoPairing, CpStr.NoPairing, U16Str.WfUtf16, U8Str.WfUtf8, U8Str.WfUtf8Pass, U32Str.FitsU16, U32Str.FitsCp, Str.WidenCp, U8Str.WidenU16, U16Str.WidenU32, CpStr.WidenU32, CpStr.CastSmt, U16Str.CastU8, U32Str.CastU16, U32Str.CastCp, CpStr.EncodeUtf16, U16Str.DecodeUtf16, CpStr.EncodeUtf8, CpStr.EncodeUtf8Pass, CpStr.EncodeUtf8Esc, U8Str.DecodeUtf8, U8Str.DecodeUtf8Pass, U8Str.DecodeUtf8Esc, $TypeTag$Elim, CtrInv$TypeTag, isCtrInv$TypeTag, LaurelResolutionErrorPlaceholder$Elim, MkLaurelResolutionErrorPlaceholder, isMkLaurelResolutionErrorPlaceholder, Float#IsNotSupportedYet$Elim, MkFloat64IsNotSupportedYet, isMkFloat64IsNotSupportedYet, LaurelUnit$Elim, MkLaurelUnit, LaurelUnit..isMkLaurelUnit, $MapEntry$Elim, $MapAbsent, $MapPresent, $MapEntry..is$MapAbsent, $MapEntry..is$MapPresent, $MapEntry..value, $MapEntry..value!, NullableRef$Elim, Null, NonNull, NullableRef..isNull, NullableRef..isNonNull, NullableRef..value, NullableRef..value!, $Field$Elim, $field$CtrInv.n, is$field$CtrInv.n, $Box$Elim, $NoBox, is$NoBox, $Composite$Elim, $MkComposite, is$MkComposite, $Composite..ref, $Composite..typeTag, $Composite..ref!, $Composite..typeTag!, $Heap$Elim, $MkHeap, is$MkHeap, $Heap..data, $Heap..nextReference, $Heap..data!, $Heap..nextReference!, $tagOfRef] Cannot infer the type of this operation: `$Box..$val$int!`
#end
