/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.EqualitySimplificationConnectives
import Strata.Transform.EqualitySimplificationBvAndNames
import all Strata.Transform.EqualitySimplificationConnectives
import Strata.Languages.Core.CoreOp
import all Strata.Languages.Core.Factory
import Strata.DL.Lambda.FactoryProps
import Strata.Util.StringSplitOn
import Std.Data.String.ToNat
import all Init.Data.Array.Basic

/-! # Core's factory satisfies `BvAndOps`

`bvAndRule_sound` asks of the folding factory that every function with a concrete evaluator
whose name `CoreOp.ofString` reads as a bitvector `and` at width `n` is Core's bitvector `and`
at that width (`BvAndOps`). For Core's factory this is a fact about its names: a name read as
`Bv<n>.And` starts with `Bv`, its second piece on `.` is `And`, and its first piece without
`Bv` reads as `n` (`ofString_eq_bvAnd`). Among the factory's functions with an evaluator only
`Bv1.And`, …, `Bv128.And` have such a name, and each is Core's `and` at its width.

The legacy `String.splitOn` does not reduce on a literal; `String.splitOn_singleton` makes the
split a list split that `simp` computes. This module is a leaf: its per-name check over the
factory is elaborated once.

## Key results

- `bvAndOps_coreFactory` — Core's factory satisfies `BvAndOps`.
-/

namespace Core.EqualitySimplification

open Lambda


/-- A string whose characters after the first two are the decimal digits of `k` reads as `k`
    after dropping two characters. -/
private theorem toNat?_drop_two {s : String} {k : Nat} (h : s.toList.drop 2 = (Nat.repr k).toList) :
    (s.drop 2).toNat? = some k := by
  rw [← String.Slice.toNat?_copy]
  have : (s.drop 2).copy = Nat.repr k := by
    apply String.ext; rw [String.toList_copy_drop]; exact h
  rw [this, Nat.toNat?_repr]

-- `rfl` evaluates the name list of all 472 of Core's functions, which needs a recursion depth of
-- about 2,000; 3,000 leaves room for the factory to grow.
set_option maxRecDepth 3000 in
/-- The names of Core's functions, and which have a concrete evaluator. -/
private theorem factoryPairs :
    WFFactoryArray.toList.map (fun w => (w.func.name.name, w.func.concreteEval.isSome)) = [
    ("Int.Add", true),
    ("Int.Sub", true),
    ("Int.Mul", true),
    ("Int.Div", true),
    ("Int.SafeDiv", true),
    ("Int.Mod", true),
    ("Int.SafeMod", true),
    ("Int.DivT", true),
    ("Int.SafeDivT", true),
    ("Int.ModT", true),
    ("Int.SafeModT", true),
    ("Int.Neg", true),
    ("Int.Lt", true),
    ("Int.Le", true),
    ("Int.Gt", true),
    ("Int.Ge", true),
    ("Real.Add", false),
    ("Real.Sub", false),
    ("Real.Mul", false),
    ("Real.Div", false),
    ("Real.Neg", false),
    ("Real.Lt", false),
    ("Real.Le", false),
    ("Real.Gt", false),
    ("Real.Ge", false),
    ("Bool.And", true),
    ("Bool.Or", true),
    ("Bool.Implies", true),
    ("Bool.Equiv", true),
    ("Bool.Not", true),
    ("Str.Length", true),
    ("Str.Concat", true),
    ("Str.Substr", true),
    ("Str.ToRegEx", false),
    ("Str.InRegEx", false),
    ("Str.PrefixOf", true),
    ("Str.SuffixOf", true),
    ("Str.Contains", true),
    ("Str.IndexOf", true),
    ("Str.Replace", true),
    ("Str.At", true),
    ("Str.Lt", true),
    ("Str.Le", true),
    ("Str.ToCode", true),
    ("Str.FromCode", true),
    ("Str.FromInt", true),
    ("Str.ToInt", true),
    ("Re.All", false),
    ("Re.AllChar", false),
    ("Re.Range", false),
    ("Re.Concat", false),
    ("Re.Star", false),
    ("Re.Plus", false),
    ("Re.Loop", false),
    ("Re.Union", false),
    ("Re.Inter", false),
    ("Re.Comp", false),
    ("Re.None", false),
    ("mapConst", true),
    ("select", true),
    ("update", true),
    ("Map.split", false),
    ("Map.sepConj", false),
    ("Map.sepImp", false),
    ("Set.empty", false),
    ("Set.contains", false),
    ("Set#diff", false),
    ("Set.insert", false),
    ("Set.remove", false),
    ("Set.union", false),
    ("Set.intersect", false),
    ("Set.difference", false),
    ("Sequence.length", true),
    ("Sequence.empty", true),
    ("Sequence.append", true),
    ("Sequence.select", true),
    ("Sequence.select!", true),
    ("Sequence.build", true),
    ("Sequence.update", true),
    ("Sequence.update!", true),
    ("Sequence.contains", true),
    ("Sequence.take", true),
    ("Sequence.take!", true),
    ("Sequence.drop", true),
    ("Sequence.drop!", true),
    ("Triggers.empty", false),
    ("Triggers.addGroup", false),
    ("TriggerGroup.empty", false),
    ("TriggerGroup.addTrigger", false),
    ("Bv8.Concat", false),
    ("Bv16.Concat", false),
    ("Bv32.Concat", false),
    ("Bv1.ToUInt", true),
    ("Bv8.ToUInt", true),
    ("Bv16.ToUInt", true),
    ("Bv32.ToUInt", true),
    ("Bv64.ToUInt", true),
    ("Bv128.ToUInt", true),
    ("Bv1.ToInt", true),
    ("Bv8.ToInt", true),
    ("Bv16.ToInt", true),
    ("Bv32.ToInt", true),
    ("Bv64.ToInt", true),
    ("Bv128.ToInt", true),
    ("Int.ToBv1", true),
    ("Int.ToBv8", true),
    ("Int.ToBv16", true),
    ("Int.ToBv32", true),
    ("Int.ToBv64", true),
    ("Int.ToBv128", true),
    ("Bv8.Extract_7_7", true),
    ("Bv16.Extract_15_15", true),
    ("Bv16.Extract_7_0", true),
    ("Bv32.Extract_31_31", true),
    ("Bv32.Extract_15_0", true),
    ("Bv32.Extract_7_0", true),
    ("Bv64.Extract_31_0", true),
    ("Bv64.Extract_15_0", true),
    ("Bv64.Extract_7_0", true),
    ("Bv1.Neg", true),
    ("Bv1.Add", true),
    ("Bv1.Sub", true),
    ("Bv1.Mul", true),
    ("Bv1.UDiv", true),
    ("Bv1.UMod", true),
    ("Bv1.SDiv", true),
    ("Bv1.SMod", true),
    ("Bv1.Not", true),
    ("Bv1.And", true),
    ("Bv1.Or", true),
    ("Bv1.Xor", true),
    ("Bv1.Shl", true),
    ("Bv1.UShr", true),
    ("Bv1.SShr", true),
    ("Bv1.ULt", true),
    ("Bv1.ULe", true),
    ("Bv1.UGt", true),
    ("Bv1.UGe", true),
    ("Bv1.SLt", true),
    ("Bv1.SLe", true),
    ("Bv1.SGt", true),
    ("Bv1.SGe", true),
    ("Bv1.SNegOverflow", true),
    ("Bv1.SAddOverflow", true),
    ("Bv1.SSubOverflow", true),
    ("Bv1.SMulOverflow", true),
    ("Bv1.SDivOverflow", true),
    ("Bv1.UNegOverflow", true),
    ("Bv1.UAddOverflow", true),
    ("Bv1.USubOverflow", true),
    ("Bv1.UMulOverflow", true),
    ("Bv8.Neg", true),
    ("Bv8.Add", true),
    ("Bv8.Sub", true),
    ("Bv8.Mul", true),
    ("Bv8.UDiv", true),
    ("Bv8.UMod", true),
    ("Bv8.SDiv", true),
    ("Bv8.SMod", true),
    ("Bv8.Not", true),
    ("Bv8.And", true),
    ("Bv8.Or", true),
    ("Bv8.Xor", true),
    ("Bv8.Shl", true),
    ("Bv8.UShr", true),
    ("Bv8.SShr", true),
    ("Bv8.ULt", true),
    ("Bv8.ULe", true),
    ("Bv8.UGt", true),
    ("Bv8.UGe", true),
    ("Bv8.SLt", true),
    ("Bv8.SLe", true),
    ("Bv8.SGt", true),
    ("Bv8.SGe", true),
    ("Bv8.SNegOverflow", true),
    ("Bv8.SAddOverflow", true),
    ("Bv8.SSubOverflow", true),
    ("Bv8.SMulOverflow", true),
    ("Bv8.SDivOverflow", true),
    ("Bv8.UNegOverflow", true),
    ("Bv8.UAddOverflow", true),
    ("Bv8.USubOverflow", true),
    ("Bv8.UMulOverflow", true),
    ("Bv16.Neg", true),
    ("Bv16.Add", true),
    ("Bv16.Sub", true),
    ("Bv16.Mul", true),
    ("Bv16.UDiv", true),
    ("Bv16.UMod", true),
    ("Bv16.SDiv", true),
    ("Bv16.SMod", true),
    ("Bv16.Not", true),
    ("Bv16.And", true),
    ("Bv16.Or", true),
    ("Bv16.Xor", true),
    ("Bv16.Shl", true),
    ("Bv16.UShr", true),
    ("Bv16.SShr", true),
    ("Bv16.ULt", true),
    ("Bv16.ULe", true),
    ("Bv16.UGt", true),
    ("Bv16.UGe", true),
    ("Bv16.SLt", true),
    ("Bv16.SLe", true),
    ("Bv16.SGt", true),
    ("Bv16.SGe", true),
    ("Bv16.SNegOverflow", true),
    ("Bv16.SAddOverflow", true),
    ("Bv16.SSubOverflow", true),
    ("Bv16.SMulOverflow", true),
    ("Bv16.SDivOverflow", true),
    ("Bv16.UNegOverflow", true),
    ("Bv16.UAddOverflow", true),
    ("Bv16.USubOverflow", true),
    ("Bv16.UMulOverflow", true),
    ("Bv32.Neg", true),
    ("Bv32.Add", true),
    ("Bv32.Sub", true),
    ("Bv32.Mul", true),
    ("Bv32.UDiv", true),
    ("Bv32.UMod", true),
    ("Bv32.SDiv", true),
    ("Bv32.SMod", true),
    ("Bv32.Not", true),
    ("Bv32.And", true),
    ("Bv32.Or", true),
    ("Bv32.Xor", true),
    ("Bv32.Shl", true),
    ("Bv32.UShr", true),
    ("Bv32.SShr", true),
    ("Bv32.ULt", true),
    ("Bv32.ULe", true),
    ("Bv32.UGt", true),
    ("Bv32.UGe", true),
    ("Bv32.SLt", true),
    ("Bv32.SLe", true),
    ("Bv32.SGt", true),
    ("Bv32.SGe", true),
    ("Bv32.SNegOverflow", true),
    ("Bv32.SAddOverflow", true),
    ("Bv32.SSubOverflow", true),
    ("Bv32.SMulOverflow", true),
    ("Bv32.SDivOverflow", true),
    ("Bv32.UNegOverflow", true),
    ("Bv32.UAddOverflow", true),
    ("Bv32.USubOverflow", true),
    ("Bv32.UMulOverflow", true),
    ("Bv64.Neg", true),
    ("Bv64.Add", true),
    ("Bv64.Sub", true),
    ("Bv64.Mul", true),
    ("Bv64.UDiv", true),
    ("Bv64.UMod", true),
    ("Bv64.SDiv", true),
    ("Bv64.SMod", true),
    ("Bv64.Not", true),
    ("Bv64.And", true),
    ("Bv64.Or", true),
    ("Bv64.Xor", true),
    ("Bv64.Shl", true),
    ("Bv64.UShr", true),
    ("Bv64.SShr", true),
    ("Bv64.ULt", true),
    ("Bv64.ULe", true),
    ("Bv64.UGt", true),
    ("Bv64.UGe", true),
    ("Bv64.SLt", true),
    ("Bv64.SLe", true),
    ("Bv64.SGt", true),
    ("Bv64.SGe", true),
    ("Bv64.SNegOverflow", true),
    ("Bv64.SAddOverflow", true),
    ("Bv64.SSubOverflow", true),
    ("Bv64.SMulOverflow", true),
    ("Bv64.SDivOverflow", true),
    ("Bv64.UNegOverflow", true),
    ("Bv64.UAddOverflow", true),
    ("Bv64.USubOverflow", true),
    ("Bv64.UMulOverflow", true),
    ("Bv128.Neg", true),
    ("Bv128.Add", true),
    ("Bv128.Sub", true),
    ("Bv128.Mul", true),
    ("Bv128.UDiv", true),
    ("Bv128.UMod", true),
    ("Bv128.SDiv", true),
    ("Bv128.SMod", true),
    ("Bv128.Not", true),
    ("Bv128.And", true),
    ("Bv128.Or", true),
    ("Bv128.Xor", true),
    ("Bv128.Shl", true),
    ("Bv128.UShr", true),
    ("Bv128.SShr", true),
    ("Bv128.ULt", true),
    ("Bv128.ULe", true),
    ("Bv128.UGt", true),
    ("Bv128.UGe", true),
    ("Bv128.SLt", true),
    ("Bv128.SLe", true),
    ("Bv128.SGt", true),
    ("Bv128.SGe", true),
    ("Bv128.SNegOverflow", true),
    ("Bv128.SAddOverflow", true),
    ("Bv128.SSubOverflow", true),
    ("Bv128.SMulOverflow", true),
    ("Bv128.SDivOverflow", true),
    ("Bv128.UNegOverflow", true),
    ("Bv128.UAddOverflow", true),
    ("Bv128.USubOverflow", true),
    ("Bv128.UMulOverflow", true),
    ("Bv1.SafeAdd", true),
    ("Bv1.SafeSub", true),
    ("Bv1.SafeMul", true),
    ("Bv1.SafeNeg", true),
    ("Bv1.SafeUAdd", true),
    ("Bv1.SafeUSub", true),
    ("Bv1.SafeUMul", true),
    ("Bv1.SafeUNeg", true),
    ("Bv8.SafeAdd", true),
    ("Bv8.SafeSub", true),
    ("Bv8.SafeMul", true),
    ("Bv8.SafeNeg", true),
    ("Bv8.SafeUAdd", true),
    ("Bv8.SafeUSub", true),
    ("Bv8.SafeUMul", true),
    ("Bv8.SafeUNeg", true),
    ("Bv16.SafeAdd", true),
    ("Bv16.SafeSub", true),
    ("Bv16.SafeMul", true),
    ("Bv16.SafeNeg", true),
    ("Bv16.SafeUAdd", true),
    ("Bv16.SafeUSub", true),
    ("Bv16.SafeUMul", true),
    ("Bv16.SafeUNeg", true),
    ("Bv32.SafeAdd", true),
    ("Bv32.SafeSub", true),
    ("Bv32.SafeMul", true),
    ("Bv32.SafeNeg", true),
    ("Bv32.SafeUAdd", true),
    ("Bv32.SafeUSub", true),
    ("Bv32.SafeUMul", true),
    ("Bv32.SafeUNeg", true),
    ("Bv64.SafeAdd", true),
    ("Bv64.SafeSub", true),
    ("Bv64.SafeMul", true),
    ("Bv64.SafeNeg", true),
    ("Bv64.SafeUAdd", true),
    ("Bv64.SafeUSub", true),
    ("Bv64.SafeUMul", true),
    ("Bv64.SafeUNeg", true),
    ("Bv128.SafeAdd", true),
    ("Bv128.SafeSub", true),
    ("Bv128.SafeMul", true),
    ("Bv128.SafeNeg", true),
    ("Bv128.SafeUAdd", true),
    ("Bv128.SafeUSub", true),
    ("Bv128.SafeUMul", true),
    ("Bv128.SafeUNeg", true),
    ("Bv1.SafeSDiv", true),
    ("Bv1.SafeSMod", true),
    ("Bv8.SafeSDiv", true),
    ("Bv8.SafeSMod", true),
    ("Bv16.SafeSDiv", true),
    ("Bv16.SafeSMod", true),
    ("Bv32.SafeSDiv", true),
    ("Bv32.SafeSMod", true),
    ("Bv64.SafeSDiv", true),
    ("Bv64.SafeSMod", true),
    ("Bv128.SafeSDiv", true),
    ("Bv128.SafeSMod", true),
    ("CpStr.Length", true),
    ("CpStr.Concat", true),
    ("CpStr.Substr", true),
    ("CpStr.At", true),
    ("CpStr.IndexOf", true),
    ("CpStr.Contains", true),
    ("CpStr.PrefixOf", true),
    ("CpStr.SuffixOf", true),
    ("CpStr.Replace", true),
    ("CpStr.Lt", true),
    ("CpStr.Le", true),
    ("CpStr.ToCode", true),
    ("CpStr.FromCode", true),
    ("CpStr.ToInt", true),
    ("CpStr.FromInt", true),
    ("U16Str.Length", true),
    ("U16Str.Concat", true),
    ("U16Str.Substr", true),
    ("U16Str.At", true),
    ("U16Str.IndexOf", true),
    ("U16Str.Contains", true),
    ("U16Str.PrefixOf", true),
    ("U16Str.SuffixOf", true),
    ("U16Str.Replace", true),
    ("U16Str.Lt", true),
    ("U16Str.Le", true),
    ("U16Str.ToCode", true),
    ("U16Str.FromCode", true),
    ("U16Str.ToInt", true),
    ("U16Str.FromInt", true),
    ("U8Str.Length", true),
    ("U8Str.Concat", true),
    ("U8Str.Substr", true),
    ("U8Str.At", true),
    ("U8Str.IndexOf", true),
    ("U8Str.Contains", true),
    ("U8Str.PrefixOf", true),
    ("U8Str.SuffixOf", true),
    ("U8Str.Replace", true),
    ("U8Str.Lt", true),
    ("U8Str.Le", true),
    ("U8Str.ToCode", true),
    ("U8Str.FromCode", true),
    ("U8Str.ToInt", true),
    ("U8Str.FromInt", true),
    ("U32Str.Length", true),
    ("U32Str.Concat", true),
    ("U32Str.Substr", true),
    ("U32Str.At", true),
    ("U32Str.IndexOf", true),
    ("U32Str.Contains", true),
    ("U32Str.PrefixOf", true),
    ("U32Str.SuffixOf", true),
    ("U32Str.Replace", true),
    ("U32Str.Lt", true),
    ("U32Str.Le", true),
    ("U32Str.ToCode", true),
    ("U32Str.FromCode", true),
    ("U32Str.ToInt", true),
    ("U32Str.FromInt", true),
    ("Str.Scalar", true),
    ("CpStr.Scalar", true),
    ("U32Str.Scalar", true),
    ("CpStr.InSmt", true),
    ("U32Str.InSmt", true),
    ("CpStr.EscOnly", true),
    ("Str.Ascii", true),
    ("CpStr.Ascii", true),
    ("U16Str.Ascii", true),
    ("U8Str.Ascii", true),
    ("U32Str.Ascii", true),
    ("Str.Latin1", true),
    ("CpStr.Latin1", true),
    ("U16Str.Latin1", true),
    ("U32Str.Latin1", true),
    ("Str.NoAstralHigh", true),
    ("CpStr.NoAstralHigh", true),
    ("U16Str.NoAstralHigh", true),
    ("Str.NoPairing", true),
    ("CpStr.NoPairing", true),
    ("U16Str.WfUtf16", true),
    ("U8Str.WfUtf8", true),
    ("U8Str.WfUtf8Pass", true),
    ("U32Str.FitsU16", true),
    ("U32Str.FitsCp", true),
    ("Str.WidenCp", true),
    ("U8Str.WidenU16", true),
    ("U16Str.WidenU32", true),
    ("CpStr.WidenU32", true),
    ("CpStr.CastSmt", true),
    ("U16Str.CastU8", true),
    ("U32Str.CastU16", true),
    ("U32Str.CastCp", true),
    ("CpStr.EncodeUtf16", true),
    ("U16Str.DecodeUtf16", true),
    ("CpStr.EncodeUtf8", true),
    ("CpStr.EncodeUtf8Pass", true),
    ("CpStr.EncodeUtf8Esc", true),
    ("U8Str.DecodeUtf8", true),
    ("U8Str.DecodeUtf8Pass", true),
    ("U8Str.DecodeUtf8Esc", true)
    ] := by rfl

/-- Core's factory holds a function of its array under the function's name. -/
private theorem factory_getElem_of_wfMem {w : WFLFunc CoreLParams} (hw : w ∈ WFFactoryArray) :
    Core.Factory[w.func.name.name]? = some w.func :=
  Lambda.FactoryG.get?_ofArray_of_mem (Array.mem_map_of_mem hw)
    (by simpa using WFFactoryArray_func_name_nodup)

/-- A function of Core's factory named as `v` is `v`. -/
private theorem func_eq_of_name {w v : WFLFunc CoreLParams} (hw : w ∈ WFFactoryArray)
    (hv : v ∈ WFFactoryArray) (hn : w.func.name.name = v.func.name.name) : w.func = v.func := by
  have h1 := factory_getElem_of_wfMem hw
  have h2 := factory_getElem_of_wfMem hv
  rw [hn, h2] at h1
  exact (Option.some.inj h1).symm

-- `simp` unfolds `WFFactoryArray`, an append of lists, which needs more than the default depth.
set_option maxRecDepth 1000 in
/-- Each of Core's bitvector `and` functions is in its factory array. -/
private theorem mem_bvAnd :
    bv1AndFunc ∈ WFFactoryArray ∧ bv8AndFunc ∈ WFFactoryArray ∧ bv16AndFunc ∈ WFFactoryArray ∧
      bv32AndFunc ∈ WFFactoryArray ∧ bv64AndFunc ∈ WFFactoryArray ∧
      bv128AndFunc ∈ WFFactoryArray := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  (rw [Array.mem_def]
   simp only [WFFactoryArray, Array.toList_appendList, List.mem_append, List.mem_cons, true_or,
     or_true])

public section

/-- The width a bitvector `and` name carries is the one its first piece spells. -/
private theorem width_of_name {o p : String} {k n : Nat} (e : (o.splitOn ".")[0]?.getD "" = p)
    (hd : p.toList.drop 2 = (Nat.repr k).toList)
    (hk : (((o.splitOn ".")[0]?.getD "").drop 2).toNat? = some n) : n = k := by
  rw [e, toNat?_drop_two hd] at hk
  exact (Option.some.inj hk).symm

-- `simp` rewrites with the 472-entry name list, which needs a recursion depth above 1,000.
set_option maxRecDepth 2000 in
/-- **Core's factory satisfies `BvAndOps`**: among its functions with a concrete evaluator, only
    `Bv1.And`, …, `Bv128.And` have a name `CoreOp.ofString` reads as a bitvector `and`, each at
    its own width, and each is Core's bitvector `and` there. -/
theorem bvAndOps_coreFactory : BvAndOps Core.Factory := by
  intro o n fn ho hfn hc
  have hb := ofString_eq_bvAnd (eq_of_beq_bvAnd ho)
  have hfn' : Core.Factory[o]? = some fn := hfn
  obtain ⟨hmem, hname⟩ := Lambda.FactoryG.getElem?_eq_some_iff'.mp hfn'
  have h' := Lambda.FactoryG.ofArray_mem (a := WFFactoryArray.map (·.func)) hmem
  obtain ⟨w, hw, rfl⟩ := Array.mem_map.mp h'
  have hp : (o, true) ∈
      WFFactoryArray.toList.map (fun w => (w.func.name.name, w.func.concreteEval.isSome)) :=
    List.mem_map.mpr ⟨w, Array.mem_def.mp hw, by rw [hname, hc]⟩
  rw [factoryPairs] at hp
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false, and_true,
    Bool.true_eq_false, and_false, false_or] at hp
  repeat' rcases hp with rfl | hp
  all_goals first
    | (exfalso; revert hb
       simp [splitOn_dot, List.splitOn_cons_eq_ite_modifyHead, List.splitOn_nil]; done)
    | skip
  all_goals obtain ⟨h1, h8, h16, h32, h64, h128⟩ := mem_bvAnd
  all_goals obtain ⟨-, -, hk⟩ := hb
  · obtain rfl := width_of_name (p := "Bv1") (k := 1)
      (by rw [splitOn_dot]; simp [List.splitOn_cons_eq_ite_modifyHead, List.splitOn_nil])
      (by simp [Nat.repr_eq_ofList_toDigits, Nat.toDigits_eq_ite (b := 10) (by decide)]) hk
    exact (func_eq_of_name hw h1 hname).trans rfl
  · obtain rfl := width_of_name (p := "Bv8") (k := 8)
      (by rw [splitOn_dot]; simp [List.splitOn_cons_eq_ite_modifyHead, List.splitOn_nil])
      (by simp [Nat.repr_eq_ofList_toDigits, Nat.toDigits_eq_ite (b := 10) (by decide)]) hk
    exact (func_eq_of_name hw h8 hname).trans rfl
  · obtain rfl := width_of_name (p := "Bv16") (k := 16)
      (by rw [splitOn_dot]; simp [List.splitOn_cons_eq_ite_modifyHead, List.splitOn_nil])
      (by simp [Nat.repr_eq_ofList_toDigits, Nat.toDigits_eq_ite (b := 10) (by decide)]) hk
    exact (func_eq_of_name hw h16 hname).trans rfl
  · obtain rfl := width_of_name (p := "Bv32") (k := 32)
      (by rw [splitOn_dot]; simp [List.splitOn_cons_eq_ite_modifyHead, List.splitOn_nil])
      (by simp [Nat.repr_eq_ofList_toDigits, Nat.toDigits_eq_ite (b := 10) (by decide)]) hk
    exact (func_eq_of_name hw h32 hname).trans rfl
  · obtain rfl := width_of_name (p := "Bv64") (k := 64)
      (by rw [splitOn_dot]; simp [List.splitOn_cons_eq_ite_modifyHead, List.splitOn_nil])
      (by simp [Nat.repr_eq_ofList_toDigits, Nat.toDigits_eq_ite (b := 10) (by decide)]) hk
    exact (func_eq_of_name hw h64 hname).trans rfl
  · obtain rfl := width_of_name (p := "Bv128") (k := 128)
      (by rw [splitOn_dot]; simp [List.splitOn_cons_eq_ite_modifyHead, List.splitOn_nil])
      (by simp [Nat.repr_eq_ofList_toDigits, Nat.toDigits_eq_ite (b := 10) (by decide)]) hk
    exact (func_eq_of_name hw h128 hname).trans rfl

end -- public section

end Core.EqualitySimplification
