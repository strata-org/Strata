/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.StringsToSmtTermProps
import all Strata.Transform.StringsToSmtTermProps
public import Strata.Languages.Core.FactoryInterp
import all Strata.Languages.Core.ProgramFact
import all Strata.Languages.Core.FactoryInterp
import all Strata.Languages.Core.Factory
import all Strata.DL.Lambda.IntBoolFactory
import all Strata.DL.Lambda.Factory
import all Strata.DL.Lambda.Denote.LExprDenote
import all Strata.DL.Lambda.LSort
import all Strata.Languages.SMT.RegexMatch
import Strata.Util.ListUtilsProps

/-! # The hypotheses of `stringsToSmt`'s term theorem on the operators, in Core's interpretation

`TermProps.trExpr_sound` (`Strata.Transform.StringsToSmtTermProps`) is stated for any source and
target interpretations of the operators that satisfy `StrOps`, `IntBoolOps`, `RegexOps`,
`OffOps` and `OpsEncoded`. This module shows that Core's interpretation `Core.factoryInterp`
(`Core.FactoryInterpModel.model`, with fields `tcInterp` and `opInterp`), taken as both,
satisfies all but `RegexOps`:

* `strOps`: every string operation of every carrier, the validity predicates the phase translates
  (at the carriers where `Core.Factory` has them, `TermProps.predAt`) and `U8Str.WidenU16`,
  `U16Str.CastU8` (on its precondition) mean the functions of `Strata.Str.StrOf`, computed by
  their evaluators in `Core.Factory`;
* `offOps`: off its precondition, `U16Str.CastU8` is the default value of `u8String`, the empty
  string, and `StringsToSmt.CastU8Off` (under a root naming no function of `Core.Factory`) the
  default value of `string -> string`, the constant empty string: the encoding of the one is the
  other;
* `intBoolOps`: `Int.Add`, `Int.Sub`, `Int.Mul`, `Int.Div` and `Int.Mod` (at a nonzero divisor),
  `Int.Lt`, `Int.Le`, `Bool.And`, `Bool.Implies`;
* `opsEncoded`: every operator the phase keeps, at every instance of its factory signature that
  `trTy` accepts. At a type without a non-SMT string it is the interpretation's agreement with
  itself. The monomorphic functions of `Core.Factory` that mention a non-SMT string are
  operations of a carrier, which the phase does not keep (`factory_sigs`, decided by the kernel,
  and `nonSmtNames_flagged`); the polymorphic ones (`polyNames`) are taken one by one: the map
  operations (`update` at keys without a non-SMT string, which `trTy` requires), the sequence
  operations (`Sequence.contains` at `eqSafe` elements, which the phase requires,
  `cmpUnsafe`), `TriggerGroup.addTrigger` (a default value) and the set operations (whose
  instances with a non-SMT string `trTy` refuses). An operator that is not a function of
  `Core.Factory` is a default value in this model, on both sides (`encRel_default`).

`Core.factoryInterp` reads the sort `regex` as `Unit`, so `RegexOps`, which reads regular
expressions as languages, holds of a model reading them so instead, such as the standard model
of `Core.Specification.Analysis.WPPipeline.regexModel`. -/

public section

namespace Core.StringsToSmt.Model

open Lambda Strata.Str TermProps Core.FactoryInterpModel

/-- `wf_mem` with the recursion depth its search through `Core.Factory`'s functions needs (the
    default 512 is exceeded by the membership proof's nested list lemmas). -/
local macro "wf_mem_deep" : tactic => `(tactic| (set_option maxRecDepth 2000 in wf_mem))

/-- Look the operator `n` up in `Core.Factory` as the function `f`, and compute its
    interpretation by `f`'s evaluator. -/
local macro "factory_rfl" n:str f:ident : tactic => `(tactic| (
  have hl : Core.Factory.get? $n = some ($f).func :=
    get?_wf (wf := $f) (by wf_mem_deep)
  simp only [opName, pfxOf, String.reduceAppend, opInterp, hl]
  rfl))



/-- Look the operator `n` up in `Core.Factory` as the function `f`, and unfold the model's
    interpretation of it. -/
local macro "factory_unfold" n:str f:ident : tactic => `(tactic| (
  have hl : Core.Factory.get? $n = some ($f).func :=
    get?_wf (wf := $f) (by wf_mem_deep)
  simp only [opInterp, hl]))


/-- The default value of `u8String` in the model is the empty string. -/
theorem default_u8 : ((SortDenote.instInhabited (tcInterp := tcInterp) (.tcons "u8String" [])).default :
    StrOf .bytes) = StrOf.empty .bytes := by
  show (SortDenote.inhabited tcInterp _ (.tcons "u8String" [])).default = _
  unfold SortDenote.inhabited
  rw [LSort.rec'.eq_1]
  rfl

set_option maxHeartbeats 600000 in -- fails at 400000, builds at 600000
-- Each operation at each carrier is computed by its evaluator, by `rfl`.
/-- **The string operations of every carrier mean theirs in the model** (`TermProps.StrOps`):
    each is looked up in `Core.Factory` and computed by its evaluator, a function of
    `Strata.Str.StrOf`. `Str.Lt` and `Str.Le` are decided by the instances of `<` and `≤` on
    strings, which agree with `StrOf.lt` and `StrOf.le`; `U16Str.CastU8` folds on the strings in
    the bytes' range, where `StrOps` states it. -/
theorem strOps : StrOps (tc := tcInterp) opInterp where
  len := by
    intro vt c x
    cases c
    · factory_rfl "U8Str.Length" u8StrLengthFunc
    · factory_rfl "U16Str.Length" u16StrLengthFunc
    · factory_rfl "U32Str.Length" u32StrLengthFunc
    · factory_rfl "CpStr.Length" cpStrLengthFunc
    · factory_rfl "Str.Length" strLengthFunc
  concat := by
    intro vt c x y
    cases c
    · factory_rfl "U8Str.Concat" u8StrConcatFunc
    · factory_rfl "U16Str.Concat" u16StrConcatFunc
    · factory_rfl "U32Str.Concat" u32StrConcatFunc
    · factory_rfl "CpStr.Concat" cpStrConcatFunc
    · factory_rfl "Str.Concat" strConcatFunc
  substr := by
    intro vt c x i n
    cases c
    · factory_rfl "U8Str.Substr" u8StrSubstrFunc
    · factory_rfl "U16Str.Substr" u16StrSubstrFunc
    · factory_rfl "U32Str.Substr" u32StrSubstrFunc
    · factory_rfl "CpStr.Substr" cpStrSubstrFunc
    · factory_rfl "Str.Substr" strSubstrFunc
  charAt := by
    intro vt c x i
    cases c
    · factory_rfl "U8Str.At" u8StrAtFunc
    · factory_rfl "U16Str.At" u16StrAtFunc
    · factory_rfl "U32Str.At" u32StrAtFunc
    · factory_rfl "CpStr.At" cpStrAtFunc
    · factory_rfl "Str.At" strAtFunc
  indexOf := by
    intro vt c x y i
    cases c
    · factory_rfl "U8Str.IndexOf" u8StrIndexOfFunc
    · factory_rfl "U16Str.IndexOf" u16StrIndexOfFunc
    · factory_rfl "U32Str.IndexOf" u32StrIndexOfFunc
    · factory_rfl "CpStr.IndexOf" cpStrIndexOfFunc
    · factory_rfl "Str.IndexOf" strIndexOfFunc
  contains := by
    intro vt c x y
    cases c
    · factory_rfl "U8Str.Contains" u8StrContainsFunc
    · factory_rfl "U16Str.Contains" u16StrContainsFunc
    · factory_rfl "U32Str.Contains" u32StrContainsFunc
    · factory_rfl "CpStr.Contains" cpStrContainsFunc
    · factory_rfl "Str.Contains" strContainsFunc
  prefixOf := by
    intro vt c x y
    cases c
    · factory_rfl "U8Str.PrefixOf" u8StrPrefixOfFunc
    · factory_rfl "U16Str.PrefixOf" u16StrPrefixOfFunc
    · factory_rfl "U32Str.PrefixOf" u32StrPrefixOfFunc
    · factory_rfl "CpStr.PrefixOf" cpStrPrefixOfFunc
    · factory_rfl "Str.PrefixOf" strPrefixOfFunc
  suffixOf := by
    intro vt c x y
    cases c
    · factory_rfl "U8Str.SuffixOf" u8StrSuffixOfFunc
    · factory_rfl "U16Str.SuffixOf" u16StrSuffixOfFunc
    · factory_rfl "U32Str.SuffixOf" u32StrSuffixOfFunc
    · factory_rfl "CpStr.SuffixOf" cpStrSuffixOfFunc
    · factory_rfl "Str.SuffixOf" strSuffixOfFunc
  replace := by
    intro vt c x y z
    cases c
    · factory_rfl "U8Str.Replace" u8StrReplaceFunc
    · factory_rfl "U16Str.Replace" u16StrReplaceFunc
    · factory_rfl "U32Str.Replace" u32StrReplaceFunc
    · factory_rfl "CpStr.Replace" cpStrReplaceFunc
    · factory_rfl "Str.Replace" strReplaceFunc
  lt := by
    intro vt c x y
    cases c
    · factory_rfl "U8Str.Lt" u8StrLtFunc
    · factory_rfl "U16Str.Lt" u16StrLtFunc
    · factory_rfl "U32Str.Lt" u32StrLtFunc
    · factory_rfl "CpStr.Lt" cpStrLtFunc
    · have hl : Core.Factory.get? "Str.Lt" = some (strLtFunc).func :=
        get?_wf (wf := strLtFunc) (by wf_mem_deep)
      simp only [opName, pfxOf, String.reduceAppend, opInterp, hl]
      revert x y
      show ∀ (x y : Strata.SmtStr), _
      intro x y
      show decide ((x : Strata.SmtStr) < (y : Strata.SmtStr)) = StrOf.lt (c := .smt) x y
      have key : ((x : Strata.SmtStr) < (y : Strata.SmtStr)) ↔ StrOf.lt (c := .smt) x y = true := by
        rw [StrOf.lt_eq, Strata.Str.lt_iff]; exact Iff.rfl
      cases h : StrOf.lt (c := .smt) x y
      · exact decide_eq_false (fun hl => by rw [key.1 hl] at h; cases h)
      · exact decide_eq_true (key.2 h)
  le := by
    intro vt c x y
    cases c
    · factory_rfl "U8Str.Le" u8StrLeFunc
    · factory_rfl "U16Str.Le" u16StrLeFunc
    · factory_rfl "U32Str.Le" u32StrLeFunc
    · factory_rfl "CpStr.Le" cpStrLeFunc
    · have hl : Core.Factory.get? "Str.Le" = some (strLeFunc).func :=
        get?_wf (wf := strLeFunc) (by wf_mem_deep)
      simp only [opName, pfxOf, String.reduceAppend, opInterp, hl]
      revert x y
      show ∀ (x y : Strata.SmtStr), _
      intro x y
      show decide ((x : Strata.SmtStr) ≤ (y : Strata.SmtStr)) = StrOf.le (c := .smt) x y
      have key : ((x : Strata.SmtStr) ≤ (y : Strata.SmtStr)) ↔ StrOf.le (c := .smt) x y = true := by
        rw [StrOf.le_eq, Strata.Str.le_iff]; exact Iff.rfl
      cases h : StrOf.le (c := .smt) x y
      · exact decide_eq_false (fun hl => by rw [key.1 hl] at h; cases h)
      · exact decide_eq_true (key.2 h)
  toCode := by
    intro vt c x
    cases c
    · factory_rfl "U8Str.ToCode" u8StrToCodeFunc
    · factory_rfl "U16Str.ToCode" u16StrToCodeFunc
    · factory_rfl "U32Str.ToCode" u32StrToCodeFunc
    · factory_rfl "CpStr.ToCode" cpStrToCodeFunc
    · factory_rfl "Str.ToCode" strToCodeFunc
  fromCode := by
    intro vt c n
    cases c
    · factory_rfl "U8Str.FromCode" u8StrFromCodeFunc
    · factory_rfl "U16Str.FromCode" u16StrFromCodeFunc
    · factory_rfl "U32Str.FromCode" u32StrFromCodeFunc
    · factory_rfl "CpStr.FromCode" cpStrFromCodeFunc
    · factory_rfl "Str.FromCode" strFromCodeFunc
  toInt := by
    intro vt c x
    cases c
    · factory_rfl "U8Str.ToInt" u8StrToIntFunc
    · factory_rfl "U16Str.ToInt" u16StrToIntFunc
    · factory_rfl "U32Str.ToInt" u32StrToIntFunc
    · factory_rfl "CpStr.ToInt" cpStrToIntFunc
    · factory_rfl "Str.ToInt" strToIntFunc
  fromInt := by
    intro vt c n
    cases c
    · factory_rfl "U8Str.FromInt" u8StrFromIntFunc
    · factory_rfl "U16Str.FromInt" u16StrFromIntFunc
    · factory_rfl "U32Str.FromInt" u32StrFromIntFunc
    · factory_rfl "CpStr.FromInt" cpStrFromIntFunc
    · factory_rfl "Str.FromInt" strFromIntFunc
  pred := by
    intro vt c p rs f hr hf hp x
    cases c
    · simp only [predAt, beq_iff_eq] at hp
      subst hp
      · simp only [predFn?, Option.some.injEq] at hf; subst hf
        factory_rfl "U8Str.Ascii" u8StrAsciiFunc
    · simp only [predAt, Bool.or_eq_true, beq_iff_eq, or_assoc] at hp
      rcases hp with rfl | rfl | rfl
      · simp only [predFn?, Option.some.injEq] at hf; subst hf
        factory_rfl "U16Str.Ascii" u16StrAsciiFunc
      · simp only [predFn?, Option.some.injEq] at hf; subst hf
        factory_rfl "U16Str.Latin1" u16StrLatin1Func
      · simp only [predFn?, Option.some.injEq] at hf; subst hf
        factory_rfl "U16Str.NoAstralHigh" u16StrNoAstralHighFunc
    · simp only [predAt, Bool.or_eq_true, beq_iff_eq, or_assoc] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [predFn?, Option.some.injEq] at hf; subst hf
        factory_rfl "U32Str.Scalar" u32StrScalarFunc
      · simp only [predFn?, Option.some.injEq] at hf; subst hf
        factory_rfl "U32Str.InSmt" u32StrInSmtFunc
      · simp only [predFn?, Option.some.injEq] at hf; subst hf
        factory_rfl "U32Str.Ascii" u32StrAsciiFunc
      · simp only [predFn?, Option.some.injEq] at hf; subst hf
        factory_rfl "U32Str.Latin1" u32StrLatin1Func
      · simp only [predFn?, Option.some.injEq] at hf; subst hf
        factory_rfl "U32Str.FitsU16" u32StrFitsU16Func
      · simp only [predFn?, Option.some.injEq] at hf; subst hf
        factory_rfl "U32Str.FitsCp" u32StrFitsCpFunc
    · simp only [predAt, Bool.or_eq_true, beq_iff_eq, or_assoc] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [predFn?, Option.some.injEq] at hf; subst hf
        factory_rfl "CpStr.Scalar" cpStrScalarFunc
      · simp only [predFn?, Option.some.injEq] at hf; subst hf
        factory_rfl "CpStr.InSmt" cpStrInSmtFunc
      · simp only [predFn?, Option.some.injEq] at hf; subst hf
        factory_rfl "CpStr.EscOnly" cpStrEscOnlyFunc
      · simp only [predFn?, Option.some.injEq] at hf; subst hf
        factory_rfl "CpStr.Ascii" cpStrAsciiFunc
      · simp only [predFn?, Option.some.injEq] at hf; subst hf
        factory_rfl "CpStr.Latin1" cpStrLatin1Func
      · simp only [predFn?, Option.some.injEq] at hf; subst hf
        factory_rfl "CpStr.NoAstralHigh" cpStrNoAstralHighFunc
    · simp only [predAt, Bool.or_eq_true, beq_iff_eq, or_assoc] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · simp only [predFn?, Option.some.injEq] at hf; subst hf
        factory_rfl "Str.Scalar" strScalarFunc
      · simp only [predFn?, Option.some.injEq] at hf; subst hf
        factory_rfl "Str.Ascii" strAsciiFunc
      · simp only [predFn?, Option.some.injEq] at hf; subst hf
        factory_rfl "Str.Latin1" strLatin1Func
      · simp only [predFn?, Option.some.injEq] at hf; subst hf
        factory_rfl "Str.NoAstralHigh" strNoAstralHighFunc
  widenU16 := by
    intro vt x
    factory_rfl "U8Str.WidenU16" u8StrWidenU16Func
  castU8 := by
    intro vt x hg
    have hl : Core.Factory.get? "U16Str.CastU8" = some (u16StrCastU8Func).func :=
      get?_wf (wf := u16StrCastU8Func) (by wf_mem_deep)
    simp only [opName, pfxOf, String.reduceAppend, opInterp, hl]
    show decodeAt (.tcons "u8String" []) (match (if Strata.Str.latin1 (StrOf.val x) then
      some (LExpr.const (T := CoreLParams.mono) default (.strConst .bytes (StrOf.unitsToBytes x))) else none) with
      | some r => some r | none => smtlibValue "U16Str.CastU8" _) = _
    simp only [hg, ↓reduceIte]; rfl

/-- Off its precondition the evaluator of `U16Str.CastU8` declines, and the model gives the
    default value of `u8String`, the empty string. -/
theorem castU8_off (vt : TyVarVal) (x : StrOf .units) (hg : Strata.Str.latin1 x.val = false) :
    (opInterp (opName .units "CastU8")
      ((LMonoTy.arrow (strTy .units) (strTy .bytes)).substTyVars vt) :
      StrOf .units → StrOf .bytes) x = StrOf.empty .bytes := by
  have hl : Core.Factory.get? "U16Str.CastU8" = some (u16StrCastU8Func).func :=
    get?_wf (wf := u16StrCastU8Func) (by wf_mem_deep)
  simp only [opName, pfxOf, String.reduceAppend, opInterp, hl]
  show decodeAt (.tcons "u8String" []) (match (if Strata.Str.latin1 (StrOf.val x) then
    some (LExpr.const (T := CoreLParams.mono) default (.strConst .bytes (StrOf.unitsToBytes x))) else none) with
    | some r => some r | none => smtlibValue "U16Str.CastU8" _) = _
  simp only [hg, Bool.false_eq_true, ↓reduceIte]
  exact default_u8

/-- **The integer and Boolean operations the phase emits mean theirs in the model**
    (`TermProps.IntBoolOps`), by their evaluators in `Core.Factory`. -/
theorem intBoolOps : IntBoolOps (tc := tcInterp) opInterp where
  add vt := opInterp_intAdd
  sub vt := opInterp_intSub
  mul vt := by
    have hl : Core.Factory.get? "Int.Mul" = some (intMulFunc (T := CoreLParams)).func :=
      get?_wf (wf := intMulFunc) (by wf_mem_deep)
    funext x y; simp only [opInterp, hl]; rfl
  div vt x y hy := by
    -- The evaluator folds at a nonzero divisor.
    have hl : Core.Factory.get? "Int.Div" = some (intDivFunc (T := CoreLParams)).func :=
      get?_wf (wf := intDivFunc (T := CoreLParams)) (by wf_mem_deep)
    simp only [opInterp, hl]
    show decodeAt (.tcons "int" []) (match (if (y != 0) = true then
      some (LExpr.intConst (T := CoreLParams.mono) default (x / y)) else none) with
      | some r => some r | none => smtlibValue "Int.Div" _) = _
    have hy' : (y != 0) = true := by simpa using hy
    simp only [hy', ↓reduceIte]
    rfl
  mod vt x y hy := by
    -- The evaluator folds at a nonzero divisor.
    have hl : Core.Factory.get? "Int.Mod" = some (intModFunc (T := CoreLParams)).func :=
      get?_wf (wf := intModFunc (T := CoreLParams)) (by wf_mem_deep)
    simp only [opInterp, hl]
    show decodeAt (.tcons "int" []) (match (if (y != 0) = true then
      some (LExpr.intConst (T := CoreLParams.mono) default (x % y)) else none) with
      | some r => some r | none => smtlibValue "Int.Mod" _) = _
    have hy' : (y != 0) = true := by simpa using hy
    simp only [hy', ↓reduceIte]
    rfl
  lt vt := opInterp_intLt
  le vt := opInterp_intLe
  and vt := opInterp_boolAnd
  implies vt := by
    have hl : Core.Factory.get? "Bool.Implies" = some (boolImpliesFunc (T := CoreLParams)).func :=
      get?_wf (wf := boolImpliesFunc) (by wf_mem_deep)
    funext x y; simp only [opInterp, hl]; cases x <;> cases y <;> rfl

/-! ## The operators the phase keeps

`TermProps.OpsEncoded I J vt` asks that every operator the phase keeps mean, under `J` at the
translated type, the encoding of its meaning under `I`. With `I = J = opInterp`, at a type with no
non-SMT string this is `I`'s agreement with itself (`encRel_self_free`). The functions of
`Core.Factory` whose instances can hold a non-SMT string are the polymorphic ones (`polyNames`):
every monomorphic function whose signature mentions a non-SMT string is an operation of a
carrier, which the phase does not keep (`mono_sig`, `nonSmtNames_flagged`). -/

/-- A function looked up in a factory is one of its functions, under its name. -/
theorem get?_mem {T : LExprParams} {F : Lambda.Factory T} {name : String} {f : LFunc T}
    (h : F.get? name = some f) : f ∈ F.toArray ∧ f.name.name = name := by
  unfold Lambda.FactoryG.get? at h
  split at h
  · cases h
  · rename_i idx hidx
    simp only [Option.some.injEq] at h
    subst h
    obtain ⟨hk, hi⟩ := Std.HashMap.getElem?_eq_some_iff.1 hidx
    refine ⟨Array.getElem_mem _, ?_⟩
    have := F.nameMapConsistent hk
    simp only [hi] at this
    exact this

/-- The function names of `Core.Factory` that are operations of a non-SMT carrier
    (`isNonSmtStrOpName`). -/
def nonSmtNames : List String := [
  "CpStr.Length", "CpStr.Concat", "CpStr.Substr", "CpStr.At", "CpStr.IndexOf", "CpStr.Contains",
  "CpStr.PrefixOf", "CpStr.SuffixOf", "CpStr.Replace", "CpStr.Lt",
  "CpStr.Le", "CpStr.ToCode", "CpStr.FromCode", "CpStr.ToInt", "CpStr.FromInt", "U16Str.Length",
  "U16Str.Concat", "U16Str.Substr", "U16Str.At", "U16Str.IndexOf", "U16Str.Contains",
  "U16Str.PrefixOf", "U16Str.SuffixOf", "U16Str.Replace", "U16Str.Lt",
  "U16Str.Le", "U16Str.ToCode", "U16Str.FromCode", "U16Str.ToInt", "U16Str.FromInt",
  "U8Str.Length", "U8Str.Concat", "U8Str.Substr", "U8Str.At", "U8Str.IndexOf", "U8Str.Contains",
  "U8Str.PrefixOf", "U8Str.SuffixOf", "U8Str.Replace", "U8Str.Lt",
  "U8Str.Le", "U8Str.ToCode", "U8Str.FromCode", "U8Str.ToInt", "U8Str.FromInt", "U32Str.Length",
  "U32Str.Concat", "U32Str.Substr", "U32Str.At", "U32Str.IndexOf", "U32Str.Contains",
  "U32Str.PrefixOf", "U32Str.SuffixOf", "U32Str.Replace", "U32Str.Lt",
  "U32Str.Le", "U32Str.ToCode", "U32Str.FromCode", "U32Str.ToInt", "U32Str.FromInt",
  "CpStr.Scalar", "U32Str.Scalar", "CpStr.InSmt", "U32Str.InSmt", "CpStr.EscOnly", "CpStr.Ascii",
  "U16Str.Ascii", "U8Str.Ascii", "U32Str.Ascii", "CpStr.Latin1", "U16Str.Latin1",
  "U32Str.Latin1", "CpStr.NoAstralHigh", "U16Str.NoAstralHigh", "CpStr.NoPairing",
  "U16Str.WfUtf16", "U8Str.WfUtf8", "U8Str.WfUtf8Pass", "U32Str.FitsU16", "U32Str.FitsCp", "Str.WidenCp",
  "U8Str.WidenU16", "U16Str.WidenU32", "CpStr.WidenU32", "CpStr.CastSmt", "U16Str.CastU8",
  "U32Str.CastU16", "U32Str.CastCp", "CpStr.EncodeUtf16", "U16Str.DecodeUtf16",
  "CpStr.EncodeUtf8", "CpStr.EncodeUtf8Pass", "CpStr.EncodeUtf8Esc", "U8Str.DecodeUtf8",
  "U8Str.DecodeUtf8Pass", "U8Str.DecodeUtf8Esc"]

/-- The polymorphic functions of `Core.Factory`. -/
def polyNames : List String := [
  "mapConst", "select", "update", "Set.empty", "Set.contains", "Set.insert", "Set.remove",
  "Set.union", "Set.intersect", "Set.difference", "Sequence.length", "Sequence.empty",
  "Sequence.append", "Sequence.select", "Sequence.select!", "Sequence.build", "Sequence.update",
  "Sequence.update!", "Sequence.contains", "Sequence.take", "Sequence.take!", "Sequence.drop",
  "Sequence.drop!", "TriggerGroup.addTrigger",
  "Set#diff", "Map.split", "Map.sepConj", "Map.sepImp"]

/-- Every name of `nonSmtNames` is an operation of a non-SMT carrier. -/
theorem nonSmtNames_flagged : ∀ n ∈ nonSmtNames, isNonSmtStrOpName n = true := by
  simp [nonSmtNames, isNonSmtStrOpName]

/-- **The signatures of `Core.Factory`**: every monomorphic function either is an operation of a
    non-SMT carrier (`nonSmtNames`) or has a signature without type variables and without a
    non-SMT string; every polymorphic one is in `polyNames`. Decided by the kernel. -/
theorem factory_sigs : Core.WFFactoryArray.toList.all (fun wf =>
    if wf.func.typeArgs.isEmpty then
      nonSmtNames.contains wf.func.name.name ||
        (!tysHaveNonSmtStr (wf.func.output :: wf.func.inputs.map Prod.snd) &&
          (wf.func.output :: wf.func.inputs.map Prod.snd).all (fun t => t.freeVars.isEmpty))
    else polyNames.contains wf.func.name.name) = true := by
  simp only [Core.WFFactoryArray, Array.toList_appendList]
  decide +kernel

/-- **Every type parameter of a function of `Core.Factory` occurs in its signature**
    (`MonomorphizeFunctions.sigVarsB`), so matching a copy's type against its base's signature
    binds every parameter. Decided by the kernel. -/
theorem factory_sigVars : Core.WFFactoryArray.toList.all
    (fun wf => Core.MonomorphizeFunctions.sigVarsB wf.func) = true := by
  simp only [Core.WFFactoryArray, Array.toList_appendList]
  decide +kernel

/-! ### Default values -/

/-- The default value of a sort, unfolded once (`SortDenote.inhabited`). -/
local macro "default_rfl" : tactic => `(tactic| (
  show (SortDenote.inhabited _ _ _).default = _
  unfold SortDenote.inhabited
  rw [LSort.rec'.eq_1]
  rfl))

/-- The default value of `cpString` is the empty string. -/
theorem default_cp : (SortDenote.instInhabited (tcInterp := tcInterp) (.tcons "cpString" [])).default =
    (StrOf.empty .codePoints : StrOf .codePoints) := by default_rfl

/-- The default value of `u16String` is the empty string. -/
theorem default_u16 : (SortDenote.instInhabited (tcInterp := tcInterp) (.tcons "u16String" [])).default =
    (StrOf.empty .units : StrOf .units) := by default_rfl

/-- The default value of `u32String` is the empty string. -/
theorem default_u32 : (SortDenote.instInhabited (tcInterp := tcInterp) (.tcons "u32String" [])).default =
    (StrOf.empty .units32 : StrOf .units32) := by default_rfl

/-- The default value of `string` is the empty string. -/
theorem default_smt : (SortDenote.instInhabited (tcInterp := tcInterp) (.tcons "string" [])).default =
    (StrOf.empty .smt : StrOf .smt) := by default_rfl

/-- The default value of a function sort is the constant function of the default value. -/
theorem default_arrow (a b : LSort) :
    (SortDenote.instInhabited (tcInterp := tcInterp) (.tcons "arrow" [a, b])).default =
      fun (_ : SortDenote tcInterp a) => (default : SortDenote tcInterp b) := by
  default_rfl

/-- The default value of a map sort is the constant map of the default value. -/
theorem default_map (a b : LSort) :
    (SortDenote.instInhabited (tcInterp := tcInterp) (.tcons "Map" [a, b])).default =
      fun (_ : SortDenote tcInterp a) => (default : SortDenote tcInterp b) := by
  default_rfl

/-- The default value of a sequence sort is the empty sequence. -/
theorem default_seq (a : LSort) :
    (SortDenote.instInhabited (tcInterp := tcInterp) (.tcons "Sequence" [a])).default =
      ([] : List (SortDenote tcInterp a)) := by
  default_rfl

/-- A sort the model gives no structure to, a type constructor applied to arguments other than
    the built-in ones and `Set`, denotes `Unit`. -/
theorem sortDenote_unit (n : String) (as : List LSort) (hne : as ≠ [])
    (h1 : ¬(n = "arrow" ∧ as.length = 2)) (h2 : ¬(n = "Map" ∧ as.length = 2))
    (h3 : ¬(n = "Sequence" ∧ as.length = 1)) (h4 : ¬(n = "Set" ∧ as.length = 1)) :
    SortDenote tcInterp (.tcons n as) = Unit := by
  unfold SortDenote
  split
  all_goals try (simp_all; done)
  rename_i heq
  injection heq with hn ha
  subst hn ha
  unfold tcInterp FactoryInterpModel.Carrier
  have hlen : ∀ l : List LSort, (FactoryInterpModel.Carrier.args l).length = l.length := by
    intro l; induction l with
    | nil => rfl
    | cons x l ih => simp [FactoryInterpModel.Carrier.args, ih]
  have hl := hlen as
  generalize FactoryInterpModel.Carrier.args as = Xs at hl ⊢
  unfold FactoryInterpModel.Carrier.head
  split
  all_goals first
    | rfl
    | (exfalso; simp_all; done)
    | (exfalso; cases as <;> simp_all; done)

/-- Two values of types that are both `Unit` are related by `HEq`. -/
theorem heq_of_unit {α β : Type} (ha : α = Unit) (hb : β = Unit) (x : α) (y : β) : HEq x y := by
  subst ha hb; rfl

/-- What `trTys` accepts, `trTy` accepts of each type. -/
theorem trTys_all : ∀ {as as' : List LMonoTy}, trTys {} as = .ok as' → ∀ a ∈ as, ∃ t', trTy {} a = .ok t'
  | [], _, _ => fun a ha => by cases ha
  | x :: xs, as', has => by
    simp only [trTys, bind_ok, pure_ok] at has
    obtain ⟨x', hx, xs', hxs, _⟩ := has
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨x', hx⟩
    · exact trTys_all hxs a ha

/-- What `trTy` accepts of a type `.tcons n args` other than a map or a set, it accepts of each
    argument. -/
theorem trTy_args {t : LMonoTy} {n : String} {args : List LMonoTy} (ht : t = .tcons n args)
    (hm : n ≠ "Map") (hs : n ≠ "Set") (h : ∃ t', trTy {} t = .ok t') :
    ∀ a ∈ args, ∃ t', trTy {} a = .ok t' := by
  obtain ⟨t', h⟩ := h
  unfold trTy at h
  split at h
  · simp only [LMonoTy.tcons.injEq] at ht
    obtain ⟨rfl, rfl⟩ := ht
    intro a ha; cases ha
  · simp only [LMonoTy.tcons.injEq] at ht
    exact absurd ht.1.symm hm
  · simp only [LMonoTy.tcons.injEq] at ht
    exact absurd ht.1.symm hs
  · simp only [LMonoTy.tcons.injEq] at ht
    obtain ⟨rfl, rfl⟩ := ht
    obtain ⟨as', has, _⟩ := trTcons_ok h
    exact trTys_all has
  · rename_i _ _ _ hall
    exact (hall _ _ ht).elim

/-- `trTy` accepts a map type whose keys hold no non-SMT string, and whose values it accepts. -/
theorem trTy_map {t a b : LMonoTy} (ht : t = .tcons "Map" [a, b]) (h : ∃ t', trTy {} t = .ok t') :
    tyHasNonSmtStr a = false ∧ (∃ t', trTy {} b = .ok t') := by
  obtain ⟨t', h⟩ := h
  unfold trTy at h
  split at h
  · simp at ht
  · simp only [LMonoTy.tcons.injEq, List.cons.injEq, and_true, true_and] at ht
    obtain ⟨rfl, rfl⟩ := ht
    split at h
    · cases h
    · simp only [bind_ok, pure_ok] at h
      obtain ⟨tb, hb, _⟩ := h
      exact ⟨Bool.eq_false_iff.mpr ‹_›, tb, hb⟩
  · simp at ht
  · rename_i _ _ _ hmap _
    simp only [LMonoTy.tcons.injEq] at ht
    obtain ⟨rfl, rfl⟩ := ht
    exact (hmap a b rfl rfl).elim
  · rename_i _ _ _ hall
    exact (hall _ _ ht).elim

/-- `trTy` refuses a set of values holding a non-SMT string. -/
theorem trTy_set {t a : LMonoTy} (ht : t = .tcons "Set" [a]) (h : ∃ t', trTy {} t = .ok t') :
    tyHasNonSmtStr a = false := by
  obtain ⟨t', h⟩ := h
  unfold trTy at h
  split at h
  · simp at ht
  · simp at ht
  · simp only [LMonoTy.tcons.injEq, List.cons.injEq, and_true, true_and] at ht
    subst ht
    split at h
    · cases h
    · exact Bool.eq_false_iff.mpr ‹_›
  · rename_i _ _ _ _ hset
    simp only [LMonoTy.tcons.injEq] at ht
    obtain ⟨rfl, rfl⟩ := ht
    exact (hset a rfl rfl).elim
  · rename_i _ _ _ hall
    exact (hall _ _ ht).elim

/-- What `trTy` accepts of a function type, it accepts of its parts. -/
theorem trTy_arrow {a b : LMonoTy} (h : ∃ t', trTy {} (.tcons "arrow" [a, b]) = .ok t') :
    (∃ t', trTy {} a = .ok t') ∧ (∃ t', trTy {} b = .ok t') :=
  ⟨trTy_args rfl (by decide) (by decide) h a (by simp),
    trTy_args rfl (by decide) (by decide) h b (by simp)⟩

/-- What `trTy` accepts of a sequence type, it accepts of its elements. -/
theorem trTy_seq {a : LMonoTy} (h : ∃ t', trTy {} (.tcons "Sequence" [a]) = .ok t') :
    ∃ t', trTy {} a = .ok t' :=
  trTy_args rfl (by decide) (by decide) h a (by simp)

/-- Type substitution keeps the number of arguments. -/
theorem len_map (vt : TyVarVal) : ∀ (ts : List LMonoTy),
    (LMonoTy.substTyVars.map vt ts).length = ts.length
  | [] => rfl
  | _ :: ts => by simp [LMonoTy.substTyVars.map, len_map vt ts]

/-- The translation keeps the number of arguments. -/
theorem len_trMonos : ∀ (ts : List LMonoTy), (trMono.trMonos ts).length = ts.length
  | [] => rfl
  | _ :: ts => by simp [trMono.trMonos, len_trMonos ts]

/-- The translation of a type constructor applied to arguments translates the arguments. -/
theorem trMono_tcons_cons (n : String) (x : LMonoTy) (xs : List LMonoTy) :
    trMono (.tcons n (x :: xs)) = .tcons n (trMono.trMonos (x :: xs)) := by
  unfold trMono
  split <;> simp_all

/-- **The default value of a type the phase accepts is related to the default value of its
    translation.** -/
theorem encRel_default (vt : TyVarVal) (τ : LMonoTy) (hT : ∃ t', trTy {} τ = .ok t') :
    EncRel (tc := tcInterp) vt τ default default := by
  by_cases hfree : tyHasNonSmtStr τ = false
  · exact encRel_self_free vt hfree (fun σ => (default : TyDenote tcInterp vt σ))
  cases hsh : shape τ with
  | carrier c =>
    obtain ⟨rfl, hc⟩ := shape_carrier hsh
    cases c with
    | smt => exact absurd rfl hc
    | codePoints =>
      show (default : SortDenote tcInterp (.tcons "string" [])) =
        StrOf.toSmtEnc (c := .codePoints) (default : SortDenote tcInterp (.tcons "cpString" []))
      rw [default_smt, default_cp]; apply StrOf.ext; simp [StrOf.toSmtEnc, encList, PairCarrier.enc]
    | units =>
      show (default : SortDenote tcInterp (.tcons "string" [])) =
        StrOf.toSmtEnc (c := .units) (default : SortDenote tcInterp (.tcons "u16String" []))
      rw [default_smt, default_u16]; apply StrOf.ext; simp [StrOf.toSmtEnc, encList]
    | bytes =>
      show (default : SortDenote tcInterp (.tcons "string" [])) =
        StrOf.toSmtEnc (c := .bytes) (default : SortDenote tcInterp (.tcons "u8String" []))
      rw [default_smt, default_u8]; apply StrOf.ext; simp [StrOf.toSmtEnc, encList]
    | units32 =>
      show (default : SortDenote tcInterp (.tcons "string" [])) =
        StrOf.toSmtEnc (c := .units32) (default : SortDenote tcInterp (.tcons "u32String" []))
      rw [default_smt, default_u32]; apply StrOf.ext; simp [StrOf.toSmtEnc, encList, PairCarrier.enc]
  | arrow a b =>
    cases shape_arrow hsh
    show ∀ x y, EncRel vt a x y → EncRel vt b
      ((SortDenote.instInhabited (tcInterp := tcInterp) (.tcons "arrow" [_, _])).default x)
      ((SortDenote.instInhabited (tcInterp := tcInterp) (.tcons "arrow" [_, _])).default y)
    intro x y _
    rw [default_arrow, default_arrow]
    exact encRel_default vt b (trTy_arrow hT).2
  | map a b =>
    cases shape_map hsh
    show ∀ x y, EncRel vt a x y → EncRel vt b
      ((SortDenote.instInhabited (tcInterp := tcInterp) (.tcons "Map" [_, _])).default x)
      ((SortDenote.instInhabited (tcInterp := tcInterp) (.tcons "Map" [_, _])).default y)
    intro x y _
    rw [default_map, default_map]
    exact encRel_default vt b (trTy_map rfl hT).2
  | seq a =>
    cases shape_seq hsh
    show List.Rel₂ (EncRel vt a)
      (SortDenote.instInhabited (tcInterp := tcInterp) (.tcons "Sequence" [_])).default
      (SortDenote.instInhabited (tcInterp := tcInterp) (.tcons "Sequence" [_])).default
    rw [default_seq, default_seq]
    exact .nil
  | other =>
    refine (encRel_other vt hsh _ _).2 ?_
    obtain ⟨n, args, rfl⟩ : ∃ n args, τ = .tcons n args := by
      cases τ with
      | tcons n args => exact ⟨n, args, rfl⟩
      | _ => simp [tyHasNonSmtStr] at hfree
    obtain ⟨x, xs, rfl⟩ : ∃ x xs, args = x :: xs := by
      cases args with
      | cons x xs => exact ⟨x, xs, rfl⟩
      | nil =>
        exfalso
        simp only [tyHasNonSmtStr, tysHaveNonSmtStr, Bool.or_false, isNonSmtStrTyName,
          Bool.or_eq_true, beq_iff_eq, Bool.not_eq_false] at hfree
        rcases hfree with ((rfl | rfl) | rfl) | rfl <;> simp [shape] at hsh
    have hlen := len_map vt (x :: xs)
    have hlen' := len_map vt (trMono.trMonos (x :: xs))
    rw [len_trMonos] at hlen'
    have c1 : ¬(n = "arrow" ∧ (x :: xs).length = 2) := by
      rintro ⟨rfl, hl⟩
      match xs, hl with
      | [_], _ => simp [shape] at hsh
    have c2 : ¬(n = "Map" ∧ (x :: xs).length = 2) := by
      rintro ⟨rfl, hl⟩
      match xs, hl with
      | [_], _ => simp [shape] at hsh
    have c3 : ¬(n = "Sequence" ∧ (x :: xs).length = 1) := by
      rintro ⟨rfl, hl⟩
      match xs, hl with
      | [], _ => simp [shape] at hsh
    have c4 : ¬(n = "Set" ∧ (x :: xs).length = 1) := by
      rintro ⟨rfl, hl⟩
      match xs, hl with
      | [], _ =>
        have := trTy_set rfl hT
        simp [tyHasNonSmtStr, tysHaveNonSmtStr, isNonSmtStrTyName, this] at hfree
    rw [trMono_tcons_cons]
    refine heq_of_unit (sortDenote_unit _ _ (by simp [LMonoTy.substTyVars.map]) ?_ ?_ ?_ ?_)
      (sortDenote_unit _ _ (by simp [LMonoTy.substTyVars.map, trMono.trMonos]) ?_ ?_ ?_ ?_) _ _
    all_goals first
      | (rw [hlen]; assumption)
      | (rw [hlen']; assumption)
termination_by sizeOf τ
decreasing_by all_goals (simp_wf; subst_vars; simp only [LMonoTy.tcons.sizeOf_spec, List.cons.sizeOf_spec]; omega)

/-! ### The polymorphic functions -/

/-- `Sequence a`. -/
local notation "seqT" a => LMonoTy.tcons "Sequence" [a]

/-! #### Lists related element by element -/

/-- Repetitions of related values are related. -/
theorem rel₂_replicate {α β : Type} {R : α → β → Prop} {x : α} {x' : β} (hx : R x x') :
    ∀ (n : Nat), List.Rel₂ R (List.replicate n x) (List.replicate n x')
  | 0 => .nil
  | n + 1 => .cons hx (rel₂_replicate hx n)

/-- Two conditionals on the same condition, related branch by branch, are related. -/
theorem ite_rel {α β : Type} {R : α → β → Prop} {c : Prop} [Decidable c] {a b : α} {a' b' : β}
    (h1 : c → R a a') (h2 : ¬c → R b b') : R (if c then a else b) (if c then a' else b') := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]; exact h1 hc
  · simp only [hc, ↓reduceIte]; exact h2 hc

/-- **Indexing related sequences gives related values**, the default values out of range. -/
theorem enc_seqGet (vt : TyVarVal) {A : LMonoTy} (hT : ∃ t', trTy {} A = .ok t')
    {s : List (TyDenote tcInterp vt A)} {s' : List (TyDenote tcInterp vt (trMono A))}
    (hs : List.Rel₂ (EncRel vt A) s s') (i : Int) :
    EncRel vt A (seqGet (A.substTyVars vt) (A.substTyVars vt) s i)
      (seqGet ((trMono A).substTyVars vt) ((trMono A).substTyVars vt) s' i) := by
  unfold seqGet
  by_cases h : 0 ≤ i ∧ i.toNat < s.length
  · have h' : 0 ≤ i ∧ i.toNat < s'.length := ⟨h.1, hs.length_eq ▸ h.2⟩
    simp only [h, h', and_self, ↓reduceDIte, coeS_self]
    exact hs.getElem _ h.2 _
  · have h' : ¬(0 ≤ i ∧ i.toNat < s'.length) := fun h' => h ⟨h'.1, hs.length_eq ▸ h'.2⟩
    simp only [h, h', ↓reduceDIte]
    exact encRel_default vt A hT

/-! #### Sequences -/

/-- The model reads `Sequence.length` at a sequence type and at its translation as related
    functions: related sequences have the same length. -/
theorem enc_seqLength (vt : TyVarVal) (A : LMonoTy) :
    let ty : LMonoTy := .arrow (seqT A) .int
    EncRel (tc := tcInterp) vt ty (opInterp "Sequence.length" (ty.substTyVars vt))
      (opInterp "Sequence.length" ((trMono ty).substTyVars vt)) := by
  intro ty s s' hs
  erw [opInterp_seqLength, opInterp_seqLength]
  exact heq_of_eq (by rw [List.Rel₂.length_eq hs])

/-- The model's empty sequence at a sequence type is related to its empty sequence at the
    translation. -/
theorem enc_seqEmpty (vt : TyVarVal) (A : LMonoTy) :
    let ty : LMonoTy := seqT A
    EncRel (tc := tcInterp) vt ty (opInterp "Sequence.empty" (ty.substTyVars vt))
      (opInterp "Sequence.empty" ((trMono ty).substTyVars vt)) := by
  intro ty
  show List.Rel₂ (EncRel vt A) _ _
  erw [opInterp_seqEmpty, opInterp_seqEmpty]
  exact .nil

/-- The model reads `Sequence.append` at a sequence type and at its translation as related
    functions: appending related sequences gives related sequences. -/
theorem enc_seqAppend (vt : TyVarVal) (A : LMonoTy) :
    let ty : LMonoTy := .arrow (seqT A) (.arrow (seqT A) (seqT A))
    EncRel (tc := tcInterp) vt ty (opInterp "Sequence.append" (ty.substTyVars vt))
      (opInterp "Sequence.append" ((trMono ty).substTyVars vt)) := by
  intro ty s s' hs t t' ht
  erw [opInterp_seqAppend, opInterp_seqAppend]
  simp only [coeS_self_fun, List.map_id, List.map_id_fun]
  exact List.Rel₂.append hs ht

/-- The model reads `Sequence.select` at a sequence type and at its translation as related
    functions: indexing related sequences gives related elements. -/
theorem enc_seqSelect (vt : TyVarVal) (A : LMonoTy) (hT : ∃ t', trTy {} A = .ok t') :
    let ty : LMonoTy := .arrow (seqT A) (.arrow .int A)
    EncRel (tc := tcInterp) vt ty (opInterp "Sequence.select" (ty.substTyVars vt))
      (opInterp "Sequence.select" ((trMono ty).substTyVars vt)) := by
  intro ty s s' hs i i' hi
  obtain rfl : i' = i := (encRel_int vt i i').1 hi
  erw [opInterp_seqSelect, opInterp_seqSelect]
  exact enc_seqGet vt hT hs _

/-- The model reads `Sequence.build` at a sequence type and at its translation as related
    functions: extending related sequences by related elements gives related sequences. -/
theorem enc_seqBuild (vt : TyVarVal) (A : LMonoTy) :
    let ty : LMonoTy := .arrow (seqT A) (.arrow A (seqT A))
    EncRel (tc := tcInterp) vt ty (opInterp "Sequence.build" (ty.substTyVars vt))
      (opInterp "Sequence.build" ((trMono ty).substTyVars vt)) := by
  intro ty s s' hs x x' hx
  erw [opInterp_seqBuild, opInterp_seqBuild]
  simp only [coeS_self_fun, coeS_self, List.map_id]
  exact List.Rel₂.append hs (.cons hx .nil)

/-- The model reads `Sequence.update` at a sequence type and at its translation as related
    functions: updating related sequences at an index with related elements gives related
    sequences. -/
theorem enc_seqUpdate (vt : TyVarVal) (A : LMonoTy) :
    let ty : LMonoTy := .arrow (seqT A) (.arrow .int (.arrow A (seqT A)))
    EncRel (tc := tcInterp) vt ty (opInterp "Sequence.update" (ty.substTyVars vt))
      (opInterp "Sequence.update" ((trMono ty).substTyVars vt)) := by
  intro ty s s' hs i i' hi x x' hx
  obtain rfl : i' = i := (encRel_int vt i i').1 hi
  erw [opInterp_seqUpdate, opInterp_seqUpdate]
  simp only [coeS_self_fun, coeS_self, List.map_id]
  exact ite_rel (fun _ => hs.set hx _) (fun _ => hs)

/-- The model reads `Sequence.take` at a sequence type and at its translation as related
    functions: prefixes of related sequences are related. -/
theorem enc_seqTake (vt : TyVarVal) (A : LMonoTy) :
    let ty : LMonoTy := .arrow (seqT A) (.arrow .int (seqT A))
    EncRel (tc := tcInterp) vt ty (opInterp "Sequence.take" (ty.substTyVars vt))
      (opInterp "Sequence.take" ((trMono ty).substTyVars vt)) := by
  intro ty s s' hs n n' hn
  obtain rfl : n' = n := (encRel_int vt n n').1 hn
  erw [opInterp_seqTake, opInterp_seqTake]
  simp only [coeS_self_fun, List.map_id]
  exact hs.take _

/-- `Sequence.drop`; a negative count pads with default values, which are related. -/
theorem enc_seqDrop (vt : TyVarVal) (A : LMonoTy) (hT : ∃ t', trTy {} A = .ok t') :
    let ty : LMonoTy := .arrow (seqT A) (.arrow .int (seqT A))
    EncRel (tc := tcInterp) vt ty (opInterp "Sequence.drop" (ty.substTyVars vt))
      (opInterp "Sequence.drop" ((trMono ty).substTyVars vt)) := by
  intro ty s s' hs n n' hn
  obtain rfl : n' = n := (encRel_int vt n n').1 hn
  erw [opInterp_seqDrop, opInterp_seqDrop]
  simp only [coeS_self_fun, List.map_id]
  exact ite_rel (fun _ => hs.drop _)
    (fun _ => List.Rel₂.append (rel₂_replicate (encRel_default vt A hT) _) hs)

/-- The model reads `Sequence.contains` at a sequence type and at its translation as related
    functions, on elements at which equality is decided on the encodings. -/
theorem enc_seqContains (vt : TyVarVal) (A : LMonoTy) (hT : ∃ t', trTy {} A = .ok t')
    (hsafe : eqSafe {} A = true) :
    let ty : LMonoTy := .arrow (seqT A) (.arrow A .bool)
    EncRel (tc := tcInterp) vt ty (opInterp "Sequence.contains" (ty.substTyVars vt))
      (opInterp "Sequence.contains" ((trMono ty).substTyVars vt)) := by
  intro ty s s' hs v v' hv
  erw [opInterp_seqContains, opInterp_seqContains]
  refine heq_of_eq (decide_eq_decide.2 ?_)
  constructor
  · rintro ⟨i, h0, hl, he⟩
    exact ⟨i, h0, by rw [← hs.length_eq]; exact hl,
      (encRel_eq_iff vt A hsafe _ _ _ _ (enc_seqGet vt hT hs i) hv).1 he⟩
  · rintro ⟨i, h0, hl, he⟩
    exact ⟨i, h0, by rw [hs.length_eq]; exact hl,
      (encRel_eq_iff vt A hsafe _ _ _ _ (enc_seqGet vt hT hs i) hv).2 he⟩

/-! #### Maps -/

/-- `Map k v`. -/
local notation "mapT" k:max v:max => LMonoTy.tcons "Map" [k, v]

/-- The model reads `mapConst` at a map type and at its translation as related functions: the
    constant maps of related values are related. -/
theorem enc_mapConst (vt : TyVarVal) (K V : LMonoTy) :
    let ty : LMonoTy := .arrow V (mapT K V)
    EncRel (tc := tcInterp) vt ty (opInterp "mapConst" (ty.substTyVars vt))
      (opInterp "mapConst" ((trMono ty).substTyVars vt)) := by
  intro ty d d' hd x x' _
  erw [opInterp_mapConst, opInterp_mapConst]
  simp only [coeS_self]
  exact hd

/-- The model reads `select` at a map type and at its translation as related functions: related
    maps at related keys give related values. -/
theorem enc_mapSelect (vt : TyVarVal) (K V : LMonoTy) :
    let ty : LMonoTy := .arrow (mapT K V) (.arrow K V)
    EncRel (tc := tcInterp) vt ty (opInterp "select" (ty.substTyVars vt))
      (opInterp "select" ((trMono ty).substTyVars vt)) := by
  intro ty m m' hm x x' hx
  erw [opInterp_select, opInterp_select]
  simp only [coeS_self]
  exact hm x x' hx

/-- `update`, at keys holding no non-SMT string. -/
theorem enc_mapUpdate (vt : TyVarVal) (K V : LMonoTy) (hK : tyHasNonSmtStr K = false) :
    let ty : LMonoTy := .arrow (mapT K V) (.arrow K (.arrow V (mapT K V)))
    EncRel (tc := tcInterp) vt ty (opInterp "update" (ty.substTyVars vt))
      (opInterp "update" ((trMono ty).substTyVars vt)) := by
  intro ty m m' hm x x' hx y y' hy z z' hz
  erw [opInterp_update, opInterp_update]
  rw [coeS_self, coeS_self, coeS_self, coeS_self, coeS_self, coeS_self]
  have hzx : z = x ↔ z' = x' :=
    heq_eq_iff ((encRel_iff_heq vt K hK _ _).1 hz) ((encRel_iff_heq vt K hK _ _).1 hx)
  by_cases h : z = x
  · simp only [h, hzx.1 h, ↓reduceIte]; exact hy
  · have h' : ¬z' = x' := fun h' => h (hzx.2 h')
    simp only [h, h', ↓reduceIte]; exact hm z z' hz

/-! #### The separation-logic operators on map heaps -/

/-- The model gives `Map.split` its intended meaning. -/
theorem splitLaw_model : SplitLaw (tc := tcInterp) opInterp := fun k v h h₁ h₂ d => by
  have := opInterp_mapSplit k v h h₁ h₂ d
  exact this

/-- The model gives `Map.sepConj` its intended meaning. -/
theorem sepConjLaw_model : SepConjLaw (tc := tcInterp) opInterp := fun k v h P₁ P₂ d => by
  have := opInterp_mapSepConj k v h P₁ P₂ d
  exact this

/-- `Map.split`, at a heap type where equality is decided on the encodings. -/
theorem enc_mapSplit (vt : TyVarVal) (K V : LMonoTy) (hK : tyHasNonSmtStr K = false)
    (hV : eqSafe {} V = true) :
    let ty : LMonoTy := .arrow (mapT K V) (.arrow (mapT K V) (.arrow (mapT K V) (.arrow V .bool)))
    EncRel (tc := tcInterp) vt ty (opInterp "Map.split" (ty.substTyVars vt))
      (opInterp "Map.split" ((trMono ty).substTyVars vt)) :=
  enc_mapSplit_of vt splitLaw_model splitLaw_model K V hK hV

/-- `Map.sepConj`, at a heap type where equality is decided on the encodings. -/
theorem enc_mapSepConj (vt : TyVarVal) (K V : LMonoTy) (hK : tyHasNonSmtStr K = false)
    (hV : eqSafe {} V = true) :
    let ty : LMonoTy := .arrow (mapT K V) (.arrow (.arrow (mapT K V) .bool)
      (.arrow (.arrow (mapT K V) .bool) (.arrow V .bool)))
    EncRel (tc := tcInterp) vt ty (opInterp "Map.sepConj" (ty.substTyVars vt))
      (opInterp "Map.sepConj" ((trMono ty).substTyVars vt)) :=
  enc_mapSepConj_of vt sepConjLaw_model sepConjLaw_model K V hK hV

/-! #### Every function of `Core.Factory` the phase keeps -/

/-- A curried type mentions a non-SMT string exactly when its result or an argument does. -/
theorem tyHas_mkArrow' (o : LMonoTy) : ∀ (is : List LMonoTy),
    tyHasNonSmtStr (LMonoTy.mkArrow' o is) = tysHaveNonSmtStr (o :: is)
  | [] => by simp [LMonoTy.mkArrow', tysHaveNonSmtStr]
  | i :: is => by
    simp only [LMonoTy.mkArrow', LMonoTy.arrow, tyHasNonSmtStr, tysHaveNonSmtStr,
      isNonSmtStrTyName, tyHas_mkArrow' o is]
    simp [Bool.or_comm, Bool.or_left_comm]

/-- An instance of a signature without type variables and without non-SMT strings has none. -/
theorem instTy_free (f : LFunc CoreLParams) (S : Subst)
    (hstr : tysHaveNonSmtStr (f.output :: f.inputs.map Prod.snd) = false)
    (hcl : (f.output :: f.inputs.map Prod.snd).all (fun t => t.freeVars.isEmpty) = true) :
    tyHasNonSmtStr (f.instTy S) = false := by
  have hsub : ∀ t ∈ (f.output :: f.inputs.map Prod.snd), LMonoTy.subst S t = t := by
    intro t ht
    have h0 := List.all_eq_true.1 hcl t ht
    apply LMonoTy.subst_no_relevant_keys
    intro x hx
    simp only [List.isEmpty_iff] at h0
    rw [h0] at hx
    cases hx
  unfold LFuncG.instTy
  rw [hsub _ List.mem_cons_self,
    List.map_congr_left (fun t ht => hsub t (List.mem_cons_of_mem _ ht)), List.map_id',
    tyHas_mkArrow']
  exact hstr

-- One case per polymorphic function of `Core.Factory`, each looked up in the factory.
/-- **Every function of `Core.Factory` the phase keeps is interpreted on the encodings by the
    model**, at every instance of its signature that the phase accepts: the case of
    `TermProps.OpsEncoded` for the factory's functions. -/
theorem factory_opsEncoded (vt : TyVarVal) (name : String) (ty : LMonoTy)
    (hn : isNonSmtStrOpName name = false) (hc : cmpUnsafe {} name (some ty) = false)
    (hT : ∃ t', trTy {} ty = .ok t') (f : LFunc CoreLParams)
    (hf : Core.Factory.get? name = some f) (hinst : ∃ S, ty = f.instTy S) :
    EncRel (tc := tcInterp) vt ty (opInterp name (ty.substTyVars vt))
      (opInterp name ((trMono ty).substTyVars vt)) := by
  by_cases hfree : tyHasNonSmtStr ty = false
  · exact encRel_self_free vt hfree (fun σ => opInterp name (σ.substTyVars vt))
  obtain ⟨S, rfl⟩ := hinst
  obtain ⟨hmem, hname⟩ := get?_mem hf
  have hmem' : f ∈ Core.WFFactoryArray.map (·.func) := Lambda.FactoryG.ofArray_mem hmem
  obtain ⟨wf, hwf, rfl⟩ := Array.mem_map.1 hmem'
  have hsig := List.all_eq_true.1 factory_sigs wf (Array.mem_def.1 hwf)
  split at hsig
  · simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hsig
    rcases hsig with hns | ⟨hstr, hcl⟩
    · have hflag := nonSmtNames_flagged _ (by simpa using hns)
      rw [hname, hn] at hflag
      cases hflag
    · exact absurd (instTy_free _ S hstr hcl) hfree
  · have hp : wf.func.name.name ∈ polyNames := by simpa using hsig
    rw [hname] at hp
    simp only [polyNames, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- `mapConst`
      have e : wf.func = mapConstFunc.func :=
        Option.some.inj (hf.symm.trans (get?_wf (wf := mapConstFunc) (by wf_mem_deep)))
      rw [e] at hT hc hfree ⊢
      generalize hty : mapConstFunc.func.instTy S = T at hT hc hfree ⊢
      simp only [LFuncG.instTy] at hty
      rw [show mapConstFunc.func.inputs.map Prod.snd = ([.ftvar "v"] : List LMonoTy) from rfl,
        show mapConstFunc.func.output = (.tcons "Map" [.ftvar "k", .ftvar "v"] : LMonoTy) from rfl] at hty
      simp only [List.map, LMonoTy.subst_tcons, LMonoTys.subst_eq_map, LMonoTy.mkArrow'] at hty
      subst hty
      exact enc_mapConst vt _ _
    · -- `select`
      have e : wf.func = mapSelectFunc.func :=
        Option.some.inj (hf.symm.trans (get?_wf (wf := mapSelectFunc) (by wf_mem_deep)))
      rw [e] at hT hc hfree ⊢
      generalize hty : mapSelectFunc.func.instTy S = T at hT hc hfree ⊢
      simp only [LFuncG.instTy] at hty
      rw [show mapSelectFunc.func.inputs.map Prod.snd = ([.tcons "Map" [.ftvar "k", .ftvar "v"], .ftvar "k"] : List LMonoTy) from rfl,
        show mapSelectFunc.func.output = (.ftvar "v" : LMonoTy) from rfl] at hty
      simp only [List.map, LMonoTy.subst_tcons, LMonoTys.subst_eq_map, LMonoTy.mkArrow'] at hty
      subst hty
      exact enc_mapSelect vt _ _
    · -- `update`
      have e : wf.func = mapUpdateFunc.func :=
        Option.some.inj (hf.symm.trans (get?_wf (wf := mapUpdateFunc) (by wf_mem_deep)))
      rw [e] at hT hc hfree ⊢
      generalize hty : mapUpdateFunc.func.instTy S = T at hT hc hfree ⊢
      simp only [LFuncG.instTy] at hty
      rw [show mapUpdateFunc.func.inputs.map Prod.snd = ([.tcons "Map" [.ftvar "k", .ftvar "v"], .ftvar "k", .ftvar "v"] : List LMonoTy) from rfl,
        show mapUpdateFunc.func.output = (.tcons "Map" [.ftvar "k", .ftvar "v"] : LMonoTy) from rfl] at hty
      simp only [List.map, LMonoTy.subst_tcons, LMonoTys.subst_eq_map, LMonoTy.mkArrow'] at hty
      subst hty
      exact enc_mapUpdate vt _ _ (trTy_map rfl (trTy_arrow hT).1).1
    · -- `Set.empty`
      have e : wf.func = setEmptyFunc.func :=
        Option.some.inj (hf.symm.trans (get?_wf (wf := setEmptyFunc) (by wf_mem_deep)))
      rw [e] at hT hc hfree ⊢
      generalize hty : setEmptyFunc.func.instTy S = T at hT hc hfree ⊢
      simp only [LFuncG.instTy] at hty
      rw [show setEmptyFunc.func.inputs.map Prod.snd = ([] : List LMonoTy) from rfl,
        show setEmptyFunc.func.output = (.tcons "Set" [.ftvar "a"] : LMonoTy) from rfl] at hty
      simp only [List.map, LMonoTy.subst_tcons, LMonoTys.subst_eq_map, LMonoTy.mkArrow'] at hty
      subst hty
      exact absurd (by simp [tyHasNonSmtStr, tysHaveNonSmtStr, isNonSmtStrTyName, trTy_set rfl hT]) hfree
    · -- `Set.contains`
      have e : wf.func = setContainsFunc.func :=
        Option.some.inj (hf.symm.trans (get?_wf (wf := setContainsFunc) (by wf_mem_deep)))
      rw [e] at hT hc hfree ⊢
      generalize hty : setContainsFunc.func.instTy S = T at hT hc hfree ⊢
      simp only [LFuncG.instTy] at hty
      rw [show setContainsFunc.func.inputs.map Prod.snd = ([.tcons "Set" [.ftvar "a"], .ftvar "a"] : List LMonoTy) from rfl,
        show setContainsFunc.func.output = (.tcons "bool" [] : LMonoTy) from rfl] at hty
      simp only [List.map, LMonoTy.subst_tcons, LMonoTys.subst_eq_map, LMonoTy.mkArrow'] at hty
      subst hty
      exact absurd (by simp [tyHasNonSmtStr, tysHaveNonSmtStr, isNonSmtStrTyName,
        trTy_set rfl (trTy_arrow hT).1]) hfree
    · -- `Set.insert`
      have e : wf.func = setInsertFunc.func :=
        Option.some.inj (hf.symm.trans (get?_wf (wf := setInsertFunc) (by wf_mem_deep)))
      rw [e] at hT hc hfree ⊢
      generalize hty : setInsertFunc.func.instTy S = T at hT hc hfree ⊢
      simp only [LFuncG.instTy] at hty
      rw [show setInsertFunc.func.inputs.map Prod.snd = ([.tcons "Set" [.ftvar "a"], .ftvar "a"] : List LMonoTy) from rfl,
        show setInsertFunc.func.output = (.tcons "Set" [.ftvar "a"] : LMonoTy) from rfl] at hty
      simp only [List.map, LMonoTy.subst_tcons, LMonoTys.subst_eq_map, LMonoTy.mkArrow'] at hty
      subst hty
      exact absurd (by simp [tyHasNonSmtStr, tysHaveNonSmtStr, isNonSmtStrTyName,
        trTy_set rfl (trTy_arrow hT).1]) hfree
    · -- `Set.remove`
      have e : wf.func = setRemoveFunc.func :=
        Option.some.inj (hf.symm.trans (get?_wf (wf := setRemoveFunc) (by wf_mem_deep)))
      rw [e] at hT hc hfree ⊢
      generalize hty : setRemoveFunc.func.instTy S = T at hT hc hfree ⊢
      simp only [LFuncG.instTy] at hty
      rw [show setRemoveFunc.func.inputs.map Prod.snd = ([.tcons "Set" [.ftvar "a"], .ftvar "a"] : List LMonoTy) from rfl,
        show setRemoveFunc.func.output = (.tcons "Set" [.ftvar "a"] : LMonoTy) from rfl] at hty
      simp only [List.map, LMonoTy.subst_tcons, LMonoTys.subst_eq_map, LMonoTy.mkArrow'] at hty
      subst hty
      exact absurd (by simp [tyHasNonSmtStr, tysHaveNonSmtStr, isNonSmtStrTyName,
        trTy_set rfl (trTy_arrow hT).1]) hfree
    · -- `Set.union`
      have e : wf.func = setUnionFunc.func :=
        Option.some.inj (hf.symm.trans (get?_wf (wf := setUnionFunc) (by wf_mem_deep)))
      rw [e] at hT hc hfree ⊢
      generalize hty : setUnionFunc.func.instTy S = T at hT hc hfree ⊢
      simp only [LFuncG.instTy] at hty
      rw [show setUnionFunc.func.inputs.map Prod.snd = ([.tcons "Set" [.ftvar "a"], .tcons "Set" [.ftvar "a"]] : List LMonoTy) from rfl,
        show setUnionFunc.func.output = (.tcons "Set" [.ftvar "a"] : LMonoTy) from rfl] at hty
      simp only [List.map, LMonoTy.subst_tcons, LMonoTys.subst_eq_map, LMonoTy.mkArrow'] at hty
      subst hty
      exact absurd (by simp [tyHasNonSmtStr, tysHaveNonSmtStr, isNonSmtStrTyName,
        trTy_set rfl (trTy_arrow hT).1]) hfree
    · -- `Set.intersect`
      have e : wf.func = setIntersectFunc.func :=
        Option.some.inj (hf.symm.trans (get?_wf (wf := setIntersectFunc) (by wf_mem_deep)))
      rw [e] at hT hc hfree ⊢
      generalize hty : setIntersectFunc.func.instTy S = T at hT hc hfree ⊢
      simp only [LFuncG.instTy] at hty
      rw [show setIntersectFunc.func.inputs.map Prod.snd = ([.tcons "Set" [.ftvar "a"], .tcons "Set" [.ftvar "a"]] : List LMonoTy) from rfl,
        show setIntersectFunc.func.output = (.tcons "Set" [.ftvar "a"] : LMonoTy) from rfl] at hty
      simp only [List.map, LMonoTy.subst_tcons, LMonoTys.subst_eq_map, LMonoTy.mkArrow'] at hty
      subst hty
      exact absurd (by simp [tyHasNonSmtStr, tysHaveNonSmtStr, isNonSmtStrTyName,
        trTy_set rfl (trTy_arrow hT).1]) hfree
    · -- `Set.difference`
      have e : wf.func = setDifferenceFunc.func :=
        Option.some.inj (hf.symm.trans (get?_wf (wf := setDifferenceFunc) (by wf_mem_deep)))
      rw [e] at hT hc hfree ⊢
      generalize hty : setDifferenceFunc.func.instTy S = T at hT hc hfree ⊢
      simp only [LFuncG.instTy] at hty
      rw [show setDifferenceFunc.func.inputs.map Prod.snd = ([.tcons "Set" [.ftvar "a"], .tcons "Set" [.ftvar "a"]] : List LMonoTy) from rfl,
        show setDifferenceFunc.func.output = (.tcons "Set" [.ftvar "a"] : LMonoTy) from rfl] at hty
      simp only [List.map, LMonoTy.subst_tcons, LMonoTys.subst_eq_map, LMonoTy.mkArrow'] at hty
      subst hty
      exact absurd (by simp [tyHasNonSmtStr, tysHaveNonSmtStr, isNonSmtStrTyName,
        trTy_set rfl (trTy_arrow hT).1]) hfree
    · -- `Sequence.length`
      have e : wf.func = seqLengthFunc.func :=
        Option.some.inj (hf.symm.trans (get?_wf (wf := seqLengthFunc) (by wf_mem_deep)))
      rw [e] at hT hc hfree ⊢
      generalize hty : seqLengthFunc.func.instTy S = T at hT hc hfree ⊢
      simp only [LFuncG.instTy] at hty
      rw [show seqLengthFunc.func.inputs.map Prod.snd = ([.tcons "Sequence" [.ftvar "a"]] : List LMonoTy) from rfl,
        show seqLengthFunc.func.output = (.tcons "int" [] : LMonoTy) from rfl] at hty
      simp only [List.map, LMonoTy.subst_tcons, LMonoTys.subst_eq_map, LMonoTy.mkArrow'] at hty
      subst hty
      exact enc_seqLength vt _
    · -- `Sequence.empty`
      have e : wf.func = seqEmptyFunc.func :=
        Option.some.inj (hf.symm.trans (get?_wf (wf := seqEmptyFunc) (by wf_mem_deep)))
      rw [e] at hT hc hfree ⊢
      generalize hty : seqEmptyFunc.func.instTy S = T at hT hc hfree ⊢
      simp only [LFuncG.instTy] at hty
      rw [show seqEmptyFunc.func.inputs.map Prod.snd = ([] : List LMonoTy) from rfl,
        show seqEmptyFunc.func.output = (.tcons "Sequence" [.ftvar "a"] : LMonoTy) from rfl] at hty
      simp only [List.map, LMonoTy.subst_tcons, LMonoTys.subst_eq_map, LMonoTy.mkArrow'] at hty
      subst hty
      exact enc_seqEmpty vt _
    · -- `Sequence.append`
      have e : wf.func = seqAppendFunc.func :=
        Option.some.inj (hf.symm.trans (get?_wf (wf := seqAppendFunc) (by wf_mem_deep)))
      rw [e] at hT hc hfree ⊢
      generalize hty : seqAppendFunc.func.instTy S = T at hT hc hfree ⊢
      simp only [LFuncG.instTy] at hty
      rw [show seqAppendFunc.func.inputs.map Prod.snd = ([.tcons "Sequence" [.ftvar "a"], .tcons "Sequence" [.ftvar "a"]] : List LMonoTy) from rfl,
        show seqAppendFunc.func.output = (.tcons "Sequence" [.ftvar "a"] : LMonoTy) from rfl] at hty
      simp only [List.map, LMonoTy.subst_tcons, LMonoTys.subst_eq_map, LMonoTy.mkArrow'] at hty
      subst hty
      exact enc_seqAppend vt _
    · -- `Sequence.select`
      have e : wf.func = seqSelectFunc.func :=
        Option.some.inj (hf.symm.trans (get?_wf (wf := seqSelectFunc) (by wf_mem_deep)))
      rw [e] at hT hc hfree ⊢
      generalize hty : seqSelectFunc.func.instTy S = T at hT hc hfree ⊢
      simp only [LFuncG.instTy] at hty
      rw [show seqSelectFunc.func.inputs.map Prod.snd = ([.tcons "Sequence" [.ftvar "a"], .tcons "int" []] : List LMonoTy) from rfl,
        show seqSelectFunc.func.output = (.ftvar "a" : LMonoTy) from rfl] at hty
      simp only [List.map, LMonoTy.subst_tcons, LMonoTys.subst_eq_map, LMonoTy.mkArrow'] at hty
      subst hty
      exact enc_seqSelect vt _ (trTy_seq (trTy_arrow hT).1)
    · -- `Sequence.select!`
      have e : wf.func = seqSelectUnsafeFunc.func :=
        Option.some.inj (hf.symm.trans (get?_wf (wf := seqSelectUnsafeFunc) (by wf_mem_deep)))
      rw [e] at hT hc hfree ⊢
      generalize hty : seqSelectUnsafeFunc.func.instTy S = T at hT hc hfree ⊢
      simp only [LFuncG.instTy] at hty
      rw [show seqSelectUnsafeFunc.func.inputs.map Prod.snd = ([.tcons "Sequence" [.ftvar "a"], .tcons "int" []] : List LMonoTy) from rfl,
        show seqSelectUnsafeFunc.func.output = (.ftvar "a" : LMonoTy) from rfl] at hty
      simp only [List.map, LMonoTy.subst_tcons, LMonoTys.subst_eq_map, LMonoTy.mkArrow'] at hty
      subst hty
      rw [opInterp_seqSelectBang]
      exact enc_seqSelect vt _ (trTy_seq (trTy_arrow hT).1)
    · -- `Sequence.build`
      have e : wf.func = seqBuildFunc.func :=
        Option.some.inj (hf.symm.trans (get?_wf (wf := seqBuildFunc) (by wf_mem_deep)))
      rw [e] at hT hc hfree ⊢
      generalize hty : seqBuildFunc.func.instTy S = T at hT hc hfree ⊢
      simp only [LFuncG.instTy] at hty
      rw [show seqBuildFunc.func.inputs.map Prod.snd = ([.tcons "Sequence" [.ftvar "a"], .ftvar "a"] : List LMonoTy) from rfl,
        show seqBuildFunc.func.output = (.tcons "Sequence" [.ftvar "a"] : LMonoTy) from rfl] at hty
      simp only [List.map, LMonoTy.subst_tcons, LMonoTys.subst_eq_map, LMonoTy.mkArrow'] at hty
      subst hty
      exact enc_seqBuild vt _
    · -- `Sequence.update`
      have e : wf.func = seqUpdateFunc.func :=
        Option.some.inj (hf.symm.trans (get?_wf (wf := seqUpdateFunc) (by wf_mem_deep)))
      rw [e] at hT hc hfree ⊢
      generalize hty : seqUpdateFunc.func.instTy S = T at hT hc hfree ⊢
      simp only [LFuncG.instTy] at hty
      rw [show seqUpdateFunc.func.inputs.map Prod.snd = ([.tcons "Sequence" [.ftvar "a"], .tcons "int" [], .ftvar "a"] : List LMonoTy) from rfl,
        show seqUpdateFunc.func.output = (.tcons "Sequence" [.ftvar "a"] : LMonoTy) from rfl] at hty
      simp only [List.map, LMonoTy.subst_tcons, LMonoTys.subst_eq_map, LMonoTy.mkArrow'] at hty
      subst hty
      exact enc_seqUpdate vt _
    · -- `Sequence.update!`
      have e : wf.func = seqUpdateUnsafeFunc.func :=
        Option.some.inj (hf.symm.trans (get?_wf (wf := seqUpdateUnsafeFunc) (by wf_mem_deep)))
      rw [e] at hT hc hfree ⊢
      generalize hty : seqUpdateUnsafeFunc.func.instTy S = T at hT hc hfree ⊢
      simp only [LFuncG.instTy] at hty
      rw [show seqUpdateUnsafeFunc.func.inputs.map Prod.snd = ([.tcons "Sequence" [.ftvar "a"], .tcons "int" [], .ftvar "a"] : List LMonoTy) from rfl,
        show seqUpdateUnsafeFunc.func.output = (.tcons "Sequence" [.ftvar "a"] : LMonoTy) from rfl] at hty
      simp only [List.map, LMonoTy.subst_tcons, LMonoTys.subst_eq_map, LMonoTy.mkArrow'] at hty
      subst hty
      rw [opInterp_seqUpdateBang]
      exact enc_seqUpdate vt _
    · -- `Sequence.contains`
      have e : wf.func = seqContainsFunc.func :=
        Option.some.inj (hf.symm.trans (get?_wf (wf := seqContainsFunc) (by wf_mem_deep)))
      rw [e] at hT hc hfree ⊢
      generalize hty : seqContainsFunc.func.instTy S = T at hT hc hfree ⊢
      simp only [LFuncG.instTy] at hty
      rw [show seqContainsFunc.func.inputs.map Prod.snd = ([.tcons "Sequence" [.ftvar "a"], .ftvar "a"] : List LMonoTy) from rfl,
        show seqContainsFunc.func.output = (.tcons "bool" [] : LMonoTy) from rfl] at hty
      simp only [List.map, LMonoTy.subst_tcons, LMonoTys.subst_eq_map, LMonoTy.mkArrow'] at hty
      subst hty
      have hsafe : eqSafe {} (LMonoTy.subst S (.ftvar "a")) = true := by
        simpa [cmpUnsafe, LMonoTy.arrow, seqContains_base] using hc
      exact enc_seqContains vt _ (trTy_seq (trTy_arrow hT).1) hsafe
    · -- `Sequence.take`
      have e : wf.func = seqTakeFunc.func :=
        Option.some.inj (hf.symm.trans (get?_wf (wf := seqTakeFunc) (by wf_mem_deep)))
      rw [e] at hT hc hfree ⊢
      generalize hty : seqTakeFunc.func.instTy S = T at hT hc hfree ⊢
      simp only [LFuncG.instTy] at hty
      rw [show seqTakeFunc.func.inputs.map Prod.snd = ([.tcons "Sequence" [.ftvar "a"], .tcons "int" []] : List LMonoTy) from rfl,
        show seqTakeFunc.func.output = (.tcons "Sequence" [.ftvar "a"] : LMonoTy) from rfl] at hty
      simp only [List.map, LMonoTy.subst_tcons, LMonoTys.subst_eq_map, LMonoTy.mkArrow'] at hty
      subst hty
      exact enc_seqTake vt _
    · -- `Sequence.take!`
      have e : wf.func = seqTakeUnsafeFunc.func :=
        Option.some.inj (hf.symm.trans (get?_wf (wf := seqTakeUnsafeFunc) (by wf_mem_deep)))
      rw [e] at hT hc hfree ⊢
      generalize hty : seqTakeUnsafeFunc.func.instTy S = T at hT hc hfree ⊢
      simp only [LFuncG.instTy] at hty
      rw [show seqTakeUnsafeFunc.func.inputs.map Prod.snd = ([.tcons "Sequence" [.ftvar "a"], .tcons "int" []] : List LMonoTy) from rfl,
        show seqTakeUnsafeFunc.func.output = (.tcons "Sequence" [.ftvar "a"] : LMonoTy) from rfl] at hty
      simp only [List.map, LMonoTy.subst_tcons, LMonoTys.subst_eq_map, LMonoTy.mkArrow'] at hty
      subst hty
      rw [opInterp_seqTakeBang]
      exact enc_seqTake vt _
    · -- `Sequence.drop`
      have e : wf.func = seqDropFunc.func :=
        Option.some.inj (hf.symm.trans (get?_wf (wf := seqDropFunc) (by wf_mem_deep)))
      rw [e] at hT hc hfree ⊢
      generalize hty : seqDropFunc.func.instTy S = T at hT hc hfree ⊢
      simp only [LFuncG.instTy] at hty
      rw [show seqDropFunc.func.inputs.map Prod.snd = ([.tcons "Sequence" [.ftvar "a"], .tcons "int" []] : List LMonoTy) from rfl,
        show seqDropFunc.func.output = (.tcons "Sequence" [.ftvar "a"] : LMonoTy) from rfl] at hty
      simp only [List.map, LMonoTy.subst_tcons, LMonoTys.subst_eq_map, LMonoTy.mkArrow'] at hty
      subst hty
      exact enc_seqDrop vt _ (trTy_seq (trTy_arrow hT).1)
    · -- `Sequence.drop!`
      have e : wf.func = seqDropUnsafeFunc.func :=
        Option.some.inj (hf.symm.trans (get?_wf (wf := seqDropUnsafeFunc) (by wf_mem_deep)))
      rw [e] at hT hc hfree ⊢
      generalize hty : seqDropUnsafeFunc.func.instTy S = T at hT hc hfree ⊢
      simp only [LFuncG.instTy] at hty
      rw [show seqDropUnsafeFunc.func.inputs.map Prod.snd = ([.tcons "Sequence" [.ftvar "a"], .tcons "int" []] : List LMonoTy) from rfl,
        show seqDropUnsafeFunc.func.output = (.tcons "Sequence" [.ftvar "a"] : LMonoTy) from rfl] at hty
      simp only [List.map, LMonoTy.subst_tcons, LMonoTys.subst_eq_map, LMonoTy.mkArrow'] at hty
      subst hty
      rw [opInterp_seqDropBang]
      exact enc_seqDrop vt _ (trTy_seq (trTy_arrow hT).1)
    · -- `TriggerGroup.addTrigger`
      have e : wf.func = addTriggerFunc.func :=
        Option.some.inj (hf.symm.trans (get?_wf (wf := addTriggerFunc) (by wf_mem_deep)))
      rw [e] at hT hc hfree ⊢
      generalize hty : addTriggerFunc.func.instTy S = T at hT hc hfree ⊢
      simp only [LFuncG.instTy] at hty
      rw [show addTriggerFunc.func.inputs.map Prod.snd = ([.ftvar "a", .tcons "TriggerGroup" []] : List LMonoTy) from rfl,
        show addTriggerFunc.func.output = (.tcons "TriggerGroup" [] : LMonoTy) from rfl] at hty
      simp only [List.map, LMonoTy.subst_tcons, LMonoTys.subst_eq_map, LMonoTy.mkArrow'] at hty
      subst hty
      have hl : Core.Factory.get? "TriggerGroup.addTrigger" = some addTriggerFunc.func :=
        get?_wf (wf := addTriggerFunc) (by wf_mem_deep)
      simp only [opInterp, hl]
      exact encRel_default vt _ hT
    · -- `Set#diff`: `trTy` refuses a set of a type holding a non-SMT string.
      have e : wf.func = setDiffFunc.func :=
        Option.some.inj (hf.symm.trans (get?_wf (wf := setDiffFunc) (by wf_mem_deep)))
      rw [e] at hT hc hfree ⊢
      generalize hty : setDiffFunc.func.instTy S = T at hT hc hfree ⊢
      simp only [LFuncG.instTy] at hty
      rw [show setDiffFunc.func.inputs.map Prod.snd =
          ([.tcons "Set" [.ftvar "a"], .tcons "Set" [.ftvar "a"]] : List LMonoTy) from rfl,
        show setDiffFunc.func.output = (.ftvar "a" : LMonoTy) from rfl] at hty
      simp only [List.map, LMonoTy.subst_tcons, LMonoTys.subst_eq_map, LMonoTy.mkArrow'] at hty
      subst hty
      exact absurd (by simp [tyHasNonSmtStr, tysHaveNonSmtStr, isNonSmtStrTyName,
        trTy_set rfl (trTy_arrow hT).1]) hfree
    · -- `Map.split`: at an `eqSafe` heap type (`cmpUnsafe` fails closed elsewhere).
      have e : wf.func = mapSplitFunc.func :=
        Option.some.inj (hf.symm.trans (get?_wf (wf := mapSplitFunc) (by wf_mem_deep)))
      rw [e] at hT hc hfree ⊢
      generalize hty : mapSplitFunc.func.instTy S = T at hT hc hfree ⊢
      simp only [LFuncG.instTy] at hty
      rw [show mapSplitFunc.func.inputs.map Prod.snd =
          ([.tcons "Map" [.ftvar "k", .ftvar "v"], .tcons "Map" [.ftvar "k", .ftvar "v"], .tcons "Map" [.ftvar "k", .ftvar "v"], .ftvar "v"] : List LMonoTy) from rfl,
        show mapSplitFunc.func.output = (.tcons "bool" [] : LMonoTy) from rfl] at hty
      simp only [List.map, LMonoTy.subst_tcons, LMonoTys.subst_eq_map, LMonoTy.mkArrow'] at hty
      subst hty
      have hb : Core.NameMangling.demangledBaseNameAnyPrefix "Map.split" = "Map.split" :=
        by decide
      have hc' : eqSafe {} (mapT (LMonoTy.subst S (.ftvar "k")) (LMonoTy.subst S (.ftvar "v"))) =
          true := by
        simpa [cmpUnsafe, hb, LMonoTy.arrow] using hc
      simp only [eqSafe, Bool.and_eq_true, Bool.not_eq_true'] at hc'
      exact enc_mapSplit vt _ _ hc'.1 hc'.2
    · -- `Map.sepConj`: at an `eqSafe` heap type (`cmpUnsafe` fails closed elsewhere).
      have e : wf.func = mapSepConjFunc.func :=
        Option.some.inj (hf.symm.trans (get?_wf (wf := mapSepConjFunc) (by wf_mem_deep)))
      rw [e] at hT hc hfree ⊢
      generalize hty : mapSepConjFunc.func.instTy S = T at hT hc hfree ⊢
      simp only [LFuncG.instTy] at hty
      rw [show mapSepConjFunc.func.inputs.map Prod.snd =
          ([.tcons "Map" [.ftvar "k", .ftvar "v"], .tcons "arrow" [.tcons "Map" [.ftvar "k", .ftvar "v"], .tcons "bool" []], .tcons "arrow" [.tcons "Map" [.ftvar "k", .ftvar "v"], .tcons "bool" []], .ftvar "v"] : List LMonoTy) from rfl,
        show mapSepConjFunc.func.output = (.tcons "bool" [] : LMonoTy) from rfl] at hty
      simp only [List.map, LMonoTy.subst_tcons, LMonoTys.subst_eq_map, LMonoTy.mkArrow'] at hty
      subst hty
      have hb : Core.NameMangling.demangledBaseNameAnyPrefix "Map.sepConj" = "Map.sepConj" :=
        by decide
      have hc' : eqSafe {} (mapT (LMonoTy.subst S (.ftvar "k")) (LMonoTy.subst S (.ftvar "v"))) =
          true := by
        simpa [cmpUnsafe, hb, LMonoTy.arrow] using hc
      simp only [eqSafe, Bool.and_eq_true, Bool.not_eq_true'] at hc'
      exact enc_mapSepConj vt _ _ hc'.1 hc'.2
    · -- `Map.sepImp`: `cmpUnsafe` fails closed at every type holding a non-SMT string.
      have e : wf.func = mapSepImpFunc.func :=
        Option.some.inj (hf.symm.trans (get?_wf (wf := mapSepImpFunc) (by wf_mem_deep)))
      rw [e] at hT hc hfree ⊢
      generalize hty : mapSepImpFunc.func.instTy S = T at hT hc hfree ⊢
      simp only [LFuncG.instTy] at hty
      rw [show mapSepImpFunc.func.inputs.map Prod.snd =
          ([.tcons "Map" [.ftvar "k", .ftvar "v"], .tcons "arrow" [.tcons "Map" [.ftvar "k", .ftvar "v"], .tcons "bool" []], .tcons "arrow" [.tcons "Map" [.ftvar "k", .ftvar "v"], .tcons "bool" []], .ftvar "v"] : List LMonoTy) from rfl,
        show mapSepImpFunc.func.output = (.tcons "bool" [] : LMonoTy) from rfl] at hty
      simp only [List.map, LMonoTy.subst_tcons, LMonoTys.subst_eq_map, LMonoTy.mkArrow'] at hty
      subst hty
      have hb : Core.NameMangling.demangledBaseNameAnyPrefix "Map.sepImp" = "Map.sepImp" :=
        by decide
      exact absurd (by simpa [cmpUnsafe, hb] using hc) hfree

/-- A name not starting with `$` is no copy `monomorphizeFunctions` made. -/
theorem copyPrefixOf_none_of_head {name : String} (h : name.toList.head? ≠ some '$') :
    Core.NameMangling.copyPrefixOf? name = none := by
  unfold Core.NameMangling.copyPrefixOf?
  have hp : Core.NameMangling.monoPrefix.toList = '$' :: "__mono".toList := rfl
  dsimp only
  split
  · rename_i hcond
    exfalso
    simp only [Bool.and_eq_true] at hcond
    have h1 := hcond.1
    rw [hp] at h1
    cases hl : name.toList with
    | nil => rw [hl] at h1; simp at h1
    | cons c cs =>
      rw [hl] at h1 h
      simp only [List.head?_cons, ne_eq, Option.some.injEq] at h
      by_cases hc : c = '#'
      · simp [hc] at h1
      · simp only [List.takeWhile_cons, hc, bne_iff_ne, ne_eq, not_false_eq_true,
          ↓reduceIte, List.isPrefixOf_cons_cons, Bool.and_eq_true, beq_iff_eq] at h1
        exact h h1.1.symm
  · rfl

/-- No name of `Core.Factory` starts with `$`. Decided by the kernel. -/
theorem core_names_head : Core.WFFactoryArray.toList.all (fun wf =>
    wf.func.name.name.toList.head? != some '$') = true := by
  simp only [Core.WFFactoryArray, Array.toList_appendList]
  decide +kernel

/-- **A name of `Core.Factory` is no copy** `monomorphizeFunctions` made. -/
theorem core_copyPrefix_none {name : String} {f : LFunc CoreLParams}
    (hf : Core.Factory.get? name = some f) : Core.NameMangling.copyPrefixOf? name = none := by
  obtain ⟨hmem, hname⟩ := get?_mem hf
  have hmem' : f ∈ Core.WFFactoryArray.map (·.func) := Lambda.FactoryG.ofArray_mem hmem
  obtain ⟨wf, hwf, rfl⟩ := Array.mem_map.1 hmem'
  have hh := List.all_eq_true.1 core_names_head wf (Array.mem_def.1 hwf)
  rw [hname] at hh
  exact copyPrefixOf_none_of_head (by simpa using hh)

/-- **Every operator the phase keeps is interpreted on the encodings by the model**
    (`TermProps.OpsEncoded`, with the model as both interpretations): the functions of
    `Core.Factory` by `factory_opsEncoded`. -/
theorem opsEncoded (vt : TyVarVal) : OpsEncoded Core.Factory
    (tc := tcInterp) opInterp opInterp vt := by
  intro name ty hn hc _ _ hT ⟨f, hf, hinst⟩
  exact factory_opsEncoded vt name ty hn hc hT f hf hinst

/-! ## The function the phase reads `U16Str.CastU8` through off its precondition -/

/-- **The function the phase reads `U16Str.CastU8` through off its precondition is interpreted on
    the encodings by the model** (`TermProps.OffOps`, with the model as both interpretations):
    `StringsToSmt.CastU8Off` (under a root `P` naming no function of `Core.Factory`) is the
    constant empty string, and `CastU8` off its precondition the empty byte string
    (`castU8_off`), whose encoding is the empty string. -/
theorem offOps {P : String} (hcast : Core.Factory.get? (castU8OffName P) = none) :
    OffOps P (tc := tcInterp) opInterp opInterp where
  castU8Off vt x hg := by
    rw [castU8_off vt x hg]
    simp only [opInterp, hcast]
    show (SortDenote.instInhabited (tcInterp := tcInterp)
      (.tcons "arrow" [.tcons "string" [], .tcons "string" []])).default (StrOf.toSmtEnc x) = _
    rw [default_arrow]
    show (SortDenote.instInhabited (tcInterp := tcInterp) (.tcons "string" [])).default = _
    rw [default_smt]
    apply StrOf.ext
    rw [val_enc_id (by rfl), StrOf.val_empty, StrOf.val_empty]

/-! ## The hypotheses together, for Core's interpretation -/

/-- **The default valuations are related by the encoding** (`TermProps.FreeVarsEncoded`): every
    free variable denotes its type's default value, on both sides. -/
theorem freeVarsEncoded_default (vt : TyVarVal) :
    FreeVarsEncoded (tc := tcInterp) (fun _ _ => default) (fun _ _ => default) vt :=
  fun _ ty hT => encRel_default vt ty hT

end Core.StringsToSmt.Model

end
