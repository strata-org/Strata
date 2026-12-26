/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Analysis.WPPipelineSoundness.StandardModelExists
import all Strata.Languages.SMT.RegexMatch

/-! # Standard models read regular expressions as languages

`stringsToSmt` replaces `u16str.latin1(x)` by `str.in.re(x', r)`, with `r` the regular
expression `re.*(re.union(re.range("\0", "ÿ"), re.none()))`. For `x` the one-character string
`Ā` (code point 256), `u16str.latin1(x)` is false. So with `s` also `Ā`, the assertion
`u16str.latin1(x) == str.in.re(s, r)` holds in a model exactly when it reads `str.in.re(s, r)`
as false, while its translation `str.in.re(x', r) == str.in.re(s, r)` holds in every model.

This file checks that every model reading regular expressions as languages (`StandardRegex`)
reads `str.in.re(s, r)` as false, and that a model of `Core.Factory` reading maps as functions
and `Sequence.contains` as membership but `str.in.re` as `true` is not standard. -/

public section

namespace Core.Specification.Analysis.WPPipeline.StandardRegexTest

open Lambda Core.FactoryInterpModel Strata.SMT.Regex Core.ContextualRewrite

attribute [local instance] regexExt

/-- The sort `regex`. -/
local notation "reS" => LSort.tcons "regex" []

/-- The one-character string `Ā`. -/
def strA : Strata.SmtStr := Strata.SmtStr.ofCps [256] (by decide)

/-- The one-character string `\0`. -/
def strLo : Strata.SmtStr := Strata.SmtStr.ofCps [0] (by decide)

/-- The one-character string `ÿ`. -/
def strHi : Strata.SmtStr := Strata.SmtStr.ofCps [255] (by decide)

/-- The regular expression `stringsToSmt` gives `u16str.latin1`, read by `op`. -/
def latin1Re {tc : TyConstrInterp} (op : OpInterp tc) : SortDenote tc reS :=
  op "Re.Star" (arrowS reS reS) (op "Re.Union" (arrowS reS (arrowS reS reS))
    (op "Re.Range" (arrowS .string (arrowS .string reS)) strLo strHi) (op "Re.None" reS))

/-- Whether `op` reads `Ā` as matching `latin1Re`. -/
def inLatin1 {tc : TyConstrInterp} (op : OpInterp tc) : Bool :=
  op "Str.InRegEx" (arrowS .string (arrowS reS .bool)) strA (latin1Re op)

/-- **Every model reading regular expressions as languages reads `Ā` as not matching the
    regular expression of `u16str.latin1`**, as `u16str.latin1` reads `Ā`. -/
theorem inLatin1_of_standardRegex {tc : TyConstrInterp} {op : OpInterp tc}
    (h : StandardRegex op) : inLatin1 op = false := by
  obtain ⟨L, hL⟩ := h
  simp only [inLatin1, latin1Re, hL.inRe, hL.star, hL.union, hL.range, hL.none,
    decide_eq_false_iff_not]
  change ¬ Lang.Star (Lang.union (Lang.range 0 255) Lang.none) strA
  intro hs
  have hc : strA.cps = [256] := rfl
  generalize strA = x at hs hc
  induction hs with
  | nil => simp at hc
  | cons hu _ _ =>
    rcases hu with ⟨c, hcu, -, hle⟩ | hn
    · rw [Strata.SmtStr.append_cps, hcu] at hc
      exact absurd (List.cons.inj hc).1 (by omega)
    · exact hn

/-- An interpretation of the regular-expression operators reading `str.in.re` as `true`. -/
noncomputable def trueRegexOp : OpInterp tcInterp
  | "Str.InRegEx", .tcons "arrow" [.tcons "string" [], .tcons "arrow" [reS, .tcons "bool" []]] =>
    fun (_ : Strata.SmtStr) (_ : Lang) => true
  | _, s => (SortDenote.instInhabited s).default

/-- **The model of `Core.Factory` reading `str.in.re` as `true` reads `Ā` as matching the
    regular expression of `u16str.latin1`.** -/
theorem inLatin1_trueRegexOp : inLatin1 (regexModel trueRegexOp).opInterp = true := by
  show regexOp trueRegexOp "Str.InRegEx" (arrowS .string (arrowS reS .bool)) strA
    (latin1Re (regexOp trueRegexOp)) = true
  rw [regexOp_of_mem trueRegexOp (by decide)]
  rfl

/-- **That model reads maps as functions and `Sequence.contains` as membership, but does not
    read regular expressions as languages.** -/
theorem trueRegexOp_not_standard :
    StandardMaps (regexModel trueRegexOp).opInterp ∧
      StandardContains (regexModel trueRegexOp).opInterp ∧
      ¬ StandardRegex (regexModel trueRegexOp).opInterp :=
  ⟨regexModel_standardMaps _, regexModel_standardContains _, fun h => by
    simpa [inLatin1_trueRegexOp] using inLatin1_of_standardRegex h⟩

/-- info: 'Core.Specification.Analysis.WPPipeline.StandardRegexTest.inLatin1_of_standardRegex'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms inLatin1_of_standardRegex

/-- info: 'Core.Specification.Analysis.WPPipeline.StandardRegexTest.inLatin1_trueRegexOp'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms inLatin1_trueRegexOp

/-- info: 'Core.Specification.Analysis.WPPipeline.StandardRegexTest.trueRegexOp_not_standard'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms trueRegexOp_not_standard

end Core.Specification.Analysis.WPPipeline.StandardRegexTest

end
