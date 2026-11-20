/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
meta import Strata.Languages.Core.DDMTransform.Translate
meta import StrataDDM.Elab
meta import StrataDDM.BuiltinDialects.Init
meta import StrataDDM.Util.UStr

meta section
open Strata

/-! # Core's string evaluators agree with cvc5

Core evaluates `Str.Length`, `Str.Concat`, `Str.PrefixOf`, `Str.SuffixOf`, `Str.At`, `Str.Lt`,
`Str.Le`, `Str.ToCode`, `Str.FromCode`, `Str.FromInt`, `Str.ToInt`, `Str.Substr`,
`Str.IndexOf`, `Str.Contains` and `Str.Replace` on literals itself,
while the solver gives them their SMT-LIB meaning.
A lemma that Core's evaluator decides one way and the solver the other would be
proved or refuted depending on whether evaluation reached it first.

Each case below is one lemma over string arguments, verified twice:

* with the arguments written as literals, so Core's evaluator folds the lemma;
* with each argument a procedure parameter `assume`d equal to that literal, so the
  evaluator cannot fold it and cvc5 decides it.

Each line prints both verdicts, and who reached them: `evaluator` when no query
reached the solver, `cvc5` when one did. A line ending in `DISAGREE` is a lemma the
two decide differently.

The arguments are edge cases: empty strings, characters the SMT-LIB encoding
escapes (control characters, `"`, `\`, text that spells an SMT-LIB escape), code
points beyond the Basic Multilingual Plane up to `0x2FFFF`, the last code point of
SMT-LIB's string alphabet, equal strings, strings that are prefixes of each other,
and pairs whose order by code point differs from their order by UTF-16 code unit.
The arguments are Lean strings, which cannot hold a surrogate code point
(`0xD800`-`0xDFFF`), so no case's literal contains one; the string cases use the code points on
either side of that range, and
`str.from_code` is probed on the integers of the range itself.

`CoreEvalAgreementTest.lean` reuses this file's private `Case`, `Case.render`, `verdicts`,
`comparison` and `who` through `meta import all`: a change to one of them changes that test too.
-/

namespace Core.StringEvalAgreementTest

/-- The string made of the single code point `n`, which must be a Unicode scalar value:
    `Char.ofNat` would silently turn a surrogate or a value above `0x10FFFF` into `'\0'`. -/
private def cp (n : Nat) : String :=
  if n.isValidChar then String.singleton (Char.ofNat n)
  else panic! s!"cp: {n} is not a Unicode scalar value"

/-- The Core literal of the code points of `s`. -/
private def coreLit (s : String) : String :=
  (StrataDDM.UStrLit.mk .smt (s.toList.toArray.map Char.toNat)).format

/-- A lemma over string arguments: `$i` in `goal` stands for the `i`-th argument. -/
private structure Case where
  name : String
  goal : String
  args : List String

/-- `c.goal` with each `$i` replaced by `arg i`. -/
private def Case.render (c : Case) (arg : Nat → String) : String :=
  (List.range c.args.length).reverse.foldl
    (fun g i => g.replace s!"${i}" (arg i)) c.goal

/-- A procedure that asserts `c` on literals; `lit` spells an argument as a literal. -/
private def Case.onLiterals (c : Case) (lit : String → String := coreLit) : String :=
  let goal := c.render fun i => lit (c.args.getD i "")
  s!"procedure {c.name}_literals()\n\{\n  assert [{c.name}]: {goal};\n};\n"

/-- The parameter list `a0 : string, a1 : string, …` of `c`'s procedures. -/
private def Case.params (c : Case) : String :=
  ", ".intercalate ((List.range c.args.length).map (s!"a{·} : string"))

/-- A procedure that asserts `c` on parameters assumed equal to its literals. -/
private def Case.onParameters (c : Case) (lit : String → String := coreLit) : String :=
  let assumes := String.join <| c.args.zipIdx.map fun (a, i) =>
    s!"  assume a{i} == {lit a};\n"
  s!"procedure {c.name}_parameters({c.params})\n\{\n{assumes}  assert [{c.name}]: \
    {c.render (s!"a{·}")};\n};\n"

/-- A procedure that asserts `c` on unconstrained parameters. -/
private def Case.onFreeParameters (c : Case) : String :=
  s!"procedure {c.name}_free({c.params})\n\{\n  assert [{c.name}]: {c.render (s!"a{·}")};\n};\n"

/-- Parse the text of a Core program. -/
private def parseText (text : String) : IO Core.Program := do
  let dialects := StrataDDM.Elab.LoadedDialects.ofDialects! #[StrataDDM.initDialect, Strata.Core]
  let sp ← StrataDDM.Elab.parseStrataProgramFromDialect dialects "Core"
    (StrataDDM.Parser.stringInputContext ⟨"stringEvalAgreement"⟩ text)
  pure (TransM.run Inhabited.default (translateProgram sp)).fst

/-- How a verdict reports an SMT encoding error. -/
private def encodingError : String := "🚨 SMT Encoding Error!"

/-- `outcome` with an SMT encoding error cut to its kind, so the expected output does not
    depend on the wording of the encoder's message. -/
private def verdictKind (outcome : String) : String :=
  if (outcome.splitOn encodingError).length > 1 then encodingError else outcome

/-- The verdict on each obligation of `text`, and whether a query for it reached the
    solver, by label. The run leaves out contextual rewriting
    (`pipelineWithoutContextualRewrite`), so that every lemma reaches the solver. -/
private def verdicts (text : String) (solver := "cvc5") :
    IO (List (String × String × Bool)) := do
  let reached ← IO.mkRef ([] : List String)
  let mk : Core.MkDischargeFn := fun options counter dir vars md label cache captured pctx =>
    fun as goal ctx sat val defs decls => do
      reached.modify (label :: ·)
      Core.mkDischargeFn options counter dir vars md label cache captured pctx
        as goal ctx sat val defs decls
  let options := { Core.VerifyOptions.quiet with solver }
  let pipeline ← IO.ofExcept (Strata.Core.pipelineWithoutContextualRewrite options)
  match ← (Strata.Core.verifyProgram (← parseText text) options (pipeline := some pipeline)
      (mkDischarge := mk)).toBaseIO with
  | .error e => throw (IO.userError s!"verification failed: {e}")
  | .ok results =>
    let reached ← reached.get
    return results.toList.map fun r =>
      let label := r.obligation.label
      (label, verdictKind r.formatOutcome, reached.contains label)

/-- How the two verdicts compare: nothing when they are equal, `DISAGREE` when both sides
    decided and differ, and `fail-closed` when the solver side is an
    encoding error, which refuses the lemma instead of deciding it. -/
private def comparison (l p : String) : String :=
  if l == p then ""
  else if p == encodingError then
    " fail-closed"
  else " DISAGREE"

/-- Who reached a verdict: `cvc5` when a query reached the solver, `evaluator` otherwise. -/
private def who (solver : Bool) : String := if solver then "cvc5" else "evaluator"

/-- Verify each case as the procedures `left c` and `right c`, and print the line `line`
    makes of the two verdicts, each with whether a query reached the solver. -/
private def compare (cases : List Case) (left right : Case → String)
    (line : Case → String × Bool → String × Bool → IO String) : IO Unit := do
  let onLeft ← verdicts (String.join (cases.map left))
  let onRight ← verdicts (String.join (cases.map right))
  for c in cases do
    match onLeft.lookup c.name, onRight.lookup c.name with
    | some l, some r => IO.println (← line c l r)
    | _, _ => IO.println s!"{c.name}: missing obligation"

/-- Print, for each case, the verdict on literals and the verdict on parameters. Fails if
    a parameter lemma did not reach the solver: the pipeline would then have folded it
    with the assumed equalities, and the case would compare the evaluator with itself. -/
private def check (cases : List Case) : IO Unit :=
  compare cases Case.onLiterals Case.onParameters fun c (l, ls) (p, ps) => do
    unless ps do
      throw (IO.userError s!"{c.name}: the parameter lemma did not reach the solver")
    pure s!"{c.name}: {who ls} {l}, {who ps} {p}{comparison l p}"

/-! ## Length -/

/--
info: len_empty: evaluator ✅ pass, cvc5 ✅ pass
len_controls: evaluator ✅ pass, cvc5 ✅ pass
len_quote_backslash: evaluator ✅ pass, cvc5 ✅ pass
len_escape_text: evaluator ✅ pass, cvc5 ✅ pass
len_bmp_edges: evaluator ✅ pass, cvc5 ✅ pass
len_astral: evaluator ✅ pass, cvc5 ✅ pass
len_last_plane: evaluator ✅ pass, cvc5 ✅ pass
-/
#guard_msgs in
#eval check [
  ⟨"len_empty", "str.len($0) == 0", [""]⟩,
  ⟨"len_controls", "str.len($0) == 4", ["\x00\n\t\x7f"]⟩,
  ⟨"len_quote_backslash", "str.len($0) == 2", ["\"\\"]⟩,
  ⟨"len_escape_text", "str.len($0) == 6", ["\\u{41}"]⟩,
  ⟨"len_bmp_edges", "str.len($0) == 2", [cp 0xD7FF ++ cp 0xE000]⟩,
  ⟨"len_astral", "str.len($0) == 1", [cp 0x1F600]⟩,
  ⟨"len_last_plane", "str.len($0) == 1", [cp 0x2FFFF]⟩]

/-! ## Concatenation -/

/--
info: concat_empty_left: evaluator ✅ pass, cvc5 ✅ pass
concat_astral: evaluator ✅ pass, cvc5 ✅ pass
concat_escapes: evaluator ✅ pass, cvc5 ✅ pass
-/
#guard_msgs in
#eval check [
  ⟨"concat_empty_left", "str.concat($0, $1) == $1", ["", "ab"]⟩,
  ⟨"concat_astral", "str.len(str.concat($0, $1)) == 2", [cp 0x10000, cp 0x2FFFF]⟩,
  ⟨"concat_escapes", "str.concat($0, $1) == $2", ["\\", "u{0}", "\\u{0}"]⟩]

/-! ## Prefix and suffix -/

/--
info: prefix_empty: evaluator ✅ pass, cvc5 ✅ pass
prefix_equal: evaluator ✅ pass, cvc5 ✅ pass
prefix_longer: evaluator ✅ pass, cvc5 ✅ pass
prefix_astral: evaluator ✅ pass, cvc5 ✅ pass
suffix_empty: evaluator ✅ pass, cvc5 ✅ pass
suffix_equal: evaluator ✅ pass, cvc5 ✅ pass
suffix_controls: evaluator ✅ pass, cvc5 ✅ pass
suffix_not: evaluator ✅ pass, cvc5 ✅ pass
-/
#guard_msgs in
#eval check [
  ⟨"prefix_empty", "str.prefixof($0, $1)", ["", "abc"]⟩,
  ⟨"prefix_equal", "str.prefixof($0, $1)", ["abc", "abc"]⟩,
  ⟨"prefix_longer", "!str.prefixof($0, $1)", ["abcd", "abc"]⟩,
  ⟨"prefix_astral", "str.prefixof($0, $1)", [cp 0x1F600, cp 0x1F600 ++ "x"]⟩,
  ⟨"suffix_empty", "str.suffixof($0, $1)", ["", "abc"]⟩,
  ⟨"suffix_equal", "str.suffixof($0, $1)", ["abc", "abc"]⟩,
  ⟨"suffix_controls", "str.suffixof($0, $1)", ["\x00", "a\x00"]⟩,
  ⟨"suffix_not", "!str.suffixof($0, $1)", ["ab", "abc"]⟩]

/-! ## Order -/

/--
info: lt_empty: evaluator ✅ pass, cvc5 ✅ pass
lt_irreflexive: evaluator ✅ pass, cvc5 ✅ pass
lt_prefix: evaluator ✅ pass, cvc5 ✅ pass
lt_code_point_order: evaluator ✅ pass, cvc5 ✅ pass
lt_across_surrogates: evaluator ✅ pass, cvc5 ✅ pass
le_reflexive: evaluator ✅ pass, cvc5 ✅ pass
le_empty: evaluator ✅ pass, cvc5 ✅ pass
le_not: evaluator ✅ pass, cvc5 ✅ pass
-/
#guard_msgs in
#eval check [
  ⟨"lt_empty", "str.lt($0, $1)", ["", "a"]⟩,
  ⟨"lt_irreflexive", "!str.lt($0, $1)", ["abc", "abc"]⟩,
  ⟨"lt_prefix", "str.lt($0, $1)", ["ab", "abc"]⟩,
  ⟨"lt_code_point_order", "str.lt($0, $1)", [cp 0xFFFF, cp 0x10000]⟩,
  ⟨"lt_across_surrogates", "str.lt($0, $1)", [cp 0xE000, cp 0x1F600]⟩,
  ⟨"le_reflexive", "str.le($0, $1)", ["abc", "abc"]⟩,
  ⟨"le_empty", "str.le($0, $1)", ["", ""]⟩,
  ⟨"le_not", "!str.le($0, $1)", [cp 0x2FFFF, cp 0xD7FF]⟩]

/-! ## Characters: `str.at`, `str.to_code`, `str.from_code`

Indices and code points are those of SMT-LIB: `str.at` indexes code points (not UTF-16 units)
and is `""` out of range; `str.to_code` is `-1` unless the string has exactly one character;
`str.from_code` is `""` outside `0`-`0x2FFFF`. The integer arguments are computed from string
parameters (`str.to_code($0)`) so that the solver, not the evaluator, computes them on the
parameter side. -/

/--
info: at_first: evaluator ✅ pass, cvc5 ✅ pass
at_last: evaluator ✅ pass, cvc5 ✅ pass
at_after_astral: evaluator ✅ pass, cvc5 ✅ pass
at_out_of_range: evaluator ✅ pass, cvc5 ✅ pass
at_negative: evaluator ✅ pass, cvc5 ✅ pass
at_empty: evaluator ✅ pass, cvc5 ✅ pass
to_code_ascii: evaluator ✅ pass, cvc5 ✅ pass
to_code_nul: evaluator ✅ pass, cvc5 ✅ pass
to_code_astral: evaluator ✅ pass, cvc5 ✅ pass
to_code_last_plane: evaluator ✅ pass, cvc5 ✅ pass
to_code_empty: evaluator ✅ pass, cvc5 ✅ pass
to_code_two_chars: evaluator ✅ pass, cvc5 ✅ pass
from_code_roundtrip: evaluator ✅ pass, cvc5 ✅ pass
from_code_roundtrip_bmp_edge: evaluator ✅ pass, cvc5 ✅ pass
from_code_of_minus_one: evaluator ✅ pass, cvc5 ✅ pass
-/
#guard_msgs in
#eval check [
  ⟨"at_first", "str.at($0, 0) == $1", ["abc", "a"]⟩,
  ⟨"at_last", "str.at($0, 2) == $1", ["abc", "c"]⟩,
  ⟨"at_after_astral", "str.at($0, 1) == $1", [cp 0x1F600 ++ "x", "x"]⟩,
  ⟨"at_out_of_range", "str.at($0, 3) == $1", ["abc", ""]⟩,
  ⟨"at_negative", "str.at($0, int.neg(1)) == $1", ["abc", ""]⟩,
  ⟨"at_empty", "str.at($0, 0) == $1", ["", ""]⟩,
  ⟨"to_code_ascii", "str.to_code($0) == 97", ["a"]⟩,
  ⟨"to_code_nul", "str.to_code($0) == 0", ["\x00"]⟩,
  ⟨"to_code_astral", "str.to_code($0) == 128512", [cp 0x1F600]⟩,
  ⟨"to_code_last_plane", "str.to_code($0) == 196607", [cp 0x2FFFF]⟩,
  ⟨"to_code_empty", "str.to_code($0) == int.neg(1)", [""]⟩,
  ⟨"to_code_two_chars", "str.to_code($0) == int.neg(1)", ["ab"]⟩,
  ⟨"from_code_roundtrip", "str.from_code(str.to_code($0)) == $0", [cp 0x1F600]⟩,
  ⟨"from_code_roundtrip_bmp_edge", "str.from_code(str.to_code($0)) == $0", [cp 0xE000]⟩,
  ⟨"from_code_of_minus_one", "str.from_code(str.to_code($0)) == $1", ["ab", ""]⟩]

/-! ### Surrogate code points

Core's strings are SMT-LIB's (`Strata.SmtStr`), whose alphabet `0`-`0x2FFFF` contains the
surrogates (`0xD800`-`0xDFFF`), so `Str.FromCode`'s evaluator folds every code point of the
alphabet to its one-character string, the surrogates included, as the solver does. The
code point is written `int.add(n, str.len($0))` with `$0 = ""` so that the parameter lemma keeps a
parameter, and the literal lemma still folds `str.len` and the sum before `str.from_code`. -/

/--
info: from_code_before_surrogates: evaluator ✅ pass, cvc5 ✅ pass
from_code_low_surrogate: evaluator ✅ pass, cvc5 ✅ pass
from_code_high_surrogate: evaluator ✅ pass, cvc5 ✅ pass
from_code_after_surrogates: evaluator ✅ pass, cvc5 ✅ pass
-/
#guard_msgs in
#eval check [
  ⟨"from_code_before_surrogates", "str.len(str.from_code(int.add(55295, str.len($0)))) == 1", [""]⟩,
  ⟨"from_code_low_surrogate", "str.len(str.from_code(int.add(55296, str.len($0)))) == 1", [""]⟩,
  ⟨"from_code_high_surrogate", "str.len(str.from_code(int.add(57343, str.len($0)))) == 1", [""]⟩,
  ⟨"from_code_after_surrogates", "str.len(str.from_code(int.add(57344, str.len($0)))) == 1", [""]⟩]

/-! ## Decimal numbers: `str.to_int`, `str.from_int`

`str.to_int` reads a non-empty string of ASCII digits `0`-`9` and is `-1` for anything else:
empty, a sign, a separator, a digit of another script. `str.from_int` prints a non-negative
integer and is `""` for a negative one. -/

/--
info: to_int_digits: evaluator ✅ pass, cvc5 ✅ pass
to_int_zero: evaluator ✅ pass, cvc5 ✅ pass
to_int_leading_zeros: evaluator ✅ pass, cvc5 ✅ pass
to_int_empty: evaluator ✅ pass, cvc5 ✅ pass
to_int_sign: evaluator ✅ pass, cvc5 ✅ pass
to_int_separator: evaluator ✅ pass, cvc5 ✅ pass
to_int_other_script_digit: evaluator ✅ pass, cvc5 ✅ pass
to_int_trailing_letter: evaluator ✅ pass, cvc5 ✅ pass
from_int_roundtrip: evaluator ✅ pass, cvc5 ✅ pass
from_int_drops_leading_zeros: evaluator ✅ pass, cvc5 ✅ pass
from_int_of_minus_one: evaluator ✅ pass, cvc5 ✅ pass
-/
#guard_msgs in
#eval check [
  ⟨"to_int_digits", "str.to_int($0) == 12345", ["12345"]⟩,
  ⟨"to_int_zero", "str.to_int($0) == 0", ["0"]⟩,
  ⟨"to_int_leading_zeros", "str.to_int($0) == 7", ["007"]⟩,
  ⟨"to_int_empty", "str.to_int($0) == int.neg(1)", [""]⟩,
  ⟨"to_int_sign", "str.to_int($0) == int.neg(1)", ["-1"]⟩,
  ⟨"to_int_separator", "str.to_int($0) == int.neg(1)", ["1_2"]⟩,
  ⟨"to_int_other_script_digit", "str.to_int($0) == int.neg(1)", [cp 0x0663]⟩,
  ⟨"to_int_trailing_letter", "str.to_int($0) == int.neg(1)", ["12x"]⟩,
  ⟨"from_int_roundtrip", "str.from_int(str.to_int($0)) == $0", ["12345"]⟩,
  ⟨"from_int_drops_leading_zeros", "str.from_int(str.to_int($0)) == $1", ["007", "7"]⟩,
  ⟨"from_int_of_minus_one", "str.from_int(str.to_int($0)) == $1", ["x", ""]⟩]

/-! ### Substrings, search and replacement

`Str.Substr`, `Str.IndexOf`, `Str.Contains` and `Str.Replace` are evaluated as SMT-LIB 2.6
defines them, at its conventions outside the range: `str.substr` is empty for a negative start
or length and stops at the end of the string; `str.indexof` is `-1` from a start past the end and
returns the start for the empty pattern; `str.replace` of the empty pattern prepends. -/

/--
info: substr_inside: evaluator ✅ pass, cvc5 ✅ pass
substr_overlong: evaluator ✅ pass, cvc5 ✅ pass
substr_negative_length: evaluator ✅ pass, cvc5 ✅ pass
substr_negative_start: evaluator ✅ pass, cvc5 ✅ pass
substr_at_end: evaluator ✅ pass, cvc5 ✅ pass
substr_astral: evaluator ✅ pass, cvc5 ✅ pass
indexof_found: evaluator ✅ pass, cvc5 ✅ pass
indexof_from_start: evaluator ✅ pass, cvc5 ✅ pass
indexof_past_end: evaluator ✅ pass, cvc5 ✅ pass
indexof_empty_at_end: evaluator ✅ pass, cvc5 ✅ pass
indexof_negative_start: evaluator ✅ pass, cvc5 ✅ pass
indexof_missing: evaluator ✅ pass, cvc5 ✅ pass
contains_inside: evaluator ✅ pass, cvc5 ✅ pass
contains_empty: evaluator ✅ pass, cvc5 ✅ pass
contains_not: evaluator ✅ pass, cvc5 ✅ pass
replace_first: evaluator ✅ pass, cvc5 ✅ pass
replace_missing: evaluator ✅ pass, cvc5 ✅ pass
replace_empty_pattern: evaluator ✅ pass, cvc5 ✅ pass
replace_astral: evaluator ✅ pass, cvc5 ✅ pass
-/
#guard_msgs in
#eval check [
  ⟨"substr_inside", "str.substr($0, 1, 3) == $1", ["hello", "ell"]⟩,
  ⟨"substr_overlong", "str.substr($0, 3, 10) == $1", ["hello", "lo"]⟩,
  ⟨"substr_negative_length", "str.substr($0, 1, int.neg(2)) == $1", ["hello", ""]⟩,
  ⟨"substr_negative_start", "str.substr($0, int.neg(1), 2) == $1", ["hello", ""]⟩,
  ⟨"substr_at_end", "str.substr($0, 5, 1) == $1", ["hello", ""]⟩,
  ⟨"substr_astral", "str.substr($0, 1, 1) == $1", [cp 0x1F600 ++ "x", "x"]⟩,
  ⟨"indexof_found", "str.indexof($0, $1, 0) == 1", ["abcabc", "bc"]⟩,
  ⟨"indexof_from_start", "str.indexof($0, $1, 2) == 4", ["abcabc", "bc"]⟩,
  ⟨"indexof_past_end", "str.indexof($0, $1, 4) == int.neg(1)", ["abc", ""]⟩,
  ⟨"indexof_empty_at_end", "str.indexof($0, $1, 3) == 3", ["abc", ""]⟩,
  ⟨"indexof_negative_start", "str.indexof($0, $1, int.neg(1)) == int.neg(1)", ["abc", "a"]⟩,
  ⟨"indexof_missing", "str.indexof($0, $1, 0) == int.neg(1)", ["abc", "x"]⟩,
  ⟨"contains_inside", "str.contains($0, $1)", ["abcabc", "ca"]⟩,
  ⟨"contains_empty", "str.contains($0, $1)", ["abc", ""]⟩,
  ⟨"contains_not", "!str.contains($0, $1)", ["abc", "cb"]⟩,
  ⟨"replace_first", "str.replace($0, $1, $2) == $3", ["abcabc", "bc", "X", "aXabc"]⟩,
  ⟨"replace_missing", "str.replace($0, $1, $2) == $0", ["abc", "x", "Y"]⟩,
  ⟨"replace_empty_pattern", "str.replace($0, $1, $2) == $3", ["abc", "", "Y", "Yabc"]⟩,
  ⟨"replace_astral", "str.replace($0, $1, $2) == $3", [cp 0x1F600 ++ "a", "a", cp 0x2FFFF, cp 0x1F600 ++ cp 0x2FFFF]⟩]

/-! ## Literals spelled with escapes

The cases above print each argument with Core's printer. These write each literal by hand, in
the escapes of Core's literal syntax: `\u{h}` with surrogates, `\x{h}`, the named escapes, and
the fixed-width `\xHH`, `\uHHHH` and `\'` of Lean's string syntax. So they
check that the value the parser gives a literal is the one the evaluator, cvc5 and z3 all give
it. Surrogates can be written here, unlike in the Lean strings above. -/

/-- Print, for each case whose arguments are literal spellings, the verdict on literals and the
    verdicts of cvc5 and of z3 on parameters. Fails if a parameter lemma did not reach the
    solver. -/
private def checkSpelled (cases : List Case) : IO Unit := do
  let onLiterals ← verdicts (String.join (cases.map (Case.onLiterals · id)))
  let onParameters := String.join (cases.map (Case.onParameters · id))
  let onCvc5 ← verdicts onParameters
  let onZ3 ← verdicts onParameters "z3"
  for c in cases do
    match onLiterals.lookup c.name, onCvc5.lookup c.name, onZ3.lookup c.name with
    | some (l, ls), some (p, ps), some (z, zs) =>
      unless ps && zs do
        throw (IO.userError s!"{c.name}: the parameter lemma did not reach the solver")
      IO.println s!"{c.name}: {who ls} {l}, cvc5 {p}{comparison l p}, z3 {z}{comparison l z}"
    | _, _, _ => IO.println s!"{c.name}: missing obligation"

/--
info: spelled_surrogate_len: evaluator ✅ pass, cvc5 ✅ pass, z3 ✅ pass
spelled_surrogate_concat: evaluator ✅ pass, cvc5 ✅ pass, z3 ✅ pass
spelled_surrogates_two_chars: evaluator ✅ pass, cvc5 ✅ pass, z3 ✅ pass
spelled_surrogates_not_astral: evaluator ✅ pass, cvc5 ✅ pass, z3 ✅ pass
spelled_surrogate_code: evaluator ✅ pass, cvc5 ✅ pass, z3 ✅ pass
spelled_from_code_surrogate: evaluator ✅ pass, cvc5 ✅ pass, z3 ✅ pass
spelled_lt_below_surrogates: evaluator ✅ pass, cvc5 ✅ pass, z3 ✅ pass
spelled_lt_above_surrogates: evaluator ✅ pass, cvc5 ✅ pass, z3 ✅ pass
spelled_x_is_char: evaluator ✅ pass, cvc5 ✅ pass, z3 ✅ pass
spelled_last_code: evaluator ✅ pass, cvc5 ✅ pass, z3 ✅ pass
spelled_named_escapes: evaluator ✅ pass, cvc5 ✅ pass, z3 ✅ pass
spelled_nul_code: evaluator ✅ pass, cvc5 ✅ pass, z3 ✅ pass
spelled_old_style: evaluator ✅ pass, cvc5 ✅ pass, z3 ✅ pass
-/
#guard_msgs in
#eval checkSpelled [
  ⟨"spelled_surrogate_len", "str.len($0) == 1", ["\"\\u{d800}\""]⟩,
  ⟨"spelled_surrogate_concat", "str.concat($0, $1) == $2",
    ["\"a\\u{d800}\"", "\"\\u{dfff}b\"", "\"a\\u{d800}\\u{dfff}b\""]⟩,
  ⟨"spelled_surrogates_two_chars", "str.len($0) == 2", ["\"\\u{d83d}\\u{de00}\""]⟩,
  ⟨"spelled_surrogates_not_astral", "!($0 == $1)", ["\"\\u{d83d}\\u{de00}\"", "\"\\u{1f600}\""]⟩,
  ⟨"spelled_surrogate_code", "str.to_code($0) == 55296", ["\"\\u{d800}\""]⟩,
  ⟨"spelled_from_code_surrogate", "str.from_code(str.to_code($0)) == $1",
    ["\"\\u{dc00}\"", "\"\\u{dc00}\""]⟩,
  ⟨"spelled_lt_below_surrogates", "str.lt($0, $1)", ["\"\\u{d7ff}\"", "\"\\u{d800}\""]⟩,
  ⟨"spelled_lt_above_surrogates", "str.lt($0, $1)", ["\"\\u{dfff}\"", "\"\\u{e000}\""]⟩,
  ⟨"spelled_x_is_char", "$0 == $1", ["\"\\x{61}\\x{2ffff}\"", "\"a\\u{2ffff}\""]⟩,
  ⟨"spelled_last_code", "str.to_code($0) == 196607", ["\"\\x{2ffff}\""]⟩,
  ⟨"spelled_named_escapes", "str.len($0) == 6", ["\"\\\\\\\"\\n\\r\\t\\0\""]⟩,
  ⟨"spelled_nul_code", "str.to_code($0) == 0", ["\"\\0\""]⟩,
  ⟨"spelled_old_style", "$0 == $1", ["\"\\x41\\u00e9\\'\"", "\"A\\u{e9}'\""]⟩]

/-! ## Characters outside SMT-LIB's alphabet

SMT-LIB strings hold code points `0x0`-`0x2FFFF`, and so do Core's. These cases use code
points above `0x2FFFF`. A Core string literal is an SMT-LIB string, and the parser refuses one
with such a code point, so neither Core's evaluator nor the solver is asked about it: no verdict
is given either way, on literals or on parameters assumed equal to them. -/

/-- How the parser takes `text`: `parsed`, or `refused by the parser`. -/
private def parseOutcome (text : String) : IO String := do
  try
    discard <| parseText text
    pure "parsed"
  catch _ => pure "refused by the parser"

/-- Print, for each case, how the parser takes its procedures on literals and on parameters. -/
private def checkRefused (cases : List Case) : IO Unit :=
  for c in cases do
    IO.println s!"{c.name}: on literals {← parseOutcome c.onLiterals}, \
      on parameters {← parseOutcome c.onParameters}"

/--
info: len_beyond_alphabet: on literals refused by the parser, on parameters refused by the parser
concat_beyond_alphabet: on literals refused by the parser, on parameters refused by the parser
from_code_beyond_alphabet: on literals refused by the parser, on parameters refused by the parser
-/
#guard_msgs in
#eval checkRefused [
  ⟨"len_beyond_alphabet", "str.len($0) == 1", [cp 0x30000]⟩,
  ⟨"concat_beyond_alphabet", "str.concat($0, $1) == $1", ["", cp 0x10FFFF]⟩,
  ⟨"from_code_beyond_alphabet", "str.from_code(str.to_code($0)) == $1", [cp 0x30000, ""]⟩]

/-! ## A lemma true in SMT-LIB, and so in Core

SMT-LIB has no character above `0x2FFFF`, and neither has Core. So a lemma claiming that no
single-character string is above `"\u{2ffff}"` is valid, and cvc5 proves it on an
unconstrained parameter. Its witness `0x30000` is no Core string: the parser refuses the
literal instead of anything deciding the lemma on it, so Core's evaluator and cvc5 cannot reach
opposite verdicts on it. -/

/-- Print, for each case, how the parser takes its witness literals and cvc5's verdict on
    unconstrained parameters. -/
private def checkGap (cases : List Case) : IO Unit := do
  let free ← verdicts (String.join (cases.map Case.onFreeParameters))
  for c in cases do
    let w ← parseOutcome c.onLiterals
    match free.lookup c.name with
    | some (a, as) => IO.println s!"{c.name}: witness {w}, {who as} on all strings {a}"
    | none => IO.println s!"{c.name}: missing obligation"

/--
info: no_char_above_alphabet: witness refused by the parser, cvc5 on all strings ✅ pass
-/
#guard_msgs in
#eval checkGap [
  ⟨"no_char_above_alphabet",
    s!"str.len($0) == 1 ==> str.le($0, {coreLit (cp 0x2FFFF)})",
    [cp 0x30000]⟩]

end Core.StringEvalAgreementTest

end
