/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.DL.Util.SmtStr
meta import Strata.DL.Util.SmtStrProps

meta section

/-! # Tests for `SmtStr`

The conversions to and from Lean strings, the order, printing, the elaboration-time check of
`smtstr!"…"`, and proofs about long closed literals. -/

namespace Strata.SmtStrTests

open Strata

-- A Lean string in the alphabet converts, and reads back.
#guard (SmtStr.ofString? "abc").map (·.cps) == some [0x61, 0x62, 0x63]
#guard ((SmtStr.ofString? "abc").bind SmtStr.toString?) == some "abc"
#guard ((SmtStr.ofString? "é😀").bind SmtStr.toString?) == some "é😀"
-- U+2FFFF is the last code point in; U+30000 and above are out.
#guard (SmtStr.ofString? (String.singleton (Char.ofNat 0x2FFFF))).map (·.cps) == some [0x2FFFF]
#guard (SmtStr.ofString? (String.singleton (Char.ofNat 0x30000))).isNone
#guard (SmtStr.ofString? (String.singleton (Char.ofNat 0x10FFFF))).isNone
-- A surrogate is an SMT-LIB string but has no Lean string.
#guard (SmtStr.ofList? [0xD800]).map (·.cps) == some [0xD800]
#guard ((SmtStr.ofList? [0xD800]).bind SmtStr.toString?).isNone
#guard (SmtStr.ofList? [0x30000]).isNone
-- The order is the lexicographic order of the code points, surrogates in their place.
#guard decide ((SmtStr.ofString! "ab") < SmtStr.ofString! "b")
#guard decide ((SmtStr.ofString! "") < SmtStr.ofString! "a")
#guard match SmtStr.ofList? [0xD7FF], SmtStr.ofList? [0xD800], SmtStr.ofList? [0xE000] with
  | some a, some b, some c => decide (a < b) && decide (b < c)
  | _, _, _ => false
-- Length and concatenation.
#guard (smtstr!"ab" ++ smtstr!"c").cps == [0x61, 0x62, 0x63]
#guard (smtstr!"abc").length == 3
-- Printing: printable ASCII other than `"` and `\` as itself, the rest as `\u{…}`.
/-- info: "a\u{22}\u{5c}\u{a}" -/
#guard_msgs in
#eval IO.println (toString (smtstr!"a\"\\\n"))
/-- info: "\u{d800}" -/
#guard_msgs in
#eval IO.println ((SmtStr.ofList? [0xD800]).map toString |>.getD "")

-- `smtstr!` checks the alphabet bound, written `0x30000` in its elaborator.
#guard SmtStr.bound == 0x30000

-- `smtstr!` rejects a literal outside the alphabet when it is elaborated.
/-- error: smtstr!: the literal "𰀀" has a code point at or above 0x30000, outside SMT-LIB's string alphabet -/
#guard_msgs in
#check smtstr!"𰀀"

/-- info: 'Strata.SmtStr.toString?_ofString?' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmtStr.toString?_ofString?

/-- info: 'Strata.SmtStr.cps_ofString!' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmtStr.cps_ofString!

/-! ## Proofs about long closed literals

Plain `decide` and `decide +kernel` on a closed `ofString!` literal reduce its packed bytes,
which is deep and memory-hungry for long strings. Rewriting with `ext_iff` and `cps_ofString!`
first turns the goal into one about lists, which `decide +kernel` settles cheaply. The literal
below has 300 characters. -/

/-- A 300-character string literal, split across lines with string gaps. -/
private abbrev s300 : String :=
  "abcdefghijklmnopqrstuvwxyz0123456789abcdefghijklmnopqrstuvwxyz0123456789abc\
    defghijklmnopqrstuvwxyz0123456789abcdefghijklmnopqrstuvwxyz0123456789abcdef\
    ghijklmnopqrstuvwxyz0123456789abcdefghijklmnopqrstuvwxyz0123456789abcdefghi\
    jklmnopqrstuvwxyz0123456789abcdefghijklmnopqrstuvwxyz0123456789abcdefghijkl"

example : SmtStr.ofString! s300 ≠ SmtStr.ofString! (s300 ++ "x") := by
  rw [Ne, SmtStr.ext_iff, SmtStr.cps_ofString! (by decide +kernel),
    SmtStr.cps_ofString! (by decide +kernel)]
  decide +kernel

end Strata.SmtStrTests

end
