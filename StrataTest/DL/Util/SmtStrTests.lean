/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.DL.Util.SmtStr
meta import Strata.DL.Util.SmtStrProps

meta section

/-! # Tests for `SmtStr`

The conversions to and from Lean strings, the order, printing, and the elaboration-time
check of `smtstr!"…"`. -/

namespace Strata.SmtStrTests

open Strata

-- A Lean string in the alphabet converts, and reads back.
#guard (SmtStr.ofString? "abc").map (·.cps) == some [0x61, 0x62, 0x63]
#guard ((SmtStr.ofString? "abc").bind SmtStr.toString?) == some "abc"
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

end Strata.SmtStrTests

end
