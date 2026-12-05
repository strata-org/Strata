/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.SMT.RegexMatch

/-! # Languages of SMT-LIB regular expressions

A language is a set of SMT-LIB strings. `Lang` gives the language operations of SMT-LIB's
regular expressions, and `Re.den r` the language of the regex `r`, the meaning the matcher
`matches?` decides (`RegexMatchCorrect`). -/

public section

namespace Strata.SMT.Regex

/-- A language: a set of SMT-LIB strings. -/
abbrev Lang := Strata.SmtStr → Prop

namespace Lang

/-- `re.none`. -/
@[expose] def none : Lang := fun _ => False
/-- `re.all`. -/
@[expose] def all : Lang := fun _ => True
/-- `re.allchar`: the strings of one code point (every code point of a `SmtStr` is below
    0x30000). -/
@[expose] def allChar : Lang := fun s => s.length = 1
/-- `str.to_re`: the string with code points `t` (none when `t` leaves the alphabet). -/
@[expose] def str (t : List Nat) : Lang := fun s => s.cps = t
/-- `re.range` on single-character bounds `lo`, `hi`: one code point from `lo` to `hi`
    (none when `lo > hi`). Non-singleton bounds are mapped to `none` before (`Re.ofRange`). -/
@[expose] def range (lo hi : Nat) : Lang := fun s => ∃ c, s.cps = [c] ∧ lo ≤ c ∧ c ≤ hi
/-- `re.++`. -/
@[expose] def cat (A B : Lang) : Lang := fun s => ∃ u v, s = u ++ v ∧ A u ∧ B v
/-- `re.union`. -/
@[expose] def union (A B : Lang) : Lang := fun s => A s ∨ B s
/-- `re.inter`. -/
@[expose] def inter (A B : Lang) : Lang := fun s => A s ∧ B s
/-- `re.comp`: complement among SMT-LIB strings. -/
@[expose] def comp (A : Lang) : Lang := fun s => ¬ A s
/-- `re.*`: the inductive closure of `A` under concatenation. -/
inductive Star (A : Lang) : Lang where
  | nil : Star A Strata.SmtStr.empty
  | cons {u v} : A u → Star A v → Star A (u ++ v)
/-- `re.*`. -/
@[expose] def star (A : Lang) : Lang := Star A
/-- `k` repetitions of `A`. -/
@[expose] def pow (A : Lang) : Nat → Lang
  | 0 => str []
  | k + 1 => cat A (pow A k)
/-- `(_ re.loop lo hi)`: `lo` to `hi` repetitions (none when `lo > hi`). -/
@[expose] def loop (A : Lang) (lo hi : Nat) : Lang := fun s => ∃ k, lo ≤ k ∧ k ≤ hi ∧ pow A k s

end Lang

/-- The language of `r`: each constructor is the matching `Lang` operation. -/
@[expose] def Re.den : Re → Lang
  | .none => Lang.none
  | .all => Lang.all
  | .allChar => Lang.allChar
  | .str t => Lang.str t
  | .range lo hi => Lang.range lo hi
  | .cat a b => Lang.cat a.den b.den
  | .union a b => Lang.union a.den b.den
  | .inter a b => Lang.inter a.den b.den
  | .star a => Lang.star a.den
  | .comp a => Lang.comp a.den
  | .loop a lo hi => Lang.loop a.den lo hi

end Strata.SMT.Regex

end
