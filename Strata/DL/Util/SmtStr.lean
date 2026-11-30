/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Str.Ops
public meta import Lean.Elab.Term.TermElabM

/-! # SMT-LIB strings

SMT-LIB 2.6's theory of strings has one string sort: the finite sequences of code points from
`0x0` through `0x2FFFF`, surrogates (`0xD800`–`0xDFFF`) included. `SmtStr` is exactly that type:
a list of code points below `0x30000`. Its order is the lexicographic order of the code points,
SMT-LIB's `str.<`.

A Lean `String` holds Unicode scalar values, so it cannot hold a surrogate, and it can hold code
points above `0x2FFFF`. The conversions are partial both ways: `SmtStr.ofString?` fails on a code
point at or above `0x30000`, and `SmtStr.toString?` fails on a surrogate. `SmtStr.ofString!` and
the `smtstr!"…"` literal are for strings known to be in the alphabet: the literal is checked when
it is elaborated.

## Key results

- `SmtStr`, `SmtStr.ofString?`, `SmtStr.toString?`, `SmtStr.ofString!`, `smtstr!"…"`.
- `SmtStr.ofString?_toString?`, `SmtStr.toString?_ofString?` (in `Strata.DL.Util.SmtStrProps`)
  — the conversions are inverse where both are defined.
- `SmtStr.lt_iff` — the order is the lexicographic order of the code points.
-/

public section

namespace Strata

/-- The largest code point of SMT-LIB 2.6's string alphabet, plus one. -/
@[expose] def SmtStr.bound : Nat := Str.Carrier.smt.bound

/-- **An SMT-LIB string**: a sequence of code points from `0x0` through `0x2FFFF`, surrogates
    included, the strings of the carrier `Str.Carrier.smt`. -/
abbrev SmtStr := Str.StrOf .smt

namespace SmtStr

/-- The code points. -/
@[expose] def cps (s : SmtStr) : List Nat := s.val

/-- Every code point is in the alphabet. -/
theorem wf (s : SmtStr) : s.cps.all (· < bound) = true := s.property

/-- The code points of `⟨l, h⟩` are `l`. -/
@[simp] theorem cps_mk (l : List Nat) (h) : SmtStr.cps ⟨l, h⟩ = l := rfl

/-- The SMT-LIB string of the code points `l`, given that they are all in the alphabet. -/
@[expose] def ofCps (l : List Nat) (h : l.all (· < bound) = true) : SmtStr := ⟨l, h⟩

/-- Two SMT-LIB strings with the same code points are equal. -/
theorem ext {s t : SmtStr} (h : s.cps = t.cps) : s = t := Subtype.ext h

/-- Two SMT-LIB strings are equal exactly when their code points are. -/
theorem ext_iff {s t : SmtStr} : s = t ↔ s.cps = t.cps := ⟨fun h => h ▸ rfl, ext⟩

/-- The empty string. -/
@[expose] def empty : SmtStr := Str.StrOf.empty .smt

instance : Inhabited SmtStr := ⟨empty⟩

/-- The string of the code points `l`, when they are all in the alphabet. -/
@[expose] def ofList? (l : List Nat) : Option SmtStr := Str.StrOf.ofList? .smt l

/-- The number of code points: `str.len`. -/
@[expose] def length (s : SmtStr) : Nat := s.cps.length

/-- Concatenation: `str.++`. -/
@[expose] def append (s t : SmtStr) : SmtStr := Str.StrOf.concat s t

instance : Append SmtStr := ⟨append⟩

/-- The code points of a concatenation are those of its parts, in order. -/
@[simp] theorem append_cps (s t : SmtStr) : (s ++ t).cps = s.cps ++ t.cps := rfl

/-- The order `str.<`: the lexicographic order of the code points. -/
instance : LT SmtStr := ⟨fun s t => s.cps < t.cps⟩

instance : LE SmtStr := ⟨fun s t => s.cps ≤ t.cps⟩

/-- `s < t` is the lexicographic order of their code points. -/
theorem lt_iff (s t : SmtStr) : s < t ↔ s.cps < t.cps := Iff.rfl

/-- `s ≤ t` is the lexicographic order of their code points. -/
theorem le_iff (s t : SmtStr) : s ≤ t ↔ s.cps ≤ t.cps := Iff.rfl

instance (s t : SmtStr) : Decidable (s < t) := inferInstanceAs (Decidable (s.cps < t.cps))

instance (s t : SmtStr) : Decidable (s ≤ t) := inferInstanceAs (Decidable (s.cps ≤ t.cps))

/-! ## Lean strings -/

/-- The SMT-LIB string of a Lean string's code points, when they are all below `0x30000`. -/
@[expose] def ofString? (s : String) : Option SmtStr := ofList? (s.toList.map Char.toNat)

/-- The SMT-LIB string of a Lean string known to be in the alphabet, for literals the code
    writes, not for input. It panics on a code point at or above `0x30000`, and its value is then
    the empty string. -/
@[expose] def ofString! (s : String) : SmtStr :=
  match ofString? s with
  | some v => v
  | none => panic! s!"SmtStr.ofString!: {s.quote} has a code point at or above 0x30000"

/-- A code point that is a Lean character: not a surrogate, at most `0x10FFFF`. -/
@[expose] def isScalar (n : Nat) : Bool := n.isValidChar

/-- The Lean string of an SMT-LIB string's code points, when none is a surrogate. -/
@[expose] def toString? (s : SmtStr) : Option String :=
  if h : s.cps.all isScalar = true then
    some (String.ofList (s.cps.attach.map fun ⟨n, hn⟩ =>
      Char.ofNatAux n (by
        have := List.all_eq_true.mp h n hn
        simpa [isScalar] using this)))
  else none

/-! ## Printing -/

/-- A code point as SMT-LIB writes it inside a string literal: printable ASCII other than `"`
    and `\\` stands for itself, every other code point is `\\u{…}` in hexadecimal. -/
@[expose] def escapeCp (n : Nat) : String :=
  if 0x20 ≤ n ∧ n ≤ 0x7E ∧ n ≠ 0x22 ∧ n ≠ 0x5C then String.singleton (Char.ofNat n)
  else "\\u{" ++ String.ofList (Nat.toDigits 16 n) ++ "}"

/-- The SMT-LIB literal of `s`, quotes included. -/
@[expose] def toLiteral (s : SmtStr) : String :=
  "\"" ++ String.join (s.cps.map escapeCp) ++ "\""

instance : ToString SmtStr := ⟨toLiteral⟩

instance : Repr SmtStr := ⟨fun s _ => Std.Format.text s.toLiteral⟩

end SmtStr

/-! ## Literals -/

open Lean Elab Term Meta in
/-- `smtstr!"…"` is the SMT-LIB string of a string literal, checked when it is elaborated: a code
    point at or above `0x30000` is an error. -/
elab "smtstr!" s:str : term => do
  let v := s.getString
  -- `0x30000` is `SmtStr.bound`, which the elaborator cannot evaluate; `SmtStrTests` checks that
  -- the two agree.
  if v.toList.all (·.toNat < 0x30000) then
    return mkApp (mkConst ``SmtStr.ofString!) (mkStrLit v)
  else
    throwError "smtstr!: the literal {repr v} has a code point at or above 0x30000, outside \
      SMT-LIB's string alphabet"

end Strata

end -- public section
