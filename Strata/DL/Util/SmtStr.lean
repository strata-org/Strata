/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Str.StrOfProps
public meta import Lean.Elab.Term.TermElabM

/-! # SMT-LIB strings

SMT-LIB 2.6's theory of strings has one string sort: the finite sequences of code points from
`0x0` through `0x2FFFF`, surrogates (`0xD800`–`0xDFFF`) included. `SmtStr` is exactly that type:
a list of code points below `0x30000` (`SmtStr.cps`), held packed at run time
(`Strata.DL.Str.StrOf`). Its order is the lexicographic order of the code points, SMT-LIB's
`str.<`. Printing (`toLiteral`, `toString?`) reads the packed bytes, not the list.

Proofs about closed SMT-LIB strings: with the default `maxRecDepth`, `by decide` and `rfl` reach
the limit during elaboration on strings of about 30 code points or more (the exact length depends
on the goal), because reading the code points decodes the bytes one at a time.
`by decide +kernel` has no such limit but costs time and memory that grow quickly with the
length (a 300-character literal exhausts 12 GB). For long literals, rewrite each literal to its
list of code points first, with `SmtStr.cps_ofString!` (or `cps_ofCps`) once per distinct
literal, from `Strata.DL.Util.SmtStrProps`, then decide on the lists:

    rw [Ne, SmtStr.ext_iff, SmtStr.cps_ofString! (by decide +kernel),
      SmtStr.cps_ofString! (by decide +kernel)]
    decide +kernel

proves `ofString! s ≠ ofString! t` for 300-character literals in about 19 s and 3.2 GB. A goal
about one literal's length, as `gen_smt_vcs` produces, takes
`intro s h; rw [h, SmtStr.length_eq, SmtStr.cps_ofString! (by decide +kernel)]; decide +kernel`
(`Strata.MetaVerifier` imports `SmtStrProps`).
`s.length = s.cps.length` and `(s ++ t).cps = s.cps ++ t.cps` are the lemmas `length_eq` and
`append_cps` (both `@[simp]`).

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
- `SmtStr.cps_ofString!` (in `Strata.DL.Util.SmtStrProps`) — the code points of a literal,
  for proofs about long closed literals.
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

/-- The code points of `Str.StrOf.mk l h` are `l`. -/
@[simp] theorem cps_mk (l : List Nat) (h) : SmtStr.cps (Str.StrOf.mk l h) = l :=
  Str.StrOf.val_mk l h

/-- The SMT-LIB string of the code points `l`, given that they are all in the alphabet. -/
@[expose] def ofCps (l : List Nat) (h : l.all (· < bound) = true) : SmtStr := Str.StrOf.mk l h

/-- The code points of `ofCps l h` are `l`. -/
@[simp] theorem cps_ofCps (l : List Nat) (h) : (ofCps l h).cps = l := Str.StrOf.val_mk l h

/-- Two SMT-LIB strings with the same code points are equal. -/
theorem ext {s t : SmtStr} (h : s.cps = t.cps) : s = t := Str.StrOf.ext h

/-- Two SMT-LIB strings are equal exactly when their code points are. -/
theorem ext_iff {s t : SmtStr} : s = t ↔ s.cps = t.cps := ⟨fun h => h ▸ rfl, ext⟩

/-- The empty string. -/
@[expose] def empty : SmtStr := Str.StrOf.empty .smt

/-- The empty string has no code point. -/
@[simp] theorem cps_empty : empty.cps = [] := Str.StrOf.val_empty .smt

instance : Inhabited SmtStr := ⟨empty⟩

/-- The string of the code points `l`, when they are all in the alphabet. -/
@[expose] def ofList? (l : List Nat) : Option SmtStr := Str.StrOf.ofList? .smt l

/-- The number of code points: `str.len`. -/
@[expose] def length (s : SmtStr) : Nat := Str.StrOf.size s

/-- The number of code points is the length of their list. -/
@[simp] theorem length_eq (s : SmtStr) : s.length = s.cps.length := Str.StrOf.size_eq s

/-- Concatenation: `str.++`. -/
@[expose] def append (s t : SmtStr) : SmtStr := Str.StrOf.concat s t

instance : Append SmtStr := ⟨append⟩

/-- The code points of a concatenation are those of its parts, in order. -/
@[simp] theorem append_cps (s t : SmtStr) : (s ++ t).cps = s.cps ++ t.cps :=
  Str.StrOf.val_concat s t

/-! The order `str.<` is that of `Str.StrOf`, decided on the packed bytes in compiled code. -/

/-- `s < t` is the lexicographic order of their code points. -/
theorem lt_iff (s t : SmtStr) : s < t ↔ s.cps < t.cps := Iff.rfl

/-- `s ≤ t` is the lexicographic order of their code points. -/
theorem le_iff (s t : SmtStr) : s ≤ t ↔ s.cps ≤ t.cps := Iff.rfl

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

/-- `toString?` as compiled code computes it: from the packed bytes, without the list of code
    points. -/
@[expose] def toStringImpl? (s : SmtStr) : Option String :=
  if Str.StrOf.all isScalar s then
    some (Str.StrOf.foldl (fun acc n => acc.push (Char.ofNat n)) "" s)
  else none

/-- Pushing characters one at a time appends their string. -/
private theorem foldl_push (l : List Char) (acc : String) :
    l.foldl (fun a c => a.push c) acc = acc ++ String.ofList l := by
  induction l generalizing acc with
  | nil => simp
  | cons c l ih =>
    rw [List.foldl_cons, ih, String.ofList_cons, ← String.append_assoc, String.push_eq_append]

/-- Compiled code computes `toString?` with `toStringImpl?`. -/
@[csimp] theorem toString?_eq_toStringImpl? : @toString? = @toStringImpl? := by
  funext s
  unfold toString? toStringImpl?
  rw [Str.StrOf.all_eq, Str.StrOf.foldl_eq]
  by_cases h : s.cps.all isScalar = true
  · have h' : s.val.all isScalar = true := h
    simp only [h, h', ↓reduceDIte, ↓reduceIte]
    congr 1
    rw [← List.foldl_map (f := Char.ofNat) (g := fun (a : String) c => a.push c), foldl_push,
      String.empty_append]
    congr 1
    show _ = List.map Char.ofNat s.cps
    conv => rhs; rw [← List.attach_map_subtype_val s.cps, List.map_map]
    apply List.map_congr_left
    intro ⟨n, hn⟩ _
    have hv : n.isValidChar := by
      have := List.all_eq_true.mp h' n hn
      simpa [isScalar] using this
    simp [Char.ofNat, hv]
  · have h' : ¬ s.val.all isScalar = true := h
    simp only [h, h', ↓reduceDIte, ↓reduceIte, Bool.false_eq_true]

/-! ## Printing -/

/-- A code point as SMT-LIB writes it inside a string literal: printable ASCII other than `"`
    and `\\` stands for itself, every other code point is `\\u{…}` in hexadecimal. -/
@[expose] def escapeCp (n : Nat) : String :=
  if 0x20 ≤ n ∧ n ≤ 0x7E ∧ n ≠ 0x22 ∧ n ≠ 0x5C then String.singleton (Char.ofNat n)
  else "\\u{" ++ String.ofList (Nat.toDigits 16 n) ++ "}"

/-- The SMT-LIB literal of `s`, quotes included. -/
@[expose] def toLiteral (s : SmtStr) : String :=
  "\"" ++ Str.StrOf.foldl (fun acc n => acc ++ escapeCp n) "" s ++ "\""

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
