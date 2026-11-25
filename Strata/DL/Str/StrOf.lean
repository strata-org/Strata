/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Str.PackedProps

/-! # The strings of a carrier

`StrOf c` is the type of the strings of carrier `c`. Proofs see a string as the list of its
elements, `StrOf.val`; at run time it is a packed string (`StrOf.packed`, a `PackedStr c`:
one byte array holding `c.width` little-endian bytes per element). `StrOf.mk l h` is the
string of a list `l` whose elements fit `c`, `val_mk` reads the list back, and `StrOf.ext`
says that a string is determined by its list, so a proof about strings is a proof about
their lists.

Each function of `Strata.DL.Str.Ops` has a counterpart here that runs on the bytes:
`concat`, `substr`, `charAt` and `replace` copy byte ranges; `len`, `prefixOf`, `suffixOf`,
`contains`, `indexOf`, `lt`, `le`, `toCode`, `isDigit` and `toInt` read the bytes in
place, as do equality, the order and the hash. `replaceAll` goes through the list
(`Str.replaceAll` on `val`, then packs the result), and so do `fromCode` and `fromInt`,
which build a string of at most one element or of a number's digits. `widen` and `cast?`
keep the bytes when both carriers have the same width, and pack the list again otherwise.
`Strata.DL.Str.StrOfProps` proves each function equal to its list counterpart
(`val_concat`, `len_eq`, …).

The searches, `replace`, equality, the order, the folds and `toInt` are defined on the
lists and run on the bytes through `@[csimp]` theorems, so the kernel decides them on closed
strings. Decoding the bytes recurses once per byte, so with the default `maxRecDepth`,
`by decide` and `rfl` reach the limit during elaboration on closed strings of about 30
elements or more; the exact length depends on the goal. `decide +kernel` leaves the
reduction to the kernel and has no such limit, but its time and memory grow quickly with the
length; for long strings, rewrite to the lists first (`ext_iff`, `val_mk`) and decide those.

`val` decodes the bytes on every call, so code that reads a string more than once should
use the byte-level functions (`all`, `foldl`, …) instead of `val`. Interpreted code
(`#eval`, `#guard`) runs the byte loops in the interpreter rather than as compiled code, so
evaluation-heavy tests on long strings run much more slowly than on lists.

The proofs of the `@[csimp]` theorems, and of the functions built on the packed ones, are
those of `Strata.DL.Str.PackedProps`, which is why this module imports it. -/

@[expose] public section

namespace Strata.Str

universe u

/-- A string of carrier `c`: a list of naturals, each below `c`'s bound (`StrOf.val`), held
    as a packed string (`StrOf.packed`). -/
structure StrOf (c : Carrier) where
  /-- The string a packed string holds. -/
  ofPacked ::
  /-- The bytes, `c.width` little-endian bytes per element. -/
  packed : PackedStr c

namespace StrOf

variable {c : Carrier}

/-- The elements, in order: the list the string stands for. -/
def val (s : StrOf c) : List Nat := s.packed.toList

/-- Every element of a string of carrier `c` is one of `c`'s. -/
theorem property (s : StrOf c) : c.wf s.val = true := s.packed.wf

/-- The string of carrier `c` holding the elements `l`, given that each fits `c`. -/
def mk (l : List Nat) (h : c.wf l = true) : StrOf c := ⟨PackedStr.ofList l h⟩

/-- The string of `l` holds `l`. -/
@[simp] theorem val_mk (l : List Nat) (h : c.wf l = true) : (mk l h).val = l :=
  PackedStr.toList_ofList l h

/-- The string a packed string holds is the packed string's list. -/
@[simp] theorem val_ofPacked (p : PackedStr c) : (ofPacked p).val = p.toList := rfl

/-- A string is determined by its list. -/
@[ext] theorem ext {s t : StrOf c} (h : s.val = t.val) : s = t := by
  cases s
  cases t
  exact congrArg ofPacked (PackedStr.ext h)

/-- The empty string of any carrier. -/
def empty (c : Carrier) : StrOf c := ⟨PackedStr.empty c⟩

/-- The string of carrier `c` holding `s`, if every element of `s` fits. -/
def ofList? (c : Carrier) (s : List Nat) : Option (StrOf c) :=
  if h : c.wf s = true then some (mk s h) else none

/-- The string of carrier `c` holding the elements of a string of carrier `d`, given that
    they fit `c`: the same bytes when the two carriers have the same width, the list packed
    again otherwise. -/
def recode {d : Carrier} (s : StrOf d) (h : c.wf s.val = true) : StrOf c :=
  if hw : c.width = d.width then
    ⟨⟨s.packed.data, by rw [hw]; exact s.packed.aligned,
      by rw [Packed.decode_of_width_eq hw]; exact h⟩⟩
  else mk s.val h

/-- A string of carrier `d`, read as one of a carrier `c` that holds all of `d`'s
    elements. The list is unchanged. -/
def widen {d : Carrier} (h : c.includes d = true) (s : StrOf d) : StrOf c :=
  recode s (Carrier.wf_of_includes h s.property)

/-! ## Folds

Like the searches below, the folds are defined on the list, which the kernel reduces, and
run on the bytes through `@[csimp]` theorems: the byte loops recurse by well-founded
recursion, which the kernel does not unfold. -/

/-- The elements, folded from the first into `init` with `f`. -/
def foldl {β : Type u} (f : β → Nat → β) (init : β) (s : StrOf c) : β := s.val.foldl f init

/-- `foldl`, on the bytes. -/
@[inline] def foldlPacked {β : Type u} (f : β → Nat → β) (init : β) (s : StrOf c) : β :=
  s.packed.foldl f init

/-- `foldl` is `foldlPacked`, so compiled code runs it on the bytes. -/
@[csimp] theorem foldl_eq_foldlPacked : @foldl = @foldlPacked := by
  funext c β f init s
  exact (PackedStr.foldl_eq f init s.packed).symm

/-- Whether every element satisfies `f`. -/
def all (f : Nat → Bool) (s : StrOf c) : Bool := s.val.all f

/-- `all`, on the bytes. -/
@[inline] def allPacked (f : Nat → Bool) (s : StrOf c) : Bool := s.packed.all f

/-- `all` is `allPacked`, so compiled code runs it on the bytes. -/
@[csimp] theorem all_eq_allPacked : @all = @allPacked := by
  funext c f s
  exact (PackedStr.all_eq f s.packed).symm

/-- A string of carrier `d`, read as one of carrier `c`, when every element fits.
    The list is unchanged. -/
def cast? (c : Carrier) {d : Carrier} (s : StrOf d) : Option (StrOf c) :=
  if h : s.all c.ok = true then some (recode s (by rw [Carrier.wf]; exact h)) else none

/-! ## The SMT-LIB string functions -/

/-- The number of elements. -/
@[inline] def size (s : StrOf c) : Nat := s.packed.size

/-- `str.len`. -/
def len (s : StrOf c) : Int := s.packed.length

/-- `str.++`. -/
def concat (s t : StrOf c) : StrOf c := ⟨s.packed.concat t.packed⟩

/-- `str.substr`. -/
def substr (s : StrOf c) (i n : Int) : StrOf c := ⟨s.packed.substr i n⟩

/-- `str.at`. -/
def charAt (s : StrOf c) (i : Int) : StrOf c := ⟨s.packed.charAt i⟩

/-! The packed functions below choose machine indices by comparing sizes with `USize.size`,
which the kernel cannot reduce; their list definitions are what the kernel sees. -/

/-- `str.prefixof t s`. -/
def prefixOf (t s : StrOf c) : Bool := Str.prefixOf t.val s.val

/-- `prefixOf`, on the bytes. -/
def prefixOfPacked (t s : StrOf c) : Bool := t.packed.prefixOf s.packed

/-- `prefixOf` is `prefixOfPacked`, so compiled code runs it on the bytes. -/
@[csimp] theorem prefixOf_eq_prefixOfPacked : @prefixOf = @prefixOfPacked := by
  funext c t s
  exact (PackedStr.prefixOf_eq t.packed s.packed).symm

/-- `str.suffixof t s`. -/
def suffixOf (t s : StrOf c) : Bool := Str.suffixOf t.val s.val

/-- `suffixOf`, on the bytes. -/
def suffixOfPacked (t s : StrOf c) : Bool := t.packed.suffixOf s.packed

/-- `suffixOf` is `suffixOfPacked`, so compiled code runs it on the bytes. -/
@[csimp] theorem suffixOf_eq_suffixOfPacked : @suffixOf = @suffixOfPacked := by
  funext c t s
  exact (PackedStr.suffixOf_eq t.packed s.packed).symm

/-- `str.contains`. -/
def contains (s t : StrOf c) : Bool := Str.contains s.val t.val

/-- `contains`, on the bytes. -/
def containsPacked (s t : StrOf c) : Bool := s.packed.contains t.packed

/-- `contains` is `containsPacked`, so compiled code runs it on the bytes. -/
@[csimp] theorem contains_eq_containsPacked : @contains = @containsPacked := by
  funext c s t
  exact (PackedStr.contains_eq s.packed t.packed).symm

/-- `str.indexof`. -/
def indexOf (s t : StrOf c) (i : Int) : Int := Str.indexOf s.val t.val i

/-- `indexOf`, on the bytes. -/
def indexOfPacked (s t : StrOf c) (i : Int) : Int := s.packed.indexOf t.packed i

/-- `indexOf` is `indexOfPacked`, so compiled code runs it on the bytes. -/
@[csimp] theorem indexOf_eq_indexOfPacked : @indexOf = @indexOfPacked := by
  funext c s t i
  exact (PackedStr.indexOf_eq s.packed t.packed i).symm

/-- `str.replace`. -/
def replace (s t u : StrOf c) : StrOf c :=
  mk (Str.replace s.val t.val u.val) (all_replace c.ok s.property u.property)

/-- `replace`, on the bytes. -/
def replacePacked (s t u : StrOf c) : StrOf c := ⟨s.packed.replace t.packed u.packed⟩

/-- `replace` is `replacePacked`, so compiled code runs it on the bytes. -/
@[csimp] theorem replace_eq_replacePacked : @replace = @replacePacked := by
  funext c s t u
  exact ext ((val_mk _ _).trans (PackedStr.toList_replace s.packed t.packed u.packed).symm)

/-- `str.replace_all`, computed on the lists. -/
def replaceAll (s t u : StrOf c) : StrOf c :=
  mk (Str.replaceAll s.val t.val u.val) (all_replaceAll c.ok s.property u.property)

/-- `str.<`. -/
def lt (s t : StrOf c) : Bool := Str.lt s.val t.val

/-- `lt`, on the bytes. -/
def ltPacked (s t : StrOf c) : Bool := s.packed.lt t.packed

/-- `lt` is `ltPacked`, so compiled code runs it on the bytes. -/
@[csimp] theorem lt_eq_ltPacked : @lt = @ltPacked := by
  funext c s t
  exact (PackedStr.lt_eq s.packed t.packed).symm

/-- `str.<=`. -/
def le (s t : StrOf c) : Bool := Str.le s.val t.val

/-- `le`, on the bytes. -/
def lePacked (s t : StrOf c) : Bool := s.packed.le t.packed

/-- `le` is `lePacked`, so compiled code runs it on the bytes. -/
@[csimp] theorem le_eq_lePacked : @le = @lePacked := by
  funext c s t
  exact (PackedStr.le_eq s.packed t.packed).symm

/-- Equality of the lists. -/
def beq (s t : StrOf c) : Bool := s.val == t.val

/-- `beq`, on the bytes. -/
def beqPacked (s t : StrOf c) : Bool := s.packed.beq t.packed

/-- `beq` is `beqPacked`, so compiled code runs it on the bytes. -/
@[csimp] theorem beq_eq_beqPacked : @beq = @beqPacked := by
  funext c s t
  exact (PackedStr.beq_eq s.packed t.packed).symm

/-- `str.to_code`. -/
def toCode (s : StrOf c) : Int := s.packed.toCode

/-- `str.from_code` for carrier `c`. -/
def fromCode (c : Carrier) (n : Int) : StrOf c := mk (Str.fromCode c n) (fromCode_wf c n)

/-- `str.is_digit`. -/
def isDigit (s : StrOf c) : Bool := s.packed.isDigit

/-- `str.to_int`. -/
def toInt (s : StrOf c) : Int := Str.toInt s.val

/-- `toInt`, on the bytes. -/
def toIntPacked (s : StrOf c) : Int := s.packed.toInt

/-- `toInt` is `toIntPacked`, so compiled code runs it on the bytes. -/
@[csimp] theorem toInt_eq_toIntPacked : @toInt = @toIntPacked := by
  funext c s
  exact (PackedStr.toInt_eq s.packed).symm

/-- `str.from_int`. -/
def fromInt (c : Carrier) (n : Int) : StrOf c := mk (Str.fromInt n) (fromInt_wf c n)

/-! ## Instances -/

/-- Equality of strings: equality of their lists, decided on the bytes in compiled code. -/
instance : DecidableEq (StrOf c) := fun s t =>
  decidable_of_iff (s.beq t = true) (by
    rw [beq, beq_iff_eq, StrOf.ext_iff])

/-- A string hashes as the list of its elements (`hash_eq_hash_val`), read from the bytes
    without building the list. The hash is that of the list because hash-map iteration
    order, and with it the output of passes such as common-subexpression elimination, follows
    hash values. -/
instance : Hashable (StrOf c) := ⟨fun s => s.foldl (fun r a => mixHash r (hash a)) 7⟩

/-- The empty string. -/
instance : Inhabited (StrOf c) := ⟨empty c⟩

/-- The order of strings: the lexicographic order of their lists. -/
instance : LT (StrOf c) := ⟨fun s t => s.val < t.val⟩

/-- The order of strings, or equality: `≤` of their lists. -/
instance : LE (StrOf c) := ⟨fun s t => s.val ≤ t.val⟩

/-- `s < t`, decided on the bytes in compiled code. -/
instance (s t : StrOf c) : Decidable (s < t) :=
  decidable_of_iff (s.lt t = true) (by
    rw [lt]
    exact Str.lt_iff _ _)

/-- `s ≤ t`, decided on the bytes in compiled code. -/
instance (s t : StrOf c) : Decidable (s ≤ t) :=
  decidable_of_iff (s.le t = true) (by
    rw [le]
    exact Str.le_iff _ _)

/-- The elements, written as Lean writes a list of numbers: `[97, 98]`. -/
def elemsToString (s : StrOf c) : String :=
  (s.foldl (fun (acc : String × Bool) u =>
    ((if acc.2 then acc.1 ++ ", " else acc.1) ++ toString u, true)) ("[", false)).1 ++ "]"

/-- A string prints as its list of elements. -/
instance : ToString (StrOf c) := ⟨elemsToString⟩

/-- A string's representation is that of its list of elements. -/
instance : Repr (StrOf c) := ⟨fun s prec => reprPrec s.val prec⟩

end StrOf

end Strata.Str

end
