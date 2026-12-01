/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Str.Carrier

/-! # Properties of carriers and their strings

Key theorems: `Carrier.mem_all` (`Carrier.all` lists every carrier),
`StrOf.widen_injective`, and the round trip `StrOf.cast?_widen` with its converse
`StrOf.widen_of_cast?`. -/

@[expose] public section

namespace Strata.Str

namespace Carrier

/-- `all` lists every carrier. -/
theorem mem_all (c : Carrier) : c ∈ all := by
  cases c <;> simp [all]

/-- An element fits carrier `c` exactly when it is below `c`'s bound. -/
theorem ok_iff (c : Carrier) (u : Nat) : c.ok u = true ↔ u < c.bound := by
  simp [ok]

/-- An element of `d` is an element of every carrier that includes `d`. -/
theorem ok_of_includes {c d : Carrier} (h : c.includes d = true) {u : Nat}
    (hu : d.ok u = true) : c.ok u = true := by
  rw [ok_iff] at hu ⊢
  simp only [includes, decide_eq_true_eq] at h
  omega

/-- A non-empty string fits `c` exactly when its first element is below `c`'s bound and
    the rest fits. -/
theorem wf_cons_iff (c : Carrier) (u : Nat) (s : List Nat) :
    c.wf (u :: s) = true ↔ u < c.bound ∧ c.wf s = true := by
  rw [wf_cons, Bool.and_eq_true, ok_iff]

/-- A concatenation fits `c` exactly when both parts do. -/
@[simp] theorem wf_append (c : Carrier) (s t : List Nat) :
    c.wf (s ++ t) = (c.wf s && c.wf t) := List.all_append

end Carrier

namespace StrOf

/-- Reading a string's own list back as a string of its carrier gives the string. -/
theorem ofList?_val {c : Carrier} (s : StrOf c) : ofList? c s.val = some s := by
  simp [ofList?, s.property]

/-- Widening leaves the list unchanged. -/
@[simp] theorem widen_val {c d : Carrier} (h : c.includes d = true) (s : StrOf d) :
    (widen h s).val = s.val := rfl

/-- `widen` loses nothing: two strings that widen to the same string are equal. -/
theorem widen_injective {c d : Carrier} (h : c.includes d = true) {s t : StrOf d}
    (heq : widen h s = widen h t) : s = t :=
  Subtype.ext (congrArg (fun x : StrOf c => x.val) heq)

/-- Casting back a widened string gives it back. -/
theorem cast?_widen {c d : Carrier} (h : c.includes d = true) (s : StrOf d) :
    cast? d (widen h s) = some s := by
  simp [cast?, ofList?_val]

/-- A string that casts to `t` is `t` widened. -/
theorem widen_of_cast? {c d : Carrier} (h : c.includes d = true) {s : StrOf c} {t : StrOf d}
    (hc : cast? d s = some t) : widen h t = s := by
  simp only [cast?, ofList?] at hc
  split at hc
  · cases hc; rfl
  · cases hc

end StrOf

end Strata.Str

end
