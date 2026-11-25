/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Str.Carrier

/-! # Properties of carriers and their strings

Key theorems: `Carrier.mem_all` (`Carrier.all` lists every carrier), `Carrier.ok_of_includes`
and `Carrier.wf_append`. The properties of the strings of a carrier are in
`Strata.DL.Str.StrOfProps`. -/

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

end Strata.Str

end
