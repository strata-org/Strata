/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import Std

/-! Reference-indexed allocation for both heap layouts. Key result: `allocated_bits` —
over any `Source` (the interface a layout's allocation reading implements), liveness
is the raw membership test on non-null references. -/

namespace Core.Heap.Proofs.FreshAllocation
public section

structure Source (Atom Tag Heap : Type) where
  null : Atom
  tag : Atom → Tag
  live : Heap → Atom → Prop
  fresh : Heap → Tag → Atom
  add : Heap → Tag → Heap
  fresh_unallocated : ∀ a t, ¬ live a (fresh a t)
  fresh_not_null : ∀ a t, fresh a t ≠ null
  fresh_tag : ∀ a t, tag (fresh a t) = t
  null_unallocated : ∀ a, ¬ live a null
  add_exactly : ∀ a t r, live (add a t) r ↔ live a r ∨ r = fresh a t

/-! The membership array is indexed by the source reference carrier. -/
namespace RefInventory

variable {Atom Tag Heap : Type}

noncomputable def bits (m : Source Atom Tag Heap) (a : Heap) : Atom → Bool := by
  classical exact fun r => decide (m.live a r)

def allocated (null : Atom) (before : Atom → Bool) (r : Atom) : Prop :=
  r ≠ null ∧ before r = true

/-- Reading the live-reference table of a source heap agrees with source liveness,
    including at null. -/
theorem allocated_bits (m : Source Atom Tag Heap) (a : Heap) (r : Atom) :
    allocated m.null (bits m a) r ↔ m.live a r := by
  classical
  simp only [allocated, bits, decide_eq_true_eq]
  exact ⟨And.right, fun h => ⟨fun eq => m.null_unallocated a (eq ▸ h), h⟩⟩

end RefInventory

end
end Core.Heap.Proofs.FreshAllocation
