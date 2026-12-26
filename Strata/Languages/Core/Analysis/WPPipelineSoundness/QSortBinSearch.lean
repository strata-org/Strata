/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Init
import Strata.Util.ArrayProps

/-! # Binary search over a quicksorted array of strings finds its members

The procedure filters search the names they keep with `Array.binSearch` over the names sorted by
`Array.qsort` with the string order `<`. The general facts are in `Strata/Util/ArrayProps.lean`
(`Array.binSearch_qsort_isSome_of_mem`, `Array.binSearch_eq_some`, `Array.mem_qsort`).

## Key theorems

- `binSearch_qsort_of_mem`, `mem_of_binSearch_qsort`: over strings ordered by `<`, binary
  search finds exactly the members.
-/

public section
namespace Core.Specification.Analysis.WPPipeline

/-- The string order `<` is transitive, as a `Bool` relation. -/
private theorem string_lt_trans : ∀ a b c : String,
    decide (a < b) = true → decide (b < c) = true → decide (a < c) = true := fun _ _ _ h1 h2 => by
  simp only [decide_eq_true_eq] at h1 h2 ⊢; exact String.lt_trans h1 h2

/-- For a list `l` of strings and a member `k` of `l`: binary search for `k`, with the string
order `<`, in the array of `l` sorted by `Array.qsort` with `<` returns `some`. -/
theorem binSearch_qsort_of_mem {l : List String} {k : String} (h : k ∈ l) :
    ((l.toArray.qsort (· < ·)).binSearch k (· < ·)).isSome = true :=
  Array.binSearch_qsort_isSome_of_mem (by simp) string_lt_trans h

/-- For a list `l` of strings: binary search, with the string order `<`, in the array of `l`
sorted by `Array.qsort` with `<` finds only members of `l`. -/
theorem mem_of_binSearch_qsort {l : List String} {k : String}
    (h : ((l.toArray.qsort (· < ·)).binSearch k (· < ·)).isSome = true) : k ∈ l := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨⟨i, hi, e⟩, h1, h2⟩ := Array.binSearch_eq_some ha
  simp only [decide_eq_false_iff_not, String.not_lt] at h1 h2
  rw [← String.le_antisymm h1 h2] at e
  have := (Array.mem_qsort _ _ _).1 (Array.mem_toList_iff.2 (e ▸ Array.getElem_mem hi))
  simpa using this

end Core.Specification.Analysis.WPPipeline
end
