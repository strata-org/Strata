/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.StringsToSmt
import all Strata.Transform.StringsToSmt
import Strata.Languages.Core.NameManglingProps

/-! # The names of the fallbacks of `stringsToSmt` read back in one way

The phase reads a partial `Sequence` operator out of range through a fallback named after the
operator and the element type (`seqOffName`). Two fallbacks with the same name are the fallback of
one operator at one element type: the length of the operator's name, written before it, says
where the name ends whatever characters it holds, and the type's tag (`tyTag`, the type's
mangling) is injective.

These properties of `Strata.Transform.StringsToSmt` are kept apart from
`Strata.Transform.StringsToSmtProps`, which holds the statement of the phase's soundness and its
proofs: the injectivity of the names needs none of the semantics.

Key results: `tyTag_inj`, `seqOffName_inj`. -/

public section

namespace Core.StringsToSmt

open Lambda

/-- A printed natural number has no `#`. -/
private theorem hash_not_mem_toString (n : Nat) : '#' ∉ (toString n).toList := by
  rw [Nat.toString_eq_repr, Nat.toList_repr]
  intro h
  have := Nat.isDigit_of_mem_toDigits (by decide) (by decide) h
  revert this; decide

/-- Printing natural numbers is injective. -/
private theorem toString_toList_inj {n m : Nat} (h : (toString n).toList = (toString m).toList) :
    n = m := by
  rw [Nat.toString_eq_repr, Nat.toList_repr, Nat.toString_eq_repr, Nat.toList_repr] at h
  have := congrArg (fun l => Nat.ofDigitChars 10 l 0) h
  simpa using this

/-- **Tags name types apart**: two types with the same tag are the same type. -/
theorem tyTag_inj {a b : LMonoTy} (h : tyTag a = tyTag b) : a = b := by
  have := Core.NameMangling.mangleTyArgs_inj (ts := [a]) (us := [b]) (by simp) (by simp) h
  simpa using this

/-- **The fallbacks are named apart**: two fallbacks with the same name read the same operator
    out of range on sequences of the same type. -/
theorem seqOffName_inj {n₁ n₂ : String} {a₁ a₂ : LMonoTy}
    (h : seqOffName n₁ a₁ = seqOffName n₂ a₂) : n₁ = n₂ ∧ a₁ = a₂ := by
  have hl := congrArg String.toList h
  simp only [seqOffName, String.toList_append, List.append_assoc] at hl
  have hl := List.append_cancel_left hl
  have hh : ("#" : String).toList = ['#'] := rfl
  simp only [hh, List.singleton_append] at hl
  have hd := Core.NameMangling.prefix_hash_unique (hash_not_mem_toString _)
    (hash_not_mem_toString _) hl
  have hlen : n₁.length = n₂.length := toString_toList_inj hd
  rw [hd] at hl
  have hl := List.append_cancel_left hl
  simp only [List.cons.injEq, true_and] at hl
  have hnl : n₁.toList.length = n₂.toList.length := by
    rw [String.length_toList, String.length_toList]; exact hlen
  obtain ⟨hn, ht⟩ := List.append_inj hl hnl
  simp only [List.cons.injEq, true_and] at ht
  exact ⟨String.toList_inj.1 hn, tyTag_inj (String.toList_inj.1 ht)⟩

end Core.StringsToSmt

end -- public section
