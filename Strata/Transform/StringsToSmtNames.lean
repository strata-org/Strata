/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.StringsToSmt
import all Strata.Transform.StringsToSmt
import Strata.Languages.Core.NameManglingProps
import Strata.Util.NameProofs

/-! # The names of the fallbacks and guards of `stringsToSmt` read back in one way

The phase reads a partial `Sequence` operator out of range through a fallback named after the
operator and the element type (`seqOffName`). Two fallbacks with the same name are the fallback of
one operator at one element type: the length of the operator's name, written before it, says
where the name ends whatever characters it holds, and the type's tag (`tyTag`, the type's
mangling) is injective.

These properties of `Strata.Transform.StringsToSmt` are kept apart from
`Strata.Transform.StringsToSmtProps`, which holds the statement of the phase's soundness and its
proofs: the injectivity of the names needs none of the semantics.

Key results: `tyTag_inj`, `seqOffName_inj`, `seqGuardName_inj`, `seqGuardName_ne_seqOffName`,
`genRoot_fresh`. -/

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

/-- A name written as the prefix `pfx`, the length of `n`, then `n` and `a`'s tag after `#`
    each, the shape of the fallbacks' and the guards' names, reads back in one way. -/
private theorem taggedName_inj {pfx n₁ n₂ : String} {a₁ a₂ : LMonoTy}
    (h : pfx ++ toString n₁.length ++ "#" ++ n₁ ++ "#" ++ tyTag a₁ =
      pfx ++ toString n₂.length ++ "#" ++ n₂ ++ "#" ++ tyTag a₂) : n₁ = n₂ ∧ a₁ = a₂ := by
  have hl := congrArg String.toList h
  simp only [String.toList_append, List.append_assoc] at hl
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

/-- **The fallbacks are named apart**: two fallbacks with the same name, under one root `P`
    (`genRoot`), read the same operator out of range on sequences of the same type. -/
theorem seqOffName_inj {P n₁ n₂ : String} {a₁ a₂ : LMonoTy}
    (h : seqOffName P n₁ a₁ = seqOffName P n₂ a₂) : n₁ = n₂ ∧ a₁ = a₂ :=
  taggedName_inj h

/-- **The guards are named apart**: two guards with the same name, under one root `P`, are the
    guard of the same operator on sequences of the same type. -/
theorem seqGuardName_inj {P n₁ n₂ : String} {a₁ a₂ : LMonoTy}
    (h : seqGuardName P n₁ a₁ = seqGuardName P n₂ a₂) : n₁ = n₂ ∧ a₁ = a₂ :=
  taggedName_inj h

/-- **A guard is not a fallback**: after `seqOffPrefix`, a fallback's name has the digits of a
    length and a guard's name an `i`. -/
theorem seqGuardName_ne_seqOffName (P n₁ n₂ : String) (a₁ a₂ : LMonoTy) :
    seqGuardName P n₁ a₁ ≠ seqOffName P n₂ a₂ := by
  intro h
  have hl := congrArg String.toList h
  simp only [seqGuardName, seqGuardPrefix, seqOffName, String.toList_append,
    List.append_assoc] at hl
  have hl := List.append_cancel_left hl
  have hdig : ∀ c ∈ (toString n₂.length).toList, c.isDigit = true := by
    intro c hc
    rw [Nat.toString_eq_repr, Nat.toList_repr] at hc
    exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
  have hin : ("in." : String).toList = ['i', 'n', '.'] := rfl
  rw [hin] at hl
  cases hc : (toString n₂.length).toList with
  | nil =>
    rw [Nat.toString_eq_repr, Nat.toList_repr] at hc
    exact Nat.toDigits_ne_nil hc
  | cons c cs =>
    rw [hc] at hl
    simp only [List.cons_append, List.cons.injEq] at hl
    have hc_dig := hdig c (by rw [hc]; exact List.mem_cons_self ..)
    rw [← hl.1] at hc_dig
    revert hc_dig; decide

/-- **The generated names avoid the program's**: no name of `names` starts with `genRoot names`,
    so no name built from it (`castU8OffName`, `seqOffName`, `seqGuardName`) is one of them
    (`Strata.Name.freshPrefix_free`). -/
theorem genRoot_fresh (names : List String) :
    ∀ n ∈ names, n.startsWith (genRoot names) = false :=
  fun _ hn => Strata.Name.freshPrefix_free hn

end Core.StringsToSmt

end -- public section
