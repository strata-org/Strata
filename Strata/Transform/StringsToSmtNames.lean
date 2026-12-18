/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.StringsToSmt
import all Strata.Transform.StringsToSmt
import Strata.Languages.Core.NameManglingProps
import Strata.Util.NameProofs
import Strata.Util.StringProps

/-! # The names `stringsToSmt` generates read back in one way

The phase reads a partial `Sequence` operator out of range through a fallback named after the
operator and the element type (`seqOffName`). Two fallbacks with the same name are the fallback of
one operator at one element type: the length of the operator's name, written before it, says
where the name ends whatever characters it holds, and the type's tag (`tyTag`, the type's
mangling) is injective.

These properties of `Strata.Transform.StringsToSmt` are kept apart from
`Strata.Transform.StringsToSmtProps`, which holds the statement of the phase's soundness and its
proofs: the injectivity of the names needs none of the semantics.

The functions the phase declares for the terms with no exact translation are numbered
(`absName`): two with the same name have the same number, and none is named as a fallback or a
guard.

The datatypes the phase translates are declared under `<root>.Dt.<name>` (`dtName`), as are
their constructors and testers: two with the same name have the same source name, none is named
as a function of a term with no exact translation, a fallback, a guard or `CastU8Off`, and none
is a name of the program (`dtName_fresh`).

Key results: `tyTag_inj`, `seqOffName_inj`, `seqGuardName_inj`, `seqGuardName_ne_seqOffName`,
`absName_inj`, `absName_ne_seqOffName`, `absName_ne_seqGuardName`, `genRoot_fresh`, `dtName_inj`,
`dtName_ne_absName`, `dtName_ne_seqOffName`, `dtName_ne_seqGuardName`, `dtName_ne_castU8OffName`,
`dtName_fresh`. -/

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

/-- **The functions of the terms with no exact translation are named apart**: two of them with
    the same name, under one root `P`, have the same number. -/
theorem absName_inj {P : String} {k₁ k₂ : Nat} (h : absName P k₁ = absName P k₂) : k₁ = k₂ := by
  have hl := congrArg String.toList h
  simp only [absName, String.toList_append] at hl
  exact toString_toList_inj (List.append_cancel_left hl)

/-- After the root `P`, the name of a function of a term with no exact translation continues with
    `.A`, and a name under `seqOffPrefix P` with `.S`: the two differ. -/
private theorem absName_ne_seqOff (P : String) (k : Nat) (s : String) :
    absName P k ≠ seqOffPrefix P ++ s := by
  intro h
  have hl := congrArg String.toList h
  simp only [absName, seqOffPrefix, String.toList_append, List.append_assoc] at hl
  have hl := List.append_cancel_left hl
  have ha : (".Abs." : String).toList = ['.', 'A', 'b', 's', '.'] := rfl
  have hs : (".SeqOff." : String).toList = ['.', 'S', 'e', 'q', 'O', 'f', 'f', '.'] := rfl
  rw [ha, hs] at hl
  simp at hl

/-- **A function of a term with no exact translation is no fallback**: its name is not the name
    of the fallback of any partial `Sequence` operator (`seqOffName`) under the same root. -/
theorem absName_ne_seqOffName (P : String) (k : Nat) (n : String) (a : LMonoTy) :
    absName P k ≠ seqOffName P n a := by
  simpa only [seqOffName, String.append_assoc] using absName_ne_seqOff P k _

/-- **A function of a term with no exact translation is no guard**: its name is not the name of
    the guard of any partial `Sequence` operator (`seqGuardName`) under the same root. -/
theorem absName_ne_seqGuardName (P : String) (k : Nat) (n : String) (a : LMonoTy) :
    absName P k ≠ seqGuardName P n a := by
  simpa only [seqGuardName, seqGuardPrefix, String.append_assoc] using absName_ne_seqOff P k _

/-- **The generated names avoid the program's**: no name of `names` starts with `genRoot names`,
    so no name built from it (`castU8OffName`, `seqOffName`, `seqGuardName`) is one of them
    (`Strata.Name.freshPrefix_free`). -/
theorem genRoot_fresh (names : List String) :
    ∀ n ∈ names, n.startsWith (genRoot names) = false :=
  fun _ hn => Strata.Name.freshPrefix_free hn

/-- **The translated datatypes are named apart**: two names `dtName P n` under one root are the
    names of one source name. -/
theorem dtName_inj {P n₁ n₂ : String} (h : dtName P n₁ = dtName P n₂) : n₁ = n₂ := by
  have hl := congrArg String.toList h
  simp only [dtName, String.toList_append, List.append_assoc] at hl
  exact String.toList_inj.1 (List.append_cancel_left (List.append_cancel_left hl))

/-- After the root, a translated datatype's name continues with `.D`, and the name of a function of
    a term with no exact translation with `.A`. -/
theorem dtName_ne_absName (P n : String) (k : Nat) : dtName P n ≠ absName P k := by
  intro h
  have hl := congrArg String.toList h
  simp only [dtName, absName, String.toList_append, List.append_assoc] at hl
  have hl := List.append_cancel_left hl
  have hd : (".Dt." : String).toList = ['.', 'D', 't', '.'] := rfl
  have ha : (".Abs." : String).toList = ['.', 'A', 'b', 's', '.'] := rfl
  rw [hd, ha] at hl
  simp at hl

/-- After the root, a translated datatype's name continues with `.D`, and a name under
    `seqOffPrefix P` with `.S`. -/
private theorem dtName_ne_seqOff (P n s : String) : dtName P n ≠ seqOffPrefix P ++ s := by
  intro h
  have hl := congrArg String.toList h
  simp only [dtName, seqOffPrefix, String.toList_append, List.append_assoc] at hl
  have hl := List.append_cancel_left hl
  have hd : (".Dt." : String).toList = ['.', 'D', 't', '.'] := rfl
  have hs : (".SeqOff." : String).toList = ['.', 'S', 'e', 'q', 'O', 'f', 'f', '.'] := rfl
  rw [hd, hs] at hl
  simp at hl

/-- **A translated datatype's name is no fallback** of a partial `Sequence` operator
    (`seqOffName`) under the same root. -/
theorem dtName_ne_seqOffName (P n o : String) (a : LMonoTy) : dtName P n ≠ seqOffName P o a := by
  simpa only [seqOffName, String.append_assoc] using dtName_ne_seqOff P n _

/-- **A translated datatype's name is no guard** of a partial `Sequence` operator
    (`seqGuardName`) under the same root. -/
theorem dtName_ne_seqGuardName (P n o : String) (a : LMonoTy) :
    dtName P n ≠ seqGuardName P o a := by
  simpa only [seqGuardName, seqGuardPrefix, String.append_assoc] using dtName_ne_seqOff P n _

/-- **A translated datatype's name is not `CastU8Off`** under the same root. -/
theorem dtName_ne_castU8OffName (P n : String) : dtName P n ≠ castU8OffName P := by
  intro h
  have hl := congrArg String.toList h
  simp only [dtName, castU8OffName, String.toList_append, List.append_assoc] at hl
  have hl := List.append_cancel_left hl
  have hd : (".Dt." : String).toList = ['.', 'D', 't', '.'] := rfl
  have hc : (".CastU8Off" : String).toList = ['.', 'C', 'a', 's', 't', 'U', '8', 'O', 'f', 'f'] :=
    rfl
  rw [hd, hc] at hl
  simp at hl

/-- **A translated datatype's name is no name of the program**: the root `genRoot names` starts
    every `dtName`, and no name of `names` starts with it (`genRoot_fresh`). -/
theorem dtName_fresh (names : List String) (x : String) :
    ∀ n ∈ names, n ≠ dtName (genRoot names) x := by
  intro n hn h
  have hs : (dtName (genRoot names) x).startsWith (genRoot names) = true := by
    simp only [dtName, String.append_assoc]
    exact String.startsWith_append_self _ _
  rw [← h] at hs
  rw [genRoot_fresh names n hn] at hs
  cases hs

end Core.StringsToSmt

end -- public section
