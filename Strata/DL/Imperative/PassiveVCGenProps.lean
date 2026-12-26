/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Imperative.PassiveVCGen
import all Strata.DL.Imperative.PassiveVCGen
import Strata.Util.StringProps

/-! # Properties of `Imperative.PassiveVCGen`: the names it introduces

What the names the generator introduces start with.

* `incarnate_startsWith`: an incarnation of `x` is named by a string starting with `x`'s.
* `vcDefName_startsWith`: a definition is named by a string starting with the naming's
  `defPrefix`.
* `pick_dollar`: lengthening `$__vc` by `$` gives `$__vc` itself or a string starting with
  `$$`.
* `vcDefName_avoiding`: under `Naming.avoiding`, a definition's name starts with `$__vc`, or
  not with `$__` (it is then not in the namespace of generated names).
-/

namespace Imperative
namespace PassiveVCGen

public section

variable {P : PureExpr}

/-- A block that jumps to one label has it as its one successor. -/
@[simp] theorem mkBlock_succs_self (cmds : List (Cmd P)) (l : String) (md : MetaData P) :
    (mkBlock cmds l l md).succs = [l] := by
  simp [mkBlock, PBlock.succs]

/-- A string starting with `$$` does not start with `$__`. -/
private theorem dollar_dollar_not_startsWith (x : String) :
    ("$" ++ ("$" ++ x)).startsWith "$__" = false := by
  cases h : ("$" ++ ("$" ++ x)).startsWith "$__"
  · rfl
  · rw [String.startsWith_string_iff, String.toList_append, String.toList_append] at h
    simp at h

/-- The incarnation `x{sep}n` is the identifier of a string starting with `x`'s, so it has
    every prefix `x` has. -/
theorem incarnate_startsWith [ToString P.Ident] [HasIdent P] (nm : Naming) (x : P.Ident)
    (n : Nat) :
    ∃ s, incarnate (P := P) nm x n = HasIdent.ident (P := P) s ∧
      s.startsWith (toString x) = true :=
  ⟨_, rfl, String.startsWith_append_of_startsWith _ (String.startsWith_append_self _ _)⟩

/-- The definition `{defPrefix}{tag}_{k}` is the identifier of a string starting with
    `defPrefix`. -/
theorem vcDefName_startsWith [HasIdent P] (nm : Naming) (tag : String) (k : Nat) :
    ∃ s, vcDefName (P := P) nm tag k = HasIdent.ident (P := P) s ∧
      s.startsWith nm.defPrefix = true :=
  ⟨_, rfl, String.startsWith_append_of_startsWith _ (String.startsWith_append_of_startsWith _
    (String.startsWith_append_self _ _))⟩

/-- Putting `$` in front of `$__vc` any number of times gives `$__vc` itself or a string
    starting with `$$`. -/
theorem pick_dollar (names : List String) :
    ∀ (fuel : Nat) (c : String), (c = "$__vc" ∨ ∃ x, c = "$" ++ ("$" ++ x)) →
      (Naming.pick names "$" fuel c = "$__vc" ∨
        ∃ x, Naming.pick names "$" fuel c = "$" ++ ("$" ++ x))
  | 0, c, h => by simpa only [Naming.pick] using h
  | fuel + 1, c, h => by
    unfold Naming.pick
    split
    · refine pick_dollar names fuel _ (Or.inr ?_)
      rcases h with rfl | ⟨x, rfl⟩
      · exact ⟨"__vc", by decide⟩
      · exact ⟨"$" ++ x, rfl⟩
    · exact h

/-- Under the naming `Naming.avoiding` chooses, a definition's name starts with `$__vc` or does
    not start with `$__`: recording `$__vc` covers every definition name in the namespace of
    generated names. -/
theorem vcDefName_avoiding [HasIdent P] (names : List String) (tag : String) (k : Nat) :
    ∃ s, vcDefName (P := P) (Naming.avoiding names) tag k = HasIdent.ident (P := P) s ∧
      (s.startsWith "$__vc" = true ∨ s.startsWith "$__" = false) := by
  obtain ⟨s, hs, hpre⟩ := vcDefName_startsWith (P := P) (Naming.avoiding names) tag k
  refine ⟨s, hs, ?_⟩
  rcases pick_dollar names _ "$__vc" (Or.inl rfl) with h | ⟨x, h⟩
  · left
    have hd : (Naming.avoiding names).defPrefix = "$__vc" := h
    rwa [hd] at hpre
  · right
    have hd : (Naming.avoiding names).defPrefix = "$" ++ ("$" ++ x) := h
    rw [hd, String.startsWith_string_iff] at hpre
    obtain ⟨t, ht⟩ := hpre
    have : s = "$" ++ ("$" ++ (x ++ String.ofList t)) := by
      apply String.toList_injective
      simp only [String.toList_append, String.toList_ofList, List.append_assoc] at ht ⊢
      exact ht.symm
    rw [this]
    exact dollar_dollar_not_startsWith _

end -- public section

end PassiveVCGen
end Imperative
