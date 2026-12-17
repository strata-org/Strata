/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.SMT.Encoder
public import Strata.Util.NameProofs
import all Strata.Languages.SMT.Encoder
import Std.Data.HashSet.Lemmas

/-!
# Properties of the SMT encoder's name allocation

`EncoderState.uniquify_fresh`: the name `EncoderState.uniquify` allocates is not an emitted
name and not the name of a bound variable in scope, so no name the encoder makes up inside a
scope is captured by one of its bound variables.

`EncoderState.bindName_keep` and `EncoderState.bindName_fresh` state `bindName`'s rename rule:
a bound variable keeps its name unless the name is capturable or a solver symbol, and is then
given a name that is neither emitted nor in scope. `EncoderState.bindName_mem_inScope`: the
name it returns is in scope afterwards.
-/

public section

namespace Strata.SMT

open Strata.Name

/-- The name `EncoderState.uniquify` allocates is not in `usedNames` and is not the name of
    a bound variable in scope (`inScope`). -/
theorem EncoderState.uniquify_fresh (s : EncoderState) (baseName : String) (capturable : Bool) :
    (s.uniquify baseName capturable).1 ∉ s.usedNames ∧
      (s.uniquify baseName capturable).1 ∉ s.inScope := by
  simp only [EncoderState.uniquify]
  have hfree := findUniqueBy_not_taken
    (fun n => s.usedNames.contains n || s.inScope.contains n ||
      (isSolverSymbol baseName && n == baseName))
    (s.usedNames.size + s.inScope.size + 1) baseName
    (s.usedNames.toList ++ s.inScope.toList ++ [baseName])
    (by
      intro n hn
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hn
      simp only [List.mem_append, Std.HashSet.mem_toList, List.mem_singleton]
      rcases hn with (h | h) | ⟨_, h⟩
      · exact Or.inl (Or.inl (Std.HashSet.contains_iff_mem.mp h))
      · exact Or.inl (Or.inr (Std.HashSet.contains_iff_mem.mp h))
      · exact Or.inr h)
    (by simp only [List.length_append, Std.HashSet.length_toList, List.length_singleton]
        omega)
  simp only [findUniqueAvoiding]
  simp only [Bool.or_eq_false_iff] at hfree
  obtain ⟨⟨hu, hi⟩, _⟩ := hfree
  exact ⟨fun h => by simp_all, fun h => by simp_all⟩

/-- `bindName` keeps a bound variable's name when it is not a global name the variable could
    capture (`capturable`) and not a solver symbol. -/
theorem EncoderState.bindName_keep (s : EncoderState) (name : String)
    (hc : s.capturable.contains name = false) (hs : isSolverSymbol name = false) :
    (s.bindName name).1 = name := by
  simp [EncoderState.bindName, hc, hs]

/-- When a bound variable's name is a global name it could capture (`capturable`) or a solver
    symbol, `bindName` gives it a name that is not emitted (`usedNames`) and not the name of a
    bound variable in scope (`inScope`). -/
theorem EncoderState.bindName_fresh (s : EncoderState) (name : String)
    (h : s.capturable.contains name = true ∨ isSolverSymbol name = true) :
    (s.bindName name).1 ∉ s.usedNames ∧ (s.bindName name).1 ∉ s.inScope := by
  have hcond : (!s.capturable.contains name && !isSolverSymbol name) = false := by
    rcases h with h | h <;> simp [h]
  have hf := EncoderState.uniquify_fresh { s with boundRenameCount := s.boundRenameCount + 1 }
    s!"f.b{s.boundRenameCount}" true
  simp only [EncoderState.bindName, hcond, Bool.false_eq_true, ite_false]
  exact hf

/-- The name `bindName` returns is in scope in the state it returns. -/
theorem EncoderState.bindName_mem_inScope (s : EncoderState) (name : String) :
    (s.bindName name).1 ∈ (s.bindName name).2.inScope := by
  unfold EncoderState.bindName
  split <;> exact Std.HashSet.mem_insert_self

end Strata.SMT

end
