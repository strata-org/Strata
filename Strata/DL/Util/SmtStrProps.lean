/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Util.SmtStr
public import Strata.DL.Str.CarrierProps

/-! # Properties of the conversions between SMT-LIB strings and Lean strings

Key theorems: `SmtStr.toString?_ofString?` and `SmtStr.ofString?_toString?` (the conversions are
inverse where both are defined), `SmtStr.ofString?_none_iff` (`ofString?` fails exactly on a
code point outside the alphabet), and `SmtStr.cps_ofString!` (the code points of an `ofString!`
literal, for proofs about long closed literals).
-/

public section

namespace Strata

namespace SmtStr

/-- When `ofList? l` gives a string, its code points are `l`. -/
private theorem ofList?_cps {l : List Nat} {s : SmtStr} (h : ofList? l = some s) : s.cps = l :=
  Str.StrOf.val_of_ofList? h

/-- When `ofString? s` gives a string, its code points are those of `s`. -/
private theorem ofString?_cps {s : String} {t : SmtStr} (h : ofString? s = some t) :
    t.cps = s.toList.map Char.toNat :=
  ofList?_cps h

/-- The code points of `ofString! s`, when all of them are in the alphabet, are those of `s`.
    Rewriting with it (and `ext_iff`) turns a goal about closed `ofString!` literals into one
    about lists of numbers, which `decide +kernel` settles at the cost of the lists. -/
theorem cps_ofString! {s : String} (h : (s.toList.map Char.toNat).all (· < bound) = true) :
    (ofString! s).cps = s.toList.map Char.toNat := by
  unfold ofString!
  split
  · rename_i v hv
    exact ofString?_cps hv
  · rename_i hv
    unfold ofString? ofList? Str.StrOf.ofList? at hv
    split at hv
    · cases hv
    · rename_i hn
      exact absurd h hn

/-- **A Lean string's SMT-LIB string reads back as the Lean string.** -/
theorem toString?_ofString? {s : String} {t : SmtStr} (h : ofString? s = some t) :
    t.toString? = some s := by
  have hc := ofString?_cps h
  unfold toString?
  have hs : t.cps.all isScalar = true := by
    rw [hc, List.all_map, List.all_eq_true]
    intro c _
    simp only [Function.comp, isScalar, decide_eq_true_eq]
    exact c.valid
  simp only [hs, ↓reduceDIte]
  congr 1
  apply String.toList_injective
  rw [String.toList_ofList]
  apply List.ext_getElem
  · simp [hc]
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_attach]
    apply Char.ext
    simp only [Char.ofNatAux, hc, List.getElem_map]
    rfl

/-- **An SMT-LIB string's Lean string reads back as the SMT-LIB string.** -/
theorem ofString?_toString? {t : SmtStr} {s : String} (h : t.toString? = some s) :
    ofString? s = some t := by
  unfold toString? at h
  split at h
  · cases h
    unfold ofString?
    rw [String.toList_ofList, List.map_map]
    have hcps : (List.map (Char.toNat ∘ fun x : {n // n ∈ t.cps} =>
        Char.ofNatAux x.1 (by
          rename_i hs
          have hx := List.all_eq_true.mp hs x.1 x.2
          simpa [isScalar] using hx))
        t.cps.attach) = t.cps := by
      conv => rhs; rw [← List.attach_map_subtype_val t.cps]
      apply List.map_congr_left
      intro x _
      rfl
    rw [hcps]
    exact Str.StrOf.ofList?_val t
  · cases h

/-- `ofString? s` fails exactly when a character of `s` is outside the alphabet. -/
theorem ofString?_none_iff (s : String) :
    ofString? s = none ↔ ∃ c ∈ s.toList, bound ≤ c.toNat := by
  unfold ofString? ofList? Str.StrOf.ofList?
  split
  · rename_i h
    simp only [reduceCtorEq, false_iff, not_exists, not_and, Nat.not_le]
    intro c hc
    have := List.all_eq_true.mp h (c.toNat) (List.mem_map_of_mem hc)
    simpa [Str.Carrier.ok, bound] using this
  · rename_i h
    simp only [true_iff]
    simp only [Str.Carrier.wf, Str.Carrier.ok, List.all_eq_true, List.mem_map,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, decide_eq_true_eq] at h
    exact Classical.byContradiction fun hn => h fun c hc =>
      Nat.lt_of_not_le fun hle => hn ⟨c, hc, hle⟩

end SmtStr

end Strata

end -- public section
