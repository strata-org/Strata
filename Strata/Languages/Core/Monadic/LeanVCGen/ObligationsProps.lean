/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Monadic.LeanVCGen.Obligations
import all Strata.Languages.Core.Monadic.LeanVCGen.Obligations

/-! # The bisection of rejected CFG bodies finds the names accepted alone

`bisectAccepted ok ns` searches a list `ns` that the check `ok` rejects for the names `ok`
accepts alone. When `ok` accepts a list exactly when it accepts each of its names alone, the
search returns the same names as checking each name alone.

Key theorems: `bisectAccepted_eq_filter`. -/

namespace Core.Monadic.LeanVCGen

/-- When the check `ok` accepts a list exactly when it accepts each of its names alone
(`∀ xs, ok xs = xs.all (ok [·])`), the bisection of a list `ns` that `ok` rejects returns the
names of `ns` that `ok` accepts alone, in their order in `ns`. -/
public theorem bisectAccepted_eq_filter (ok : List String → Bool)
    (hok : ∀ xs, ok xs = xs.all fun n => ok [n]) (ns : List String) :
    ok ns = false → bisectAccepted ok ns = ns.filter fun n => ok [n] := by
  have hsplit : ∀ x : List String, x.filter (fun n => ok [n]) =
      (x.take (x.length / 2)).filter (fun n => ok [n]) ++
        (x.drop (x.length / 2)).filter (fun n => ok [n]) := fun x => by
    rw [← List.filter_append, List.take_append_drop]
  have hself : ∀ l : List String, ok l = true → l.filter (fun n => ok [n]) = l := fun l h => by
    rw [hok] at h
    exact List.filter_eq_self.2 (by simpa using h)
  induction ns using bisectAccepted.induct ok with
  | case1 x h =>
    intro hns
    match x, h with
    | [], _ => simp [bisectAccepted]
    | [n], _ => simp [bisectAccepted, hns]
  | case2 x h1 h2 =>
    intro
    rw [bisectAccepted]
    simp [h1, h2]
  | case3 x h1 h2 l r hr hl =>
    intro hns
    simp only [l, r] at hr hl
    rw [hok, ← List.take_append_drop (x.length / 2) x, List.all_append, ← hok, ← hok, hl,
      hr] at hns
    cases hns
  | case4 x h1 h2 l r hr hl ih =>
    intro
    simp only [l, r] at hr hl ih
    rw [bisectAccepted]
    simp only [h1, h2, hr, hl, dite_false, ite_false]
    rw [hsplit x, hself _ hl, ih hr]
  | case5 x h1 h2 l r hr hl ih =>
    intro
    simp only [l, r] at hr hl ih
    rw [bisectAccepted]
    simp only [h1, h2, hr, hl, dite_false, ite_false]
    rw [hsplit x, hself _ hr, ih hl]
  | case6 x h1 h2 l r hr hl ihl ihr =>
    intro
    simp only [l, r] at hr hl ihl ihr
    rw [bisectAccepted]
    simp only [h1, h2, hr, hl, dite_false, ite_false]
    rw [hsplit x, ihl hl, ihr hr]

end Core.Monadic.LeanVCGen
