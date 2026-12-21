/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Lambda.Denote.LExprDenote
import all Strata.DL.Lambda.Denote.LExprDenote

/-! # Curried values of iterated-arrow sorts

`SortDenote.curry` builds the curried value of sort `mkArrow ret args` of a function of the
argument list, the inverse of `SortDenote.applyArgs` (`applyArgs_curry`). A function interpreted
by its body is the curried denotation of the body. -/

public section

namespace Lambda

variable (tc : TyConstrInterp)

/-- **The curried value of a function of an argument list**, of sort `mkArrow ret args`. -/
@[expose] def SortDenote.curry :
    {args : List LSort} → {ret : LSort} →
      (HList (SortDenote tc) args → SortDenote tc ret) → SortDenote tc (LSort.mkArrow ret args)
  | [], _, g => g .nil
  | _ :: _, _, g => fun x => curry (fun xs => g (.cons x xs))

/-- Applying a curried function to an argument list applies the function. -/
theorem SortDenote.applyArgs_curry :
    ∀ {args : List LSort} {ret : LSort} (g : HList (SortDenote tc) args → SortDenote tc ret)
      (xs : HList (SortDenote tc) args), SortDenote.applyArgs tc (curry tc g) xs = g xs
  | [], _, _, .nil => rfl
  | _ :: _, _, g, .cons x xs => applyArgs_curry (fun ys => g (.cons x ys)) xs

end Lambda

end -- public section
