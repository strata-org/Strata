/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.CloseLemmaTypeVars
import all Strata.Transform.CloseLemmaTypeVars
import Strata.Util.ListUtilsProps

/-! # Properties of `closeLemmaTypeVarsAvoiding`

- `closeLemmaTypeVarsAvoiding_of_closed`: closing the type variables of lemmas keeps the
  declarations of a program whose lemmas have none left.
-/

public section

namespace Core
namespace GenOpaqueTypeParams

open Lambda

/-- **Closing the type variables of lemmas changes nothing** on a program whose lemmas have no
    type variable left in their annotations. -/
theorem closeLemmaTypeVarsAvoiding_of_closed (taken : Std.HashSet String) (p : Program)
    (h : ∀ l md, Decl.lemma l md ∈ p.decls → annotTyVars l.e = []) :
    (closeLemmaTypeVarsAvoiding taken p).decls = p.decls := by
  unfold closeLemmaTypeVarsAvoiding
  dsimp only
  rw [List.foldl_fst_toList_of_push p.decls (fun a d hd => ?_) (#[], taken)]
  · simp
  cases d with
  | lemma l md =>
    simp only [h l md hd, List.eraseDups_nil]
    simp
  | _ => simp

end GenOpaqueTypeParams
end Core

end -- public section
