/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Lambda.LExprWF
import all Strata.DL.Lambda.LExprWF
import all Strata.DL.Lambda.LExpr

/-!
## Properties of the traversals of expressions that read locations

Laws of the generic traversals that hold for every location type, which a location type
instantiates instead of proving its own.
-/

namespace Lambda

public section

namespace LExpr

variable {T : LExprParams} {L I : Type} [LocShape T.mono L I] [LawfulLocShape T.mono L I]

/-- Renaming the variables of an expression renames the variables it names, given that rebuilding
a location that is not a variable with other children names no variable itself. -/
theorem getVars_mapFvarNames
    (hm : ∀ (l : L)
      (f : (c : LExpr T.mono L) → c ∈ LocShape.children (T := T.mono) (I := I) l → LExpr T.mono L),
      LocShape.toVar? (T := T.mono) l = none →
        LocShape.vars (T := T.mono) (LocShape.mapChildren (T := T.mono) (I := I) l f) = [])
    (g : Identifier I → Identifier I) (e : LExpr T.mono L) :
    LExpr.LExpr.getVars (I := I) (mapFvarNames (T := T) (I := I) g e) =
      (LExpr.LExpr.getVars (I := I) e).map g := by
  match e with
  | .const _ _ | .op _ _ _ | .bvar _ _ => simp
  | .abs _ _ _ e' => simp [getVars_mapFvarNames hm g e']
  | .quant _ _ _ _ tr e' => simp [getVars_mapFvarNames hm g tr, getVars_mapFvarNames hm g e']
  | .app _ a b => simp [getVars_mapFvarNames hm g a, getVars_mapFvarNames hm g b]
  | .ite _ c t f =>
    simp [getVars_mapFvarNames hm g c, getVars_mapFvarNames hm g t, getVars_mapFvarNames hm g f]
  | .eq _ a b => simp [getVars_mapFvarNames hm g a, getVars_mapFvarNames hm g b]
  | .read m l ty =>
    rw [mapFvarNames_read]
    cases hv : LocShape.toVar? (T := T.mono) l with
    | some v =>
      obtain rfl := LawfulLocShape.ofVar_toVar? (T := T.mono) (I := I) l v hv
      simp only [getVars_read, LawfulLocShape.vars_ofVar, LawfulLocShape.children_ofVar,
        List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil]
    | none =>
      have hvl : LocShape.vars (T := T.mono) l = [] :=
        List.eq_nil_iff_forall_not_mem.2 (LawfulLocShape.vars_of_toVar?_none (T := T.mono) l hv)
      have key : ((LocShape.children (T := T.mono) (I := I) l).attach.flatMap fun p =>
          LExpr.LExpr.getVars (I := I) (mapFvarNames (T := T) (I := I) g p.1)) =
          ((LocShape.children (T := T.mono) (I := I) l).flatMap
            fun c => LExpr.LExpr.getVars (I := I) c).map g := by
        rw [List.map_flatMap]
        conv => rhs; rw [← List.flatMap_attach_val']
        have hfun : (fun p : {c // c ∈ LocShape.children (T := T.mono) (I := I) l} =>
            LExpr.LExpr.getVars (I := I) (mapFvarNames (T := T) (I := I) g p.1)) =
            fun p => (LExpr.LExpr.getVars (I := I) p.1).map g :=
          funext fun p => by
            have := LExpr.rank_lt_read (T := T.mono) (I := I) m l ty p
            exact getVars_mapFvarNames hm g p.1
        rw [hfun]
      dsimp only
      simp only [getVars_read, hm l _ hv, hvl, List.nil_append,
        LawfulLocShape.children_mapChildren, List.flatMap_map]
      simpa using key
termination_by LExpr.rank (I := I) e
decreasing_by all_goals first | assumption | (simp only [LExpr.rank]; omega)

end LExpr

end

end Lambda
