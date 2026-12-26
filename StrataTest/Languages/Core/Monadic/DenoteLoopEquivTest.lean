/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import StrataTest.Languages.Core.Monadic.DenoteEquivTest

namespace Core.Monadic.DenoteLoopEquivTest

open Lean Strata Core.Monadic Core.Monadic.DenoteEquivTest
open Imperative Imperative.Monadic Strata.Semantics.Monadic Lambda

def loopPgm : StrataDDM.Program :=
#strata
program Core;
procedure doubleUp(n : int, out y : int)
{
  y := 0;
  var i : int := 0;
  while (int.lt(i, n)) {
    i := int.add(i, 1);
    y := int.add(y, 2);
  }
};
procedure doubleDirect(n : int, out y : int)
{
  if (int.lt(0, n)) {
    y := int.mul(2, n);
  } else {
    y := 0;
  }
};
procedure doubleDown(n : int, out y : int)
{
  y := 0;
  var j : int := n;
  while (int.lt(0, j)) {
    j := int.sub(j, 1);
    y := int.add(y, 2);
  }
};
#end

def loopP : Core.Program := tc loopPgm

@[reducible] def loopQ : Core.Program := quote_program% loopP

/-- The loop of `doubleUp`. -/
def upLoop : Core.Statement :=
  match loopP.findProcByString? "doubleUp" with
  | some { body := .structured [_, _, s] _, .. } => s
  | _ => default

/-- The quotation of `upLoop`, the subterm of `loopQ`. -/
@[reducible] def upLoopQ : Core.Statement := quote_stmt% upLoop

abbrev vi : Expression.Ident := ⟨"i", ()⟩
abbrev vy : Expression.Ident := ⟨"y", ()⟩
abbrev vn : Expression.Ident := ⟨"n", ()⟩

/-- **Closed form of `upLoop`**: from `i = k`, `y = w` and `n = n`, the loop ends normally with
    `i = max n k` and `y = w + 2 (max n k - k)`, the other variables untouched. The integers are
    read through `intOf`, so that `denote_simp` applies the closed form as a rewrite.

    The loop runs over the environments `(ρ.withInt vi j).withInt vy w'`: its states are encoded
    by the pairs `(j, w')`, on which the loop's step is one `denote_simp`. -/
theorem upLoop_closed (π : String → Option Core.Procedure) (chk : Event Expression → Bool)
    (D : CallMeaning Ref) (ρ : REnv Expression Ref) (pend : List (Event Expression))
    (hops : LeanVCGen.CoreOpsResolve ρ.factory.factory)
    (hi : ρ.store vi = some (SemValue.ofInt ρ.factory.model.tcInterp (intOf vi ρ)))
    (hy : ρ.store vy = some (SemValue.ofInt ρ.factory.model.tcInterp (intOf vy ρ)))
    (hn : ρ.store vn = some (SemValue.ofInt ρ.factory.model.tcInterp (intOf vn ρ))) :
    cstmt Ref π .body chk D true "doubleUp" upLoopQ ρ pend =
      pure (.normal ((ρ.withInt vi (max (intOf vn ρ) (intOf vi ρ))).withInt vy
        (intOf vy ρ + 2 * (max (intOf vn ρ) (intOf vi ρ) - intOf vi ρ))), pend) := by
  generalize intOf vi ρ = k at hi ⊢
  generalize intOf vy ρ = w at hy ⊢
  generalize intOf vn ρ = n at hn ⊢
  refine cstmt_loop_eq_pure_of_det π .body chk D true "doubleUp"
    (fun a : Int × Int => ((ρ.withInt vi a.1).withInt vy a.2, pend))
    (fun a => k ≤ a.1 ∧ a.1 ≤ max n k ∧ a.2 = w + 2 * (a.1 - k)) (fun a => (max n k - a.1).toNat)
    (fun a => a.1 < n) (fun a => (a.1 + 1, a.2 + 2))
    (fun a => (.normal ((ρ.withInt vi a.1).withInt vy a.2), pend)) (fun _ => _)
    ?_ ?_ ?_ ?_ (k, w) ⟨Int.le_refl _, Int.le_max_right _ _, by omega⟩ ρ pend ?_
  · rintro ⟨j, w'⟩ -
    simp only [loopStep]
    denote_simp hops [hi, hy, hn]
  · rintro ⟨j, w'⟩ ⟨h1, h2, h3⟩ hc
    simp only at h1 h2 h3 hc ⊢
    omega
  · intros; rfl
  · rintro ⟨j, w'⟩ ⟨h1, h2, h3⟩ hc
    simp only at h1 h2 h3 hc ⊢
    rw [show j = max n k by omega] at h3 ⊢
    rw [h3]
  · simp [REnv.withInt, RStore.update_of_eq hi, RStore.update_of_eq hy]

/-- The counting-up loop `doubleUp` equals the loop-free `doubleDirect`, through
    `upLoop_closed`. -/
theorem doubleUp_eq : DenoteEquivOn loopQ (IntEnvL ["n", "y"] ["i"]) "doubleUp" "doubleDirect"
    ["y"] := by
  denote_equiv [upLoop_closed]

/-! ## A count-down loop -/

/-- The loop of `doubleDown`. -/
def downLoop : Core.Statement :=
  match loopP.findProcByString? "doubleDown" with
  | some { body := .structured [_, _, s] _, .. } => s
  | _ => default

@[reducible] def downLoopQ : Core.Statement := quote_stmt% downLoop

abbrev vj : Expression.Ident := ⟨"j", ()⟩

/-- **Closed form of `downLoop`**: from `j = J` and `y = w`, the loop ends normally with
    `j = min J 0` and `y = w + 2 (max J 0)`. -/
theorem downLoop_closed (π : String → Option Core.Procedure) (chk : Event Expression → Bool)
    (D : CallMeaning Ref) (ρ : REnv Expression Ref) (pend : List (Event Expression))
    (hops : LeanVCGen.CoreOpsResolve ρ.factory.factory)
    (hj : ρ.store vj = some (SemValue.ofInt ρ.factory.model.tcInterp (intOf vj ρ)))
    (hy : ρ.store vy = some (SemValue.ofInt ρ.factory.model.tcInterp (intOf vy ρ))) :
    cstmt Ref π .body chk D true "doubleDown" downLoopQ ρ pend =
      pure (.normal ((ρ.withInt vj (min (intOf vj ρ) 0)).withInt vy
        (intOf vy ρ + 2 * max (intOf vj ρ) 0)), pend) := by
  generalize intOf vj ρ = J at hj ⊢
  generalize intOf vy ρ = w at hy ⊢
  refine cstmt_loop_eq_pure_of_det π .body chk D true "doubleDown"
    (fun a : Int × Int => ((ρ.withInt vj a.1).withInt vy a.2, pend))
    (fun a => a.2 + 2 * max a.1 0 = w + 2 * max J 0 ∧ min a.1 0 = min J 0) (fun a => a.1.toNat)
    (fun a => 0 < a.1) (fun a => (a.1 - 1, a.2 + 2))
    (fun a => (.normal ((ρ.withInt vj a.1).withInt vy a.2), pend)) (fun _ => _)
    ?_ ?_ ?_ ?_ (J, w) ⟨rfl, rfl⟩ ρ pend ?_
  · rintro ⟨j, w'⟩ -
    simp only [loopStep]
    denote_simp hops [hj, hy]
  · rintro ⟨j, w'⟩ ⟨h1, h2⟩ hc
    simp only at h1 h2 hc ⊢
    omega
  · intros; rfl
  · rintro ⟨j, w'⟩ ⟨h1, h2⟩ hc
    simp only at h1 h2 hc ⊢
    rw [show j = min J 0 by omega, show w' = w + 2 * max J 0 by omega]
  · simp [REnv.withInt, RStore.update_of_eq hj, RStore.update_of_eq hy]

/-- The counting-down loop `doubleDown` equals the loop-free `doubleDirect`, through
    `downLoop_closed`. -/
theorem doubleDown_eq : DenoteEquivOn loopQ (IntEnvL ["n", "y"] ["j"]) "doubleDown" "doubleDirect"
    ["y"] := by
  denote_equiv [downLoop_closed]

/-- A counting-up loop and a counting-down loop are equivalent, by transitivity through the
    loop-free `doubleDirect`. -/
theorem doubleUp_doubleDown : DenoteEquivOn loopQ (IntEnvL ["n", "y"] ["i", "j"]) "doubleUp"
    "doubleDown" ["y"] :=
  (doubleUp_eq.mono (fun _ => IntEnvL.mono (by simp) (by simp))).trans
    (doubleDown_eq.mono (fun _ => IntEnvL.mono (by simp) (by simp))).symm

end Core.Monadic.DenoteLoopEquivTest
