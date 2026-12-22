/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public meta import Strata.DL.Lambda.LExpr

/-! # Terms with shared subterms, and a count of their distinct nodes

`haveChain m leaf f n` is `have a₁ = f(leaf, leaf) in … in have aₙ = f(aₙ₋₁, aₙ₋₁) in f(aₙ, aₙ)`,
every node carrying metadata `m`: its source is linear in `n` and its value is a tree of
2ⁿ⁺³ - 3 nodes. `distinctNodes e` counts the objects of `e` by pointer. -/

meta section

public section

namespace Lambda.SharingFixtures

/-- `f(a, b)`. -/
def app2 {T : LExprParamsT} {L : Type} (m : T.base.Metadata) (f a b : LExpr T L) : LExpr T L :=
  .app m (.app m f a) b

/-- `have a₁ = f(leaf, leaf) in … in f(aₙ, aₙ)`, with `n ≥ 1` binders. -/
def haveChain {T : LExprParamsT} {L : Type} (m : T.base.Metadata) (leaf f : LExpr T L) (n : Nat) :
    LExpr T L :=
  let rec go : Nat → LExpr T L
    | 0 => app2 m f (.bvar m 0) (.bvar m 0)
    | k + 1 => LExpr.mkHave m "a" none (app2 m f (.bvar m 0) (.bvar m 0)) (go k)
  LExpr.mkHave m "a" none (app2 m f leaf leaf) (go (n - 1))

private unsafe def distinctNodesImpl {T : LExprParamsT} {L : Type} (e : LExpr T L) : Nat := Id.run do
  let mut seen : Std.HashSet USize := {}
  let mut todo := [e]
  while Bool.true do
    match todo with
    | [] => break
    | t :: rest =>
      todo := rest
      if seen.contains (ptrAddrUnsafe t) then continue
      seen := seen.insert (ptrAddrUnsafe t)
      match t with
      | .app _ a b | .eq _ a b => todo := a :: b :: todo
      | .ite _ c a b => todo := c :: a :: b :: todo
      | .abs _ _ _ b => todo := b :: todo
      | .quant _ _ _ _ a b => todo := a :: b :: todo
      | _ => pure ()
  return seen.size

/-- The number of distinct objects of `e` (by pointer). -/
@[implemented_by distinctNodesImpl]
opaque distinctNodes {T : LExprParamsT} {L : Type} : LExpr T L → Nat

end Lambda.SharingFixtures

end

end
