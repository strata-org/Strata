/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Transform.Simplify.Expr
meta import Strata.Languages.Core.SymExec
meta import StrataTest.DL.Lambda.SharingFixtures

/-! # Shared subterms through Simplify and the path explorer

`haveChain n` is `have a₁ = f(1, 1) in … in have aₙ = f(aₙ₋₁, aₙ₋₁) in f(aₙ, aₙ)`, whose value
is a tree of 2ⁿ⁺³ - 3 nodes. Each check bounds the distinct nodes of a result by 8n + 8; a
result built as a tree has about 2ⁿ⁺³ and fails. The functions checked are compiled as their
shared versions through `@[csimp]`. -/

meta section

namespace Core.SharingTests

open Lambda Core

private abbrev E := Expression.Expr

private def f : E := .op valueLoc ⟨"f", ()⟩ none
private def one : E := .intConst valueLoc 1
private def fapp (a b : E) : E := LExpr.mkApp valueLoc f [a, b]
private def y : CoreIdent := ⟨"y", ()⟩

/-- The chain over `1`, every node at `valueLoc`. -/
private def haveChain (n : Nat) : E := SharingFixtures.haveChain valueLoc one f n

open SharingFixtures (distinctNodes)

private def n : Nat := 18

/-- At most 8n + 8 distinct nodes. -/
private def shared (e : E) : Bool := distinctNodes e ≤ 8 * n + 8

-- `Simplify.fold` (compiled as `foldShared`).
#guard shared (Simplify.fold Core.Factory 200 (haveChain n))

-- `Simplify.foldWith` (compiled as `foldWithShared`), with `y` bound to the shared value.
#guard shared (Simplify.foldWith Core.Factory 200 y (Simplify.fold Core.Factory 200 (haveChain n))
  (fapp (.read valueLoc y none) (.read valueLoc y none)))

-- `Simplify.simplifyExpr` (`foldIn` and `tryExpandRecursively` compiled as their shared versions).
#guard shared (Simplify.simplifyExpr (Simplify.Ctx.ofFactory Core.Factory) (haveChain n))

-- `SymExec.symEval` (compiled as `symEvalShared`).
#guard ((SymExec.symEval {} Core.Factory (fun _ => none) (haveChain n)).map shared) = some Bool.true

/-! ## An inline function applied to a shared argument

`wrap(n) := Int.Add(n, 0)` is inlined by `simplifyExpr`. Its argument `tower d`, `Int.Add(t, t)`
nested `d` times over `x`, has 2ᵈ⁺² - 3 nodes as a tree and 2d + 2 distinct ones. The
instantiated body keeps it shared only when instantiation does not copy the argument
(`liftBVars` by `0`) and the expansion of the body walks it by pointer. -/

private def intAdd : E := .op valueLoc ⟨"Int.Add", ()⟩ (some (.arrow .int (.arrow .int .int)))
private def add (a b : E) : E := LExpr.mkApp valueLoc intAdd [a, b]
private def tower : Nat → E
  | 0 => .read valueLoc ⟨"x", ()⟩ (some .int)
  | d + 1 => let t := tower d; add t t
private def wrapBody : E := add (.read valueLoc ⟨"n", ()⟩ (some .int)) (.intConst valueLoc 0)
private def wrapLFunc : LFunc CoreLParams :=
  { name := ⟨"wrap", ()⟩, typeArgs := [], inputs := [(⟨"n", ()⟩, .int)], output := .int,
    body := some wrapBody, attr := #[.inline] }
private def wrap (e : E) : E := .app valueLoc (.op valueLoc ⟨"wrap", ()⟩ (some (.arrow .int .int))) e
private def d : Nat := 14

-- The body instantiated at `tower d` (compiled `liftBVars` returns its argument when lifting by `0`).
#guard distinctNodes (LExpr.substFvarsLifting wrapBody [(⟨"n", ()⟩, tower d)]) ≤ 3 * d + 16

/-- The operator at the head of `e`'s spine. -/
private def headOp : E → Option String
  | .app _ f _ => headOp f
  | .op _ o _ => some o.name
  | _ => none

-- `simplifyExpr` expands `wrap(tower d)` to `Int.Add(tower d, 0)`, keeping it shared.
#guard headOp (Simplify.simplifyExpr
  (Simplify.Ctx.ofFactory (Core.Factory.pushIfNew wrapLFunc)) (wrap (tower d))) = some "Int.Add"
#guard distinctNodes (Simplify.simplifyExpr
  (Simplify.Ctx.ofFactory (Core.Factory.pushIfNew wrapLFunc)) (wrap (tower d))) ≤ 3 * d + 16

/-! ## Evaluation that runs out of fuel

`addChain k` is `Int.Add` nested `k` deep on the left, each step adding `tower 12` to two
constants; it is deeper than the fuel given, so evaluation stops part way and substitutes the
environment into the rest. The result has no more distinct nodes than the input; built as a tree
it has hundreds of thousands. -/

private def addChain (k : Nat) : E :=
  let t := tower 12
  (List.range k).foldl
    (fun acc (i : Nat) =>
      add acc (add (add t (.intConst valueLoc ((i + 1 : Nat) : Int))) (.intConst valueLoc 0)))
    (.intConst valueLoc 0)

#guard distinctNodes (LExpr.evalShared 100 Core.Factory Simplify.Env.noValues (addChain 130)).fst
  ≤ distinctNodes (addChain 130)

end Core.SharingTests

end
