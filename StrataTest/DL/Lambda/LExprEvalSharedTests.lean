/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import all Strata.DL.Lambda.LExprEvalShared
meta import StrataTest.DL.Lambda.SharingFixtures

/-! # Tests of `LExpr.evalShared`

`haveChain n` is `have a₁ = f(x, x) in … in have aₙ = f(aₙ₋₁, aₙ₋₁) in f(aₙ, aₙ)`. Its source
is linear in `n`; its value is a tree of 2ⁿ⁺³ - 3 nodes. `evalShared` agrees with `eval` and
returns the value with O(n) distinct nodes. -/

meta section

namespace Lambda.LExpr.EvalSharedTests

private abbrev P : LExprParams := ⟨Unit, Unit⟩
private abbrev E := LExprM P

private def f : E := .op () ⟨"f", ()⟩ none
private def x : E := .read () ⟨"x", ()⟩ none
/-- The chain over `x`, with metadata `()`. -/
private def haveChain (n : Nat) : E := SharingFixtures.haveChain () x f n

/-- `have v = haveChain n in v == v`. -/
private def selfEq (n : Nat) : E :=
  LExpr.mkHave () "v" none (haveChain n) (.eq () (.bvar () 0) (.bvar () 0))

private def F : Factory P := (LState.init : LState P).config.factory
private def env : Env P := Scopes.toEnv (LState.init : LState P).state

open SharingFixtures (distinctNodes)

-- `evalShared` and `eval` agree on chains small enough for `eval`.
#guard (List.range 10).all fun n =>
  (LExpr.evalShared 200 F env (haveChain (n + 1))).fst == (LExpr.eval 200 F env (haveChain (n + 1))).fst

-- The value of `haveChain 18` is a tree of 2²¹ - 3 nodes.
#guard LExpr.sizeCached (LExpr.evalShared 200 F env (haveChain 18)).fst = 2 ^ 21 - 3

-- The value has at most 8n + 8 distinct nodes; as a tree it has 2ⁿ⁺³ - 3.
#guard [4, 9, 19, 39].all fun n =>
  distinctNodes (LExpr.evalShared 200 F env (haveChain n)).fst ≤ 8 * n + 8

/-- `.app () a b`, built where the compiler cannot merge it with another copy. -/
@[noinline] private def appOf (a b : E) : E := .app () a b

-- Deciding equality of two distinct applications whose arguments are one 2⁴³-node value settles
-- the arguments by pointer (`instDecidableEqLExpr` is compiled as `LExpr.decEqPtr`).
#guard
  let v := (LExpr.evalShared 200 F env (haveChain 40)).fst
  decide (appOf v v = .app () v v)

-- Unequal first arguments end the comparison before the shared second ones.
#guard
  let v := (LExpr.evalShared 200 F env (haveChain 40)).fst
  !decide (appOf x v = .app () f v)

-- `v == v` on a shared value folds to `true` at once.
#guard (LExpr.evalShared 200 F env (selfEq 40)).fst == .boolConst () true

end Lambda.LExpr.EvalSharedTests

end
