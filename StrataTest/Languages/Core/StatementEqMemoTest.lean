/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core.StatementEqMemo
meta import Strata.Languages.Core.Factory

/-! # `Statements.decEqMemo` compares a shared expression DAG once per pair of nodes

The bodies compared are `y := e; assert "a" f` with `e` the expression `y` doubled `n` times
(`y := int.add(y, y)` repeated) and `f` the expression `x` doubled `n` times. Each has `2 ^ n`
leaves as a tree and `2 n + 1` distinct nodes as a DAG. Each copy of a body is built by its own
call, so two copies share only the leaves and the operator `int.add` and no other node.

The test counts the entries of the cache that `stmtsEqM`, the function `Statements.decEqMemo`
runs, leaves after a comparison. One entry is recorded for each pair of expression nodes that
`exprEqM` compares by their constructors and fields, that is, each pair that is neither the same
object nor already in the cache. On two equal copies of depth `n` those are the pairs of the `n`
doubled nodes and of the `n` applications of `int.add` to one argument, in each of the two
expressions: `4 n` entries. The test requires exactly that number. A path on which a
pair of expressions, commands or statements is decided by the derived `DecidableEq` instead of
`exprEqM` records no entry for the nodes below it, and a comparison without the cache records
none at all, so the count differs and the test fails. The checks run in order and the first
failing one stops the test, so the exact counts at depth `8` are checked before any comparison
at depth `60`, where a tree walk would visit `2 ^ 60` leaves: such a fallback fails the test at
once instead of running forever. `Statements.decEqMemo` runs `stmtsEqTree`, which compares a
command by `commandEqM` only when it has at least `Statements.treeEqBudget` expression nodes as
a tree and a shared subexpression that `sharedProbe` finds, and an expression of another such
command by `exprEqM` only when its tree walk runs out of nodes; the test checks the node count
(`commandBudgetLeft`) and the entries `stmtsEqTree` leaves on both depths, that it compares an
unshared command over the budget as a tree, leaving no entry, that it finds a shared
subexpression under a spine, and the answers of the tree walk `exprEqFuel`. -/

meta section

namespace Core.StatementEqMemoTest

open Strata.PtrPairCache

/-- The leaf `y`, one object shared by every copy. -/
def yVar : Expression.Expr := .fvar coreLoc ⟨"y", ()⟩ none

/-- The leaf `x`, one object shared by every copy. -/
def xVar : Expression.Expr := .fvar coreLoc ⟨"x", ()⟩ none

/-- The leaf `z`, which differs from `x`. -/
def zVar : Expression.Expr := .fvar coreLoc ⟨"z", ()⟩ none

/-- `e` doubled `n` times: each step builds `int.add(e, e)` with both arguments the same
    object. -/
def doubled : Nat → Expression.Expr → Expression.Expr
  | 0, e => e
  | n + 1, e => doubled n (.app coreLoc (.app coreLoc intAddOp e) e)

/-- The body `y := e; assert "a" f` for `e` the leaf `y` doubled `n` times and `f` the leaf
    `last` doubled `n` times, built afresh at each call: `never_extract` keeps the compiler
    from sharing two calls with the same arguments. -/
@[never_extract, noinline] def body (n : Nat) (last : Expression.Expr) : Statements :=
  [Statement.set ⟨"y", ()⟩ (doubled n yVar) .empty, Statement.assert "a" (doubled n last) .empty]

/-- The number of entries of a cache: the pairs of expression nodes the comparison decided by
    their constructors and fields, read from the `Squash`ed map, which the runtime represents as
    the map itself. -/
unsafe def cacheEntries (c : PtrPairCache Expression.Expr) : Nat :=
  (unsafeCast c : Std.HashMap (USize × USize) (List (Entry Expression.Expr))).fold
    (fun k _ es => k + es.length) 0

/-- The decision of `stmtsEqM xs ys` from an empty cache, with the number of entries it leaves
    in the cache, computed at each call (`never_extract`), so in the order of the checks. -/
@[never_extract, noinline] unsafe def compare (xs ys : Statements) : Bool × Nat :=
  let (d, c) := (stmtsEqM xs ys).run PtrPairCache.empty
  (@decide _ d, cacheEntries c)

/-- The decision of `stmtsEqTree xs ys` from an empty cache, with the number of entries it
    leaves in the cache, computed at each call (`never_extract`). -/
@[never_extract, noinline] unsafe def compareTree (xs ys : Statements) : Bool × Nat :=
  let (d, c) := (stmtsEqTree xs ys).run PtrPairCache.empty
  (@decide _ d, cacheEntries c)

/-- The command `assert "a" f` for `f` the leaf `x` doubled `n` times. -/
def assertCmd (n : Nat) : Command := .cmd (.assert "a" (doubled n xVar) .empty)

/-- A tree of depth `d` over the leaf `leaf` with no shared inner node: each call builds its own
    subtrees, which `k` keeps apart. -/
def unshared : Nat → Nat → Expression.Expr → Expression.Expr
  | 0, _, leaf => leaf
  | d + 1, k, leaf =>
    .app coreLoc (.app coreLoc intAddOp (unshared d (2 * k) leaf)) (unshared d (2 * k + 1) leaf)

/-- The body `assert "t" f` for `f` an unshared tree of depth `11` over `leaf`, built afresh at
    each call. -/
@[never_extract, noinline] def unsharedBody (leaf : Expression.Expr) : Statements :=
  [Statement.assert "t" (unshared 11 0 leaf) .empty]

/-- `e` under `n` applications `int.add(·, x)`, a spine whose right arguments are leaves. -/
def spine : Nat → Expression.Expr → Expression.Expr
  | 0, e => e
  | n + 1, e => .app coreLoc (.app coreLoc intAddOp (spine n e)) xVar

/-- The body `assert "s" f` for `f` the leaf `last` doubled `12` times under a spine of `n`
    applications, built afresh at each call. As a tree it has more nodes than
    `Statements.treeEqBudget` and fewer than `Statements.treeEqBudgetLarge`. -/
@[never_extract, noinline] def spineBody (n : Nat) (last : Expression.Expr) : Statements :=
  [Statement.assert "s" (spine n (doubled 12 last)) .empty]

/-- The expression of the `assert` of a body. -/
def assertExpr : Statements → Expression.Expr
  | [_, .cmd (.cmd (.assert _ e _))] => e
  | _ => xVar

/-- The decision of `exprEqFuel a b n` from an empty cache, by `exprEqM` when the walk runs out
    of nodes, with the number of entries it leaves in the cache. -/
@[never_extract, noinline] unsafe def compareFuel (a b : Expression.Expr) (n : Nat) :
    Bool × Nat :=
  let (d, c) := (exprEqFuel a b n (fun h _ => pure (isTrue h)) id (fun h => pure (isFalse h)) id
    (exprEqM a b)).run PtrPairCache.empty
  (@decide _ d, cacheEntries c)

/-- Two copies of depth `8`, each built separately. -/
def small₁ : Statements := body 8 xVar
def small₂ : Statements := body 8 xVar
/-- A copy of depth `8` whose `assert` has the leaf `z`. -/
def smallZ : Statements := body 8 zVar

/-- Two copies of depth `60`, each built separately, and a copy of depth `60` whose `assert`
    has the leaf `z`. -/
def big₁ : Statements := body 60 xVar
def big₂ : Statements := body 60 xVar
def bigZ : Statements := body 60 zVar

/-- The checks, in order, each failing with its name: the exact counts at depth `8` (equal
    copies leave `4 * 8` entries; against the copy whose `assert` has the leaf `z`, the
    comparison of the `assert` descends the left spine to the leaves and stops there, leaving
    `4 * 8 + 1`), then the same counts at
    depth `60`, then the decisions of `Statements.decEqMemo` at depth `60`, then the node
    count of the `assert` at depth `8` (an expression of `2 ^ 10 - 3` nodes as a tree: `1021`)
    and at depth `60` (over the budget: `0`), then the entries `stmtsEqTree` leaves (none at
    depth `8`, where it compares both commands by the derived `DecidableEq`, and those of
    `stmtsEqM` at depth `60`), then that an unshared tree of depth `11` is over the budget, that
    its two copies are distinct objects (`stmtsEqM` leaves entries) and that `stmtsEqTree`
    compares them as trees, without entries; then that `stmtsEqTree` finds the sharing of a
    doubled expression under a spine of `50` applications and compares it by `exprEqM`, leaving
    entries, where the tree walk would leave none; then the decisions of `Statements.decEqMemo`
    at depth `8`; then the tree walk on the expressions of the `assert` at depth `8`, whose
    copies share only the leaves and the operator: with the `2 * (2 ^ 8 - 1) = 510`
    applications it compares as a tree it decides without entries, with one node fewer it runs
    out and `exprEqM` leaves its `2 * 8` entries, and against the copy with the leaf `z` it
    decides without entries. -/
unsafe def check : IO Unit := do
  let expect (name : String) (b : Bool) : IO Unit := unless b do throw (IO.userError name)
  expect "equal copies, depth 8" (compare small₁ small₂ == (true, 32))
  expect "leaf differs, depth 8" (compare small₁ smallZ == (false, 33))
  expect "equal copies, depth 60" (compare big₁ big₂ == (true, 240))
  expect "leaf differs, depth 60" (compare big₁ bigZ == (false, 241))
  expect "decEqMemo equal" (@decide _ (Statements.decEqMemo big₁ big₂))
  expect "decEqMemo differs" (!@decide _ (Statements.decEqMemo big₁ bigZ))
  expect "budget, depth 8" (commandBudgetLeft Statements.treeEqBudget (assertCmd 8) ==
    Statements.treeEqBudget - 1021)
  expect "budget, depth 60" (commandBudgetLeft Statements.treeEqBudget (assertCmd 60) == 0)
  expect "by statement, depth 8" (compareTree small₁ small₂ == (true, 0))
  expect "by statement, depth 60" (compareTree big₁ big₂ == (true, 240))
  expect "by statement, leaf differs, depth 60" (compareTree big₁ bigZ == (false, 241))
  expect "unshared, over the budget" (commandBudgetLeft Statements.treeEqBudget
    (.cmd (.assert "t" (unshared 11 0 xVar) .empty)) == 0)
  expect "unshared, distinct objects" ((compare (unsharedBody xVar) (unsharedBody xVar)).2 > 0)
  expect "unshared, as a tree" (compareTree (unsharedBody xVar) (unsharedBody xVar) == (true, 0))
  expect "shared under a spine, found"
    ((compareTree (spineBody 50 xVar) (spineBody 50 xVar)).2 > 0)
  expect "decEqMemo equal, depth 8" (@decide _ (Statements.decEqMemo small₁ small₂))
  expect "decEqMemo differs, depth 8" (!@decide _ (Statements.decEqMemo small₁ smallZ))
  expect "tree, all nodes" (compareFuel (assertExpr small₁) (assertExpr small₂) 510 == (true, 0))
  expect "tree, out of nodes"
    (compareFuel (assertExpr small₁) (assertExpr small₂) 509 == (true, 16))
  expect "tree, leaf differs" (compareFuel (assertExpr small₁) (assertExpr smallZ)
    Statements.treeEqBudgetLarge == (false, 0))

#eval check

end Core.StatementEqMemoTest

end
