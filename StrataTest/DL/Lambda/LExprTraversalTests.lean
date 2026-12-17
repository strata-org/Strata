/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.DL.Lambda.LExpr
meta import Strata.DL.Lambda.LExprTraversalBottomUp

meta section

/-! # `mapBottomUpM`: children before the parent, triggers rewritten -/

namespace Lambda.LExpr.TraversalTests

open Lambda

private abbrev P : LExprParamsT := ({ Metadata := Unit, IDMeta := Unit } : LExprParams).mono

private def fv (n : String) : LExprId P := .read () ⟨n, ()⟩ none

/-- A short name for a node, by its head. -/
private def tag : LExprId P → String
  | .const .. => "const" | .op _ f _ => f.name | .bvar _ i => s!"%{i}" | .read _ x _ => x.name
  | .abs .. => "abs" | .quant .. => "quant" | .app .. => "app" | .ite .. => "ite" | .eq .. => "eq"

/-- The order in which `mapBottomUpM` hands the nodes of `e` to `f`. -/
private def visits (e : LExprId P) : List String :=
  ((LExpr.Traversal.mapBottomUpM (m := StateM (List String))
    (fun n => do modify (· ++ [tag n]); pure n) e).run []).2

/-! Children first, left to right, the parent last; a leaf is visited once, unchanged. -/
#guard visits (.app () (.app () (fv "f") (fv "a")) (fv "b")) == ["f", "a", "app", "b", "app"]
#guard visits (.ite () (fv "c") (fv "t") (fv "e")) == ["c", "t", "e", "ite"]
#guard visits (fv "x") == ["x"]

/-! A quantifier's trigger is rewritten like its body. -/
private def rename (e : LExprId P) : Id (LExprId P) :=
  match e with
  | .read m x ty => pure (.read m (if x.name == "t" then ⟨"u", x.metadata⟩ else x) ty)
  | e => pure e

private def forallT : LExprId P :=
  .quant () .all "x" (some (.tcons "int" [])) (fv "t") (.eq () (.bvar () 0) (fv "t"))

#guard (LExpr.Traversal.mapBottomUpM (m := Id) rename forallT).run
  == .quant () .all "x" (some (.tcons "int" [])) (fv "u") (.eq () (.bvar () 0) (fv "u"))

/-- `f` sees each node with its children already rewritten: renaming `t` to `u` at the leaves,
    and then counting the `u`s at an application, counts the renamed leaves. -/
private def count (e : LExprId P) : StateM Nat (LExprId P) := do
  match e with
  | .read m x ty =>
    if x.name == "t" then pure (.read m ⟨"u", x.metadata⟩ ty) else pure e
  | .app _ a b =>
    if a == fv "u" then modify (· + 1)
    if b == fv "u" then modify (· + 1)
    pure e
  | e => pure e

#guard ((LExpr.Traversal.mapBottomUpM count (.app () (fv "t") (fv "t"))).run 0).2 == 2

end Lambda.LExpr.TraversalTests
