/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Lambda.LExprTraversal

/-! # Bottom-up `LExpr` traversal

The monadic bottom-up rewrite used by the heap lowering (`ConcreteHeap.lean`,
`HeapLowering/PerField.lean`).
-/

namespace Lambda
namespace LExpr
namespace Traversal

public section

/-- Monadic bottom-up rewrite: `f` is applied to every node, after the node's children are
    rewritten. Unlike `applyOnceDFSM`, `f` sees each node with its children's results. The
    leaves (`.const`, `.bvar`, `.read`, `.op`) reach `f` unchanged, and a quantifier's trigger
    is rewritten like its body. -/
def mapBottomUpM {m : Type → Type} [Monad m] {T : LExprParamsT} {L : Type} (f : LExpr T L → m (LExpr T L)) :
    LExpr T L → m (LExpr T L)
  | .app mt a b => do f (.app mt (← mapBottomUpM f a) (← mapBottomUpM f b))
  | .abs mt n ty b => do f (.abs mt n ty (← mapBottomUpM f b))
  | .quant mt k n ty tr b => do f (.quant mt k n ty (← mapBottomUpM f tr) (← mapBottomUpM f b))
  | .ite mt c t g => do f (.ite mt (← mapBottomUpM f c) (← mapBottomUpM f t) (← mapBottomUpM f g))
  | .eq mt a b => do f (.eq mt (← mapBottomUpM f a) (← mapBottomUpM f b))
  | e => f e

end

end Traversal
end LExpr
end Lambda
