/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Lambda.LExprTraversal
import all Strata.DL.Lambda.LExprTraversal
import Strata.Util.PtrCacheProps
public import Strata.DL.Lambda.LExprWF
import all Strata.DL.Lambda.LExprWF

/-! # Correctness of the memoized `LExpr.Traversal` traversals

Each pointer-address-memoized traversal in `LExprTraversal.lean` is a
*transparent* optimization: it computes exactly the pure reference, on the nose,
for every expression and from any starting cache.  Each proof is a one-line
corollary of the generic `Strata.PtrCache.run'_output_eq` — the `Result` every
cache entry carries already pins the value, so no bespoke induction is needed.

Key results:

- `applyOnceDFSPtrCache_run'_eq` — threading any cache through
  `applyOnceDFSPtrCache` yields exactly `applyOnceDFS`.
- `applyOnceDFSPtrCached_eq` — the fresh-cache wrapper computes exactly
  `applyOnceDFS`.
- `visitDFSPtrCache_run'_eq` — threading any cache through `visitDFSPtrCache`
  yields exactly `visitDFS`.
- `visitDFSPtrCached_eq` — the fresh-cache wrapper computes exactly `visitDFS`.
- `mem_visitDFS_of_opAnnots`, `exists_of_mem_visitDFS` — a preorder fold collects what its
  function gives at every annotated operator node, and only what it gives at some node.
- `exists_node_of_mem_visitDFS` — what a preorder fold collects it gives at a node that, if an
  annotated operator or a constant, is one of the expression's.
-/

namespace Lambda
namespace LExpr
namespace Traversal

public section

open Strata.PtrCache

/-- Running the pointer-memoized depth-first rewrite from any starting cache
    produces the same (rewritten tree, accumulated writer) pair as the uncached
    pure traversal — the memoization is a transparent optimization. -/
theorem applyOnceDFSPtrCache_run'_eq {T : LExprParamsT} {ω : Type} [Append ω]
    (order : Order) (f : LExpr T → Option (LExpr T) × ω) (e : LExpr T)
    (c : PtrCache (applyOnceDFS order f)) :
    ((applyOnceDFSPtrCache order f e).run' c).output = applyOnceDFS order f e :=
  run'_output_eq (applyOnceDFSPtrCache order f e) c

/-- Running the pointer-memoized depth-first rewrite with a fresh cache produces
    the same result as the uncached pure traversal. -/
theorem applyOnceDFSPtrCached_eq {T : LExprParamsT} {ω : Type} [Append ω]
    (order : Order) (f : LExpr T → Option (LExpr T) × ω) (e : LExpr T) :
    applyOnceDFSPtrCached order f e = applyOnceDFS order f e :=
  run'_output_eq (applyOnceDFSPtrCache order f e) PtrCache.empty

/-- Running the pointer-memoized depth-first fold from any starting cache
    produces the same accumulated writer as the uncached pure fold. -/
theorem visitDFSPtrCache_run'_eq {T : LExprParamsT} {ω : Type} [Append ω]
    (order : Order) (f : LExpr T → ω) (e : LExpr T) (c : PtrCache (visitDFS order f)) :
    ((visitDFSPtrCache order f e).run' c).output = visitDFS order f e :=
  run'_output_eq (visitDFSPtrCache order f e) c

/-- Running the pointer-memoized depth-first fold with a fresh cache produces the
    same accumulated writer as the uncached pure fold. -/
theorem visitDFSPtrCached_eq {T : LExprParamsT} {ω : Type} [Append ω]
    (order : Order) (f : LExpr T → ω) (e : LExpr T) :
    visitDFSPtrCached order f e = visitDFS order f e :=
  run'_output_eq (visitDFSPtrCache order f e) PtrCache.empty

/-- A preorder fold collects, for every annotated operator node of `e`, what `f` gives at it,
    when `f` gives `x` at the node whatever its metadata. -/
theorem mem_visitDFS_of_opAnnots {T : LExprParamsT} {β : Type} (f : LExpr T → List β)
    {x : β} {o : Identifier T.base.IDMeta} {ty : T.TypeType}
    (hx : ∀ m, x ∈ f (.op m o (some ty))) :
    ∀ {e : LExpr T}, (o, ty) ∈ e.opAnnots → x ∈ visitDFS .preorder f e := by
  intro e h
  induction e with
  | const | bvar | fvar => simp [LExpr.opAnnots] at h
  | op m o' ty' =>
    cases ty' with
    | none => simp [LExpr.opAnnots] at h
    | some t =>
      simp only [LExpr.opAnnots, Option.toList_some, List.map_cons, List.map_nil,
        List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact hx m
  | abs m n ty b ih =>
    have := ih (by simpa [LExpr.opAnnots] using h)
    show x ∈ f _ ++ visitDFS .preorder f b
    exact List.mem_append_right _ this
  | quant m k n ty tr b ih1 ih2 =>
    simp only [LExpr.opAnnots, List.mem_append] at h
    show x ∈ f _ ++ visitDFS .preorder f tr ++ visitDFS .preorder f b
    rcases h with h | h <;> simp [ih1, ih2, h]
  | app m a b ih1 ih2 =>
    simp only [LExpr.opAnnots, List.mem_append] at h
    show x ∈ f _ ++ visitDFS .preorder f a ++ visitDFS .preorder f b
    rcases h with h | h <;> simp [ih1, ih2, h]
  | eq m a b ih1 ih2 =>
    simp only [LExpr.opAnnots, List.mem_append] at h
    show x ∈ f _ ++ visitDFS .preorder f a ++ visitDFS .preorder f b
    rcases h with h | h <;> simp [ih1, ih2, h]
  | ite m c t g ih1 ih2 ih3 =>
    simp only [LExpr.opAnnots, List.mem_append] at h
    show x ∈ f _ ++ visitDFS .preorder f c ++ visitDFS .preorder f t ++ visitDFS .preorder f g
    rcases h with (h | h) | h <;> simp [ih1, ih2, ih3, h]

/-- A preorder fold collects only what `f` gives at some node. -/
theorem exists_of_mem_visitDFS {T : LExprParamsT} {β : Type} (f : LExpr T → List β)
    {x : β} : ∀ {e : LExpr T}, x ∈ visitDFS .preorder f e → ∃ e', x ∈ f e' := by
  intro e h
  induction e with
  | const | bvar | fvar | op => exact ⟨_, h⟩
  | abs m n ty b ih =>
    change x ∈ f _ ++ visitDFS .preorder f b at h
    rcases List.mem_append.mp h with h | h
    · exact ⟨_, h⟩
    · exact ih h
  | quant m k n ty tr b ih1 ih2 =>
    change x ∈ f _ ++ visitDFS .preorder f tr ++
      visitDFS .preorder f b at h
    rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · exact ⟨_, h⟩
      · exact ih1 h
    · exact ih2 h
  | app m a b ih1 ih2 =>
    change x ∈ f _ ++ visitDFS .preorder f a ++
      visitDFS .preorder f b at h
    rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · exact ⟨_, h⟩
      · exact ih1 h
    · exact ih2 h
  | eq m a b ih1 ih2 =>
    change x ∈ f _ ++ visitDFS .preorder f a ++
      visitDFS .preorder f b at h
    rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · exact ⟨_, h⟩
      · exact ih1 h
    · exact ih2 h
  | ite m c t g ih1 ih2 ih3 =>
    change x ∈ f _ ++ visitDFS .preorder f c ++
      visitDFS .preorder f t ++ visitDFS .preorder f g at h
    rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · rcases List.mem_append.mp h with h | h
        · exact ⟨_, h⟩
        · exact ih1 h
      · exact ih2 h
    · exact ih3 h

/-- **A preorder fold collects only what `f` gives at a node of `e`**: an annotated operator
    node is one of `e`'s annotated operators, and a constant node holds one of `e`'s
    constants. -/
theorem exists_node_of_mem_visitDFS {T : LExprParamsT} {β : Type} (f : LExpr T → List β)
    {x : β} : ∀ {e : LExpr T}, x ∈ visitDFS .preorder f e → ∃ e', x ∈ f e' ∧
      (∀ m o ty, e' = .op m o (some ty) → (o, ty) ∈ e.opAnnots) ∧
      (∀ m c, e' = .const m c → c ∈ e.getConsts) := by
  intro e h
  induction e with
  | const m c =>
    refine ⟨_, h, ⟨fun _ _ _ he => (by cases he), fun _ _ he => ?_⟩⟩
    cases he; simp [LExpr.getConsts]
  | bvar | fvar =>
    exact ⟨_, h, ⟨fun _ _ _ he => (by cases he), fun _ _ he => (by cases he)⟩⟩
  | op m o ty =>
    refine ⟨_, h, ⟨fun _ _ _ he => ?_, fun _ _ he => by cases he⟩⟩
    cases he; simp [LExpr.opAnnots]
  | abs m n ty b ih =>
    change x ∈ f _ ++ visitDFS .preorder f b at h
    rcases List.mem_append.mp h with h | h
    · exact ⟨_, h, ⟨fun _ _ _ he => (by cases he), fun _ _ he => (by cases he)⟩⟩
    · obtain ⟨e', h1, h2, h3⟩ := ih h
      exact ⟨e', h1, ⟨fun m o ty he => by simpa [LExpr.opAnnots] using h2 m o ty he,
        fun m c he => by simpa [LExpr.getConsts] using h3 m c he⟩⟩
  | quant m k n ty tr b ih1 ih2 =>
    change x ∈ f _ ++ visitDFS .preorder f tr ++ visitDFS .preorder f b at h
    rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · exact ⟨_, h, ⟨fun _ _ _ he => (by cases he), fun _ _ he => (by cases he)⟩⟩
      · obtain ⟨e', h1, h2, h3⟩ := ih1 h
        exact ⟨e', h1, ⟨fun m o ty he => by simp [LExpr.opAnnots, h2 m o ty he],
          fun m c he => by simp [LExpr.getConsts, h3 m c he]⟩⟩
    · obtain ⟨e', h1, h2, h3⟩ := ih2 h
      exact ⟨e', h1, ⟨fun m o ty he => by simp [LExpr.opAnnots, h2 m o ty he],
        fun m c he => by simp [LExpr.getConsts, h3 m c he]⟩⟩
  | app m a b ih1 ih2 =>
    change x ∈ f _ ++ visitDFS .preorder f a ++ visitDFS .preorder f b at h
    rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · exact ⟨_, h, ⟨fun _ _ _ he => (by cases he), fun _ _ he => (by cases he)⟩⟩
      · obtain ⟨e', h1, h2, h3⟩ := ih1 h
        exact ⟨e', h1, ⟨fun m o ty he => by simp [LExpr.opAnnots, h2 m o ty he],
          fun m c he => by simp [LExpr.getConsts, h3 m c he]⟩⟩
    · obtain ⟨e', h1, h2, h3⟩ := ih2 h
      exact ⟨e', h1, ⟨fun m o ty he => by simp [LExpr.opAnnots, h2 m o ty he],
        fun m c he => by simp [LExpr.getConsts, h3 m c he]⟩⟩
  | eq m a b ih1 ih2 =>
    change x ∈ f _ ++ visitDFS .preorder f a ++ visitDFS .preorder f b at h
    rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · exact ⟨_, h, ⟨fun _ _ _ he => (by cases he), fun _ _ he => (by cases he)⟩⟩
      · obtain ⟨e', h1, h2, h3⟩ := ih1 h
        exact ⟨e', h1, ⟨fun m o ty he => by simp [LExpr.opAnnots, h2 m o ty he],
          fun m c he => by simp [LExpr.getConsts, h3 m c he]⟩⟩
    · obtain ⟨e', h1, h2, h3⟩ := ih2 h
      exact ⟨e', h1, ⟨fun m o ty he => by simp [LExpr.opAnnots, h2 m o ty he],
        fun m c he => by simp [LExpr.getConsts, h3 m c he]⟩⟩
  | ite m c t g ih1 ih2 ih3 =>
    change x ∈ f _ ++ visitDFS .preorder f c ++ visitDFS .preorder f t ++
      visitDFS .preorder f g at h
    rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · rcases List.mem_append.mp h with h | h
        · exact ⟨_, h, ⟨fun _ _ _ he => (by cases he), fun _ _ he => (by cases he)⟩⟩
        · obtain ⟨e', h1, h2, h3⟩ := ih1 h
          exact ⟨e', h1, ⟨fun m o ty he => by simp [LExpr.opAnnots, h2 m o ty he],
            fun m c he => by simp [LExpr.getConsts, h3 m c he]⟩⟩
      · obtain ⟨e', h1, h2, h3⟩ := ih2 h
        exact ⟨e', h1, ⟨fun m o ty he => by simp [LExpr.opAnnots, h2 m o ty he],
          fun m c he => by simp [LExpr.getConsts, h3 m c he]⟩⟩
    · obtain ⟨e', h1, h2, h3⟩ := ih3 h
      exact ⟨e', h1, ⟨fun m o ty he => by simp [LExpr.opAnnots, h2 m o ty he],
        fun m c he => by simp [LExpr.getConsts, h3 m c he]⟩⟩

end -- public section

end Traversal
end LExpr
end Lambda
