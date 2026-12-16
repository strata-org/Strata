/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Util.PtrCache

/-! # Equality decisions memoized on pointer pairs

A structural equality test on values that share subterms (DAGs) walks each shared subterm once
per path to it, which is exponential in the depth of the sharing. `memoEq x y k` memoizes the
decision of `x = y` by the pair of memory addresses of `x` and `y`, so a walk that reaches the
same pair of nodes again reads the stored decision instead of running `k`.

The cache is the one of `Strata.PtrCache` (Selsam, Hudon, de Moura, Section 5), keyed by a pair
of addresses: the addresses are obtained transiently via `withPtrAddr`, the `Std.HashMap` is
`Squash`ed, and each entry carries its decision `Decidable (x = y)`, a subsingleton, so an entry
is re-typed at a query only through pointer equality of both of its components with the query's
(`Strata.PtrCache.withPtrEqResult`), never through structural equality. The reference
implementation of `withPtrAddr` passes address `0` and that of `withPtrEqResult` never reports a
hit, so the reference implementation of `memoEq` runs `k` at every query and returns the same
decision, the only inhabitant of `Decidable (x = y)`.

Two runtime facts make the address key safe in the compiled implementation:
1. Each entry holds `x` and `y` themselves, which keeps them alive as long as the cache, so no
   address in the map can be reused by another object while the cache lives.
2. A hit needs pointer equality of both components of an entry with the queried pair
   (`evalBucket`), so a collision on the address key (two pairs with the same key) can only
   miss, never return the decision of another pair. -/

namespace Strata.PtrPairCache

public section

/-- A cache entry: two values with the decision of their equality. -/
structure Entry (α : Type) where
  x : α
  y : α
  dec : Decidable (x = y)

/-- A cache of equality decisions on values of `α`, keyed by the pair of their addresses and
    `Squash`ed so its contents are never observable. -/
def PtrPairCache (α : Type) : Type :=
  Squash (Std.HashMap (USize × USize) (List (Entry α)))

/-- The empty cache. -/
def PtrPairCache.empty {α : Type} : PtrPairCache α := Squash.mk {}

instance {α : Type} : Subsingleton (PtrPairCache α) :=
  inferInstanceAs (Subsingleton (Squash _))

/-- The state monad threading a cache of decisions on `α`. -/
abbrev EqM (α : Type) : Type → Type := StateM (PtrPairCache α)

/-- Search a bucket for the pair `(x₀, y₀)` by pointer equality of both components. On a hit,
    return the stored decision re-typed at `(x₀, y₀)`; on a miss, run `k`, record its decision
    via `update`, and return it. -/
def evalBucket {α : Type} (x₀ y₀ : α) (k : EqM α (Decidable (x₀ = y₀)))
    (update : Entry α → EqM α Unit) (es : List (Entry α)) : EqM α (Decidable (x₀ = y₀)) :=
  match es with
  | [] => do
    let r ← k
    update ⟨x₀, y₀, r⟩
    pure r
  | ⟨x, y, d⟩ :: rest =>
    PtrCache.withPtrEqResult x x₀ fun
    | .yesEqual hx =>
      PtrCache.withPtrEqResult y y₀ fun
      | .yesEqual hy => pure (hx ▸ hy ▸ d)
      | .unknown => evalBucket x₀ y₀ k update rest
    | .unknown => evalBucket x₀ y₀ k update rest

/-- The decision of `x = y`, memoized by the pair of addresses of `x` and `y`: a stored decision
    for the same pair of objects, or else the decision `k` computes, which is stored. -/
def memoEq {α : Type} (x y : α) (k : EqM α (Decidable (x = y))) :
    EqM α (Decidable (x = y)) := do
  let s ← get
  withPtrAddr x
    (fun u => withPtrAddr y
      (fun v => Squash.lift s fun m =>
        let update : Entry α → EqM α Unit := fun e =>
          modify fun c => Squash.lift c fun m' =>
            Squash.mk (m'.insert (u, v) (e :: m'.getD (u, v) []))
        evalBucket x y k update (m.getD (u, v) []))
      (fun _ _ => Subsingleton.elim _ _))
    (fun _ _ => Subsingleton.elim _ _)

/-- The decision of `p ∧ q` from those of `p` and `q`; the decision of `q` is computed only when
    `p` holds. -/
@[inline] def andM {σ : Type} {p q : Prop} (dp : StateM σ (Decidable p))
    (dq : StateM σ (Decidable q)) : StateM σ (Decidable (p ∧ q)) := do
  match ← dp with
  | isFalse hp => pure (isFalse fun h => hp h.1)
  | isTrue hp =>
    match ← dq with
    | isFalse hq => pure (isFalse fun h => hq h.2)
    | isTrue hq => pure (isTrue ⟨hp, hq⟩)

/-- The decision of `p` from that of an equal proposition `q`. -/
@[inline] def castDec {σ : Type} {p q : Prop} (h : p = q) (d : StateM σ (Decidable q)) :
    StateM σ (Decidable p) :=
  (h ▸ ·) <$> d

/-- `x = y` decided by pointer equality first, then by `DecidableEq`. -/
@[inline] def ptrDecEq {σ : Type} {α : Type} [DecidableEq α] (x y : α) :
    StateM σ (Decidable (x = y)) :=
  pure (withPtrEqDecEq x y fun _ => decEq x y)

end

end Strata.PtrPairCache
