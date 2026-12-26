/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Init
public import Std.Data.HashMap.Basic

/-! # Safe pointer-address caches

This module implements the "pointer address hashing" cache of Section 5 of
[Sealing Pointer-Based Optimizations Behind Pure Functions](https://arxiv.org/abs/2003.01685)
(Selsam, Hudon, de Moura).
Given a function `f: A -> B`, it builds a cache whose key is the pointer
address of `x:A` and the returned value `f (x:A)` is memoized (not calculated twice).
This pointer-address cache is safe to use for two reasons:

(1) The address of a Lean object doesn't change during its lifetime
  (uses reference counting). Other languages like Java or OCaml which uses the
  moving garbage collection don't have this property.
(2) The cache keeps a reference to the key objects, hence it is never
  deallocated by the garbage collector.

## How is it implemented?

Lean4 provides `ptrAddrUnsafe` and `ptrEq` which expose the address
of a Lean object, but using these is unsafe because they can distinguish between two
definitionally equivalent Lean terms.
To prevent the accident, Lean4 provides a safer alternative which is the
`withPtrAddr (x:A) (f:USize -> B) (h : ∀ (u₁ u₂ : USize), f u₁ = f u₂)` function.
The additional argument `h` must be given to `withPtrAddr` to ensure that
`f` returns identically regardless of the pointer address.

The paper & this file implement a cache lookup + update function using
the safe `withPtrAddr` function, with `A` being the key type and `B` being
the `(value type × cache type)`
(precisely speaking `B` is `cache type → (value type × cache type)`, but let's
 simplify it to just a pair type).

A challenge is to make `B` indistinguishable by comparison, which is needed
by the `h` argument of `withPtrAddr`. Constructing this isn't straightforward
for two reasons:
(1) The value type might not be a subsingleton (e.g., `String`).
   ("subsingleton" is just a fancy way of calling a set with indistinguishable
    elements, e.g., `Unit` or `False`)
(2) The cache type might not be a subsingleton (e.g., `HashMap` from `USize` to values)

To address (1), it defines a dependent wrapper type `Result f key` where `f`
is the function to memoize and `key` is the key to look up. For example, if
a key is `3`, the result is wrapped in the `Result f 3` type with a proof
that `f 3 = <the value>`. This `Result f 3` is a subsingleton because `f 3`
cannot have two different values.

To address (2), it uses a quotient type, specifically `Squash T` which makes
all elements of the set `T` as equal.
However, for consistency, the element of `Squash T` cannot be applied to any
function that can possibly distinguish differences, which will include many
useful functions of `T`.
In the case of `PtrCache`, `T` is `HashMap USize ...`. The cache itself is
`Squash`ed, so its contents are never observable as data; we only ever rewrite
it into another squashed cache (on insert) or read out a `Result f x` that is
uniquely determined by the query (on lookup).
-/

namespace Strata.PtrCache

public section

/-! ## §5.1 primitive: imprecise pointer-equality test

Lean core ships `withPtrEq`/`withPtrEqDecEq` (§3) and `withPtrAddr` (§5.2), but
not the imprecise variant of §5.1, so we add it here. -/

/-- The result of an imprecise pointer-equality test on `x` and `y`: either we
    learn nothing (`unknown`), or we obtain a proof that `x = y` (`yesEqual`). -/
inductive PtrEqResult {α : Type} (x y : α) : Type where
  | unknown  : PtrEqResult x y
  | yesEqual : x = y → PtrEqResult x y

/-- withPtrEqResultUnsafe and withPtrEqResult are not supported by Lean4's
    standard library. However, the behavior of withPtrEqResult and
    withPtrEqResultUnsafe is not distinguishable because the return
    types are both subsingleton. The two functions are precisely copies
    of the code in §5.1. -/
@[inline] unsafe def withPtrEqResultUnsafe {α β : Type} [Subsingleton β]
    (x y : α) (k : PtrEqResult x y → β) : β :=
  if ptrEq x y then k (.yesEqual lcProof) else k .unknown

/-- Imprecise pointer-equality test (§5.1). The reference implementation always
    reports `unknown`; the accelerated implementation reports `yesEqual` when
    `x` and `y` are pointer-identical. Sound because `β` is a subsingleton, so
    `k` returns the same value (up to equality) regardless of the branch. -/
@[implemented_by withPtrEqResultUnsafe]
def withPtrEqResult {α β : Type} [Subsingleton β]
    (x y : α) (k : PtrEqResult x y → β) : β :=
  k .unknown

/-! ## §5.1 proof-carrying value and cache entries -/

/-- A value together with a proof that it equals `f x`. For a fixed `x` this is
    a subsingleton (its only inhabitant is `f x`), so it can be returned from a
    `withPtrAddr`/`withPtrEqResult` continuation; but its value varies with `x`. -/
structure Result {α β : Type} (f : α → β) (x : α) where
  output : β
  h      : output = f x

instance {α β : Type} {f : α → β} {x : α} : Subsingleton (Result f x) :=
  ⟨fun a b => by
    cases a with | mk ao ah =>
    cases b with | mk bo bh =>
    subst ah; subst bh; rfl⟩

/-- A cache entry: an input node paired with its (proof-carrying) result. -/
structure Entry {α β : Type} (f : α → β) where
  input  : α
  result : Result f input

/-- A pointer-address cache for `f`. Backed by a `Std.HashMap` keyed by memory
    address (obtained transiently via `withPtrAddr`, never stored as data), and
    `Squash`ed so its contents are never observable — only the per-query
    `Result f x` (uniquely determined by `x`) is ever read out. -/
def PtrCache {α β : Type} (f : α → β) : Type :=
  Squash (Std.HashMap USize (List (Entry f)))

/-- The empty pointer cache. -/
def PtrCache.empty {α β : Type} {f : α → β} : PtrCache f := Squash.mk {}

instance {α β : Type} {f : α → β} : Subsingleton (PtrCache f) :=
  inferInstanceAs (Subsingleton (Squash _))

/-- The state monad threading a `PtrCache f`, producing a `Result f x`. -/
abbrev PtrCacheM {α β : Type} (f : α → β) (x : α) : Type :=
  StateM (PtrCache f) (Result f x)

/-! ## §5.1: search within a bucket by imprecise pointer equality -/

/-- Search a bucket for `x₀` using only pointer equality (never structural
    equality). On a hit, return the stored result re-typed at `x₀`. On a miss,
    run the continuation `k`, record the freshly computed entry via `update`,
    and return it. -/
def evalImpreciseBucket {α β : Type} {f : α → β} {γ : Type} [Subsingleton γ]
    (x₀ : α) (k : StateM γ (Result f x₀)) (update : Entry f → StateM γ Unit)
    (es : List (Entry f)) : StateM γ (Result f x₀) :=
  match es with
  | [] => do
    let r ← k
    update ⟨x₀, r⟩
    pure r
  | ⟨x, r⟩ :: rest =>
    withPtrEqResult x x₀ fun pr =>
      match pr with
      | .yesEqual h => pure (h ▸ r)
      | .unknown    => evalImpreciseBucket x₀ k update rest
  termination_by es

/-! ## §5.2: the pointer-address cache lookup -/

/-- Query the pointer cache for `x`, memoizing `f x` by memory address. On a
    miss, `k` (typically the caller recursing on `x`'s children) computes the
    result, which is then inserted into the bucket for `x`'s address. -/
def evalPtrCache {α β : Type} {f : α → β} (x : α) (k : PtrCacheM f x) :
    PtrCacheM f x := do
  let s ← get
  withPtrAddr x
    (fun u => Squash.lift s fun m =>
      let update : Entry f → StateM (PtrCache f) Unit := fun e =>
        modify fun c => Squash.lift c fun m' =>
          Squash.mk (m'.insert u (e :: m'.getD u []))
      evalImpreciseBucket x k update (m.getD u []))
    (fun _ _ => Subsingleton.elim _ _)

/-! ## Single-slot variant

`PtrCache` never evicts: every input it has ever seen stays reachable, so a
caller whose results are large retains memory proportional to the number of
distinct inputs. `PtrCache1` bounds retention at one entry — the most recently
computed (input, result) pair — for callers whose reuse pattern is
consecutive. -/

/-- A single-slot pointer cache for `f`: at most the most recently computed
    entry is retained. -/
def PtrCache1 {α β : Type} (f : α → β) : Type :=
  Squash (Option (Entry f))

/-- The empty single-slot cache. -/
def PtrCache1.empty {α β : Type} {f : α → β} : PtrCache1 f := Squash.mk none

instance {α β : Type} {f : α → β} : Subsingleton (PtrCache1 f) :=
  inferInstanceAs (Subsingleton (Squash _))

/-- The state monad threading a `PtrCache1 f`, producing a `Result f x`. -/
abbrev PtrCache1M {α β : Type} (f : α → β) (x : α) : Type :=
  StateM (PtrCache1 f) (Result f x)

/-- Query the slot for `x`. A pointer hit on the stored input returns the
    stored result; otherwise `k` computes the result, which *replaces* the
    slot. -/
def evalPtrCache1 {α β : Type} {f : α → β} (x : α) (k : PtrCache1M f x) :
    PtrCache1M f x := do
  let s ← get
  Squash.lift s fun slot =>
    evalImpreciseBucket x k (fun e => modify fun _ => Squash.mk (some e)) slot.toList


/-! ## Caches inside a larger state

`evalPtrCache` threads a `PtrCache f` as the whole state. A computation that keeps
several caches (for example the memoized `LExpr.eval`, which shares one cache for
`eval` and one for `isValue`) keeps them in one structure `σ` and reaches each with a
projection `getC` and an update `modC`. `σ` must be a subsingleton, which it is
when every field is a squashed cache. -/

/-- `evalPtrCache` on a cache that is one field of the state `σ`: `getC` reads it and
    `modC s g` replaces it by `g` of it. Write `modC` as
    `fun s g => { s with c := g s.c }`, so that the update is in place. -/
@[inline] def evalPtrCacheWith {α β σ : Type} {f : α → β} [Subsingleton σ]
    (getC : σ → PtrCache f) (modC : σ → (PtrCache f → PtrCache f) → σ)
    (x : α) (k : StateM σ (Result f x)) : StateM σ (Result f x) := do
  let s ← get
  withPtrAddr x
    (fun u => Squash.lift (getC s) fun m =>
      let update : Entry f → StateM σ Unit := fun e =>
        modify fun s' => modC s' fun c => Squash.lift c fun m' =>
          Squash.mk (m'.insert u (e :: m'.getD u []))
      evalImpreciseBucket x k update (m.getD u []))
    (fun _ _ => Subsingleton.elim _ _)

/-! ## Indexed caches

`PtrCacheI f` memoizes a family `f : ι → α → β`, keyed by a hash of the index and the
pointer address of the argument. An entry answers a query `(i₀, x₀)` only when its index
is (decidably) `i₀` and its input is pointer-equal to `x₀`. -/

/-- The entries of an indexed family stored under one key: each an index, an input and its
    result. -/
inductive IChain {ι α β : Type} (f : ι → α → β) where
  | nil
  | cons (idx : ι) (input : α) (result : Result (f idx) input) (rest : IChain f)

/-- A pointer-address cache for the family `f`, keyed by a hash of (index, address). -/
def PtrCacheI {ι α β : Type} (f : ι → α → β) : Type :=
  Squash (Std.HashMap UInt64 (IChain f))

/-- The empty indexed cache. -/
def PtrCacheI.empty {ι α β : Type} {f : ι → α → β} : PtrCacheI f :=
  Squash.mk {}

instance {ι α β : Type} {f : ι → α → β} : Subsingleton (PtrCacheI f) :=
  inferInstanceAs (Subsingleton (Squash _))

/-- The key of index `i` and address `u` in a `PtrCacheI`. -/
@[inline] def PtrCacheI.key {ι : Type} [Hashable ι] (i : ι) (u : USize) : UInt64 :=
  mixHash (hash i) u.toUInt64

/-- The result stored in `c` for index `i₀` and an input pointer-equal to `x₀`, else
    `onMiss`. -/
def IChain.find {ι α β σ : Type} [DecidableEq ι] {f : ι → α → β} [Subsingleton σ]
    (i₀ : ι) (x₀ : α) (onMiss : StateM σ (Result (f i₀) x₀)) :
    IChain f → StateM σ (Result (f i₀) x₀)
  | .nil => onMiss
  | .cons i x r rest =>
    if hi : i = i₀ then
      withPtrEqResult x x₀ fun
        | .yesEqual h => pure (by subst hi; subst h; exact r)
        | .unknown => IChain.find i₀ x₀ onMiss rest
    else IChain.find i₀ x₀ onMiss rest

/-- Query the indexed cache, a field of the state `σ` (see `evalPtrCacheWith`), for
    `f i x`. On a miss, `k` computes it and the result is added under the key of
    `(i, x)`. -/
@[inline] def evalPtrCacheIWith {ι α β σ : Type} [Hashable ι] [DecidableEq ι]
    {f : ι → α → β} [Subsingleton σ]
    (getC : σ → PtrCacheI f) (modC : σ → (PtrCacheI f → PtrCacheI f) → σ)
    (i : ι) (x : α) (k : StateM σ (Result (f i) x)) : StateM σ (Result (f i) x) := do
  let s ← get
  withPtrAddr x
    (fun u => Squash.lift (getC s) fun m =>
      let key := PtrCacheI.key i u
      let onMiss : StateM σ (Result (f i) x) := do
        let r ← k
        modify fun s' => modC s' fun c' => Squash.lift c' fun m' =>
          Squash.mk (m'.alter key fun o => some (.cons i x r (o.getD .nil)))
        pure r
      IChain.find i x onMiss (m.getD key .nil))
    (fun _ _ => Subsingleton.elim _ _)

/-- A value known to equal `x` is unique, so it can be returned from a
    `withPtrEqResult` continuation. -/
instance subsingletonEqSubtype {α : Type} {x : α} : Subsingleton {r : α // r = x} :=
  ⟨fun ⟨_, ha⟩ ⟨_, hb⟩ => by subst ha; subst hb; rfl⟩

/-! ## Rebuilding a node only when a child changed -/

/-- `mk a'`, or `e` itself when `a'` is pointer-equal to `a`, where `e = mk a`. -/
@[inline] def reuse1 {α β : Type} (e : α) (mk : β → α) (a a' : β) (he : e = mk a) :
    {r // r = mk a'} :=
  withPtrEqResult a a' fun
    | .yesEqual ha => ⟨e, by rw [he, ha]⟩
    | .unknown => ⟨mk a', rfl⟩

/-- `mk a' b'`, or `e` itself when each new child is pointer-equal to the old one, where
    `e = mk a b`. -/
@[inline] def reuse2 {α β γ : Type} (e : α) (mk : β → γ → α) (a a' : β) (b b' : γ)
    (he : e = mk a b) : {r // r = mk a' b'} :=
  withPtrEqResult a a' fun
    | .yesEqual ha => withPtrEqResult b b' fun
      | .yesEqual hb => ⟨e, by rw [he, ha, hb]⟩
      | .unknown => ⟨mk a' b', rfl⟩
    | .unknown => ⟨mk a' b', rfl⟩

/-- `mk a' b' c'`, or `e` itself when each new child is pointer-equal to the old one, where
    `e = mk a b c`. -/
@[inline] def reuse3 {α β γ δ : Type} (e : α) (mk : β → γ → δ → α) (a a' : β) (b b' : γ)
    (c c' : δ) (he : e = mk a b c) : {r // r = mk a' b' c'} :=
  withPtrEqResult a a' fun
    | .yesEqual ha => withPtrEqResult b b' fun
      | .yesEqual hb => withPtrEqResult c c' fun
        | .yesEqual hc => ⟨e, by rw [he, ha, hb, hc]⟩
        | .unknown => ⟨mk a' b' c', rfl⟩
      | .unknown => ⟨mk a' b' c', rfl⟩
    | .unknown => ⟨mk a' b' c', rfl⟩

/-! ## Lists of results -/

/-- Run `g` on each element of `l`, returning the outputs with a proof that they are
    `l.map f`. -/
def mapResults {α β σ : Type} {f : α → β} (g : (x : α) → StateM σ (Result f x)) :
    (l : List α) → StateM σ {l' : List β // l' = l.map f}
  | [] => pure ⟨[], rfl⟩
  | a :: as => do
    let r ← g a
    let rs ← mapResults g as
    pure ⟨r.output :: rs.1, by rw [r.h, rs.2]; rfl⟩

/-- `l.all p`, computed with `g`, which stops at the first `false`. -/
def allResults {α σ : Type} {p : α → Bool} (g : (x : α) → StateM σ (Result p x)) :
    (l : List α) → StateM σ {b : Bool // b = l.all p}
  | [] => pure ⟨true, rfl⟩
  | a :: as => do
    let r ← g a
    if h : r.output then
      let rs ← allResults g as
      pure ⟨rs.1, by rw [List.all_cons, ← r.h, h, rs.2]; rfl⟩
    else
      pure ⟨false, by rw [List.all_cons, ← r.h]; simp [h]⟩

end

end Strata.PtrCache
