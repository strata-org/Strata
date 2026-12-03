/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.AggregateTypesFactory
public meta import Strata.Languages.Core.Identifiers
import all Strata.DL.Lambda.IntBoolFactory
import all Strata.DL.Lambda.LTy
import all Strata.DL.Lambda.LExpr
import all Strata.DL.Lambda.Factory
import all Strata.DL.Lambda.FactoryWF

/-! # The `Map` operations for separation logic over a heap held in a map

A heap is a Core map `h : Map k v` whose cells holding a value `d` are unallocated. These
functions of `Core.Factory` let a contract state a separating conjunction of such heaps;
`Core.Logic.SeparationUsingMapHeapProps` reads them in any model, and
`Core.Logic.SeparationUsingMapHeapLogic` relates them to the heaps of `Core.Logic.Separation`.

- `mapSplitFunc` — `Map.split(h, h1, h2, d)`: `h` splits into the disjoint heaps `h1` and `h2`.
- `mapSepConjFunc` — `Map.sepConj(h, P1, P2, d)`: `h` splits into heaps satisfying `P1` and `P2`,
  the separating conjunction `P1 ∗ P2` of two predicates on heaps.
- `mapSepImpFunc` — `Map.sepImp(h, P1, P2, d)`: composing `h` with any disjoint heap
  satisfying `P1` gives a heap satisfying `P2`, the separating implication (magic wand)
  `P1 -∗ P2` of two predicates on heaps, at `h`.
- `mapSplitTy`, `mapSepConjTy` and `mapSepImpTy` — their types at given key and value types.

All are uninterpreted, with one axiom each. `Map.sepConj` and `Map.sepImp` take predicates, so
the SMT encoder, which rejects function-typed parameters, does not encode a program that applies
them.
-/

namespace Core
open Lambda LTy.Syntax LExpr.SyntaxMono Core.Syntax

public section

/-- The type of `Map.split` on maps from keys of type `K` to values of type `V`. -/
abbrev mapSplitTy (K V : LMonoTy) : LMonoTy :=
  .arrow (.tcons "Map" [K, V]) (.arrow (.tcons "Map" [K, V])
    (.arrow (.tcons "Map" [K, V]) (.arrow V .bool)))

/-- The type of `Map.sepConj` on maps from keys of type `K` to values of type `V`. -/
abbrev mapSepConjTy (K V : LMonoTy) : LMonoTy :=
  .arrow (.tcons "Map" [K, V]) (.arrow (.arrow (.tcons "Map" [K, V]) .bool)
    (.arrow (.arrow (.tcons "Map" [K, V]) .bool) (.arrow V .bool)))

/-- The type of `Map.sepImp` on maps from keys of type `K` to values of type `V`. -/
abbrev mapSepImpTy (K V : LMonoTy) : LMonoTy := mapSepConjTy K V

/- The split of a heap `h : Map k v` into the disjoint heaps `h1` and `h2`, the value `d` meaning
   "unallocated": every cell is allocated in at most one of `h1` and `h2`, and `h` holds what
   they hold together. Its one axiom characterizes it cell by cell. -/
def mapSplitFunc : WFLFunc CoreLParams :=
  polyUneval "Map.split" ["k", "v"]
    [("h", mapTy mty[%k] mty[%v]), ("h1", mapTy mty[%k] mty[%v]),
      ("h2", mapTy mty[%k] mty[%v]), ("d", mty[%v])] mty[bool]
    (axioms := [
      -- forall h, h1, h2, d :: Map.split(h, h1, h2, d) == (forall i ::
      --   if h1[i] == d then h[i] == h2[i] else (if h2[i] == d then h[i] == h1[i] else false))
      eb[∀ (Map %k %v): -- %3 h
          (∀ (Map %k %v): -- %2 h1
            (∀ (Map %k %v): -- %1 h2
              (∀ (%v): -- %0 d
                {(((((~Map.split : (Map %k %v) → (Map %k %v) → (Map %k %v) → %v → bool) %3) %2)
                  %1) %0)}
                (((((~Map.split : (Map %k %v) → (Map %k %v) → (Map %k %v) → %v → bool) %3) %2)
                  %1) %0)
                ==
                (∀ (%k): -- %0 i; %1 d, %2 h2, %3 h1, %4 h
                  (if ((((~select : (Map %k %v) → %k → %v) %3) %0) == %1) then
                    ((((~select : (Map %k %v) → %k → %v) %4) %0) ==
                      (((~select : (Map %k %v) → %k → %v) %2) %0))
                  else
                    (if ((((~select : (Map %k %v) → %k → %v) %2) %0) == %1) then
                      ((((~select : (Map %k %v) → %k → %v) %4) %0) ==
                        (((~select : (Map %k %v) → %k → %v) %3) %0))
                    else #false))))))]
    ])

/- The separating conjunction `P1 ∗ P2` of two predicates on heaps `Map k v`, the value `d`
   meaning "unallocated": `h` splits into a heap satisfying `P1` and a disjoint one satisfying
   `P2`. Its one axiom defines it through `Map.split`. -/
def mapSepConjFunc : WFLFunc CoreLParams :=
  polyUneval "Map.sepConj" ["k", "v"]
    [("h", mapTy mty[%k] mty[%v]), ("P1", .arrow (mapTy mty[%k] mty[%v]) mty[bool]),
      ("P2", .arrow (mapTy mty[%k] mty[%v]) mty[bool]), ("d", mty[%v])] mty[bool]
    (axioms := [
      -- forall h, P1, P2, d :: Map.sepConj(h, P1, P2, d) ==
      --   (exists h1, h2 :: Map.split(h, h1, h2, d) && P1(h1) && P2(h2))
      eb[∀ (Map %k %v): -- %3 h
          (∀ ((Map %k %v) → bool): -- %2 P1
            (∀ ((Map %k %v) → bool): -- %1 P2
              (∀ (%v): -- %0 d
                {(((((~Map.sepConj : (Map %k %v) → ((Map %k %v) → bool) →
                  ((Map %k %v) → bool) → %v → bool) %3) %2) %1) %0)}
                (((((~Map.sepConj : (Map %k %v) → ((Map %k %v) → bool) →
                  ((Map %k %v) → bool) → %v → bool) %3) %2) %1) %0)
                ==
                (∃ (Map %k %v): -- %0 h1; %1 d, %2 P2, %3 P1, %4 h
                  (∃ (Map %k %v): -- %0 h2; %1 h1, %2 d, %3 P2, %4 P1, %5 h
                    (((~Bool.And : bool → bool → bool)
                      (((~Bool.And : bool → bool → bool)
                        (((((~Map.split : (Map %k %v) → (Map %k %v) → (Map %k %v) → %v → bool)
                          %5) %1) %0) %2))
                        (%4 %1)))
                      (%3 %0)))))))]
    ])

/- The separating implication (magic wand) `P1 -∗ P2` of two predicates on heaps `Map k v`, at
   `h`, the value `d` meaning "unallocated": every heap `h2` that splits into `h` and a heap `h1`
   satisfying `P1` satisfies `P2`. Its one axiom defines it through `Map.split`.
   It agrees with standard separation logic only at heaps that leave room for the extension:
   a map allocating every address has only the empty extension, so there `P1 -∗ false` holds
   for every `P1` that needs a cell (`Core.Logic.Separation.mapSepImp_of_full`). -/
def mapSepImpFunc : WFLFunc CoreLParams :=
  polyUneval "Map.sepImp" ["k", "v"]
    [("h", mapTy mty[%k] mty[%v]), ("P1", .arrow (mapTy mty[%k] mty[%v]) mty[bool]),
      ("P2", .arrow (mapTy mty[%k] mty[%v]) mty[bool]), ("d", mty[%v])] mty[bool]
    (axioms := [
      -- forall h, P1, P2, d :: Map.sepImp(h, P1, P2, d) ==
      --   (forall h1, h2 :: Map.split(h2, h, h1, d) && P1(h1) ==> P2(h2))
      eb[∀ (Map %k %v): -- %3 h
          (∀ ((Map %k %v) → bool): -- %2 P1
            (∀ ((Map %k %v) → bool): -- %1 P2
              (∀ (%v): -- %0 d
                {(((((~Map.sepImp : (Map %k %v) → ((Map %k %v) → bool) →
                  ((Map %k %v) → bool) → %v → bool) %3) %2) %1) %0)}
                (((((~Map.sepImp : (Map %k %v) → ((Map %k %v) → bool) →
                  ((Map %k %v) → bool) → %v → bool) %3) %2) %1) %0)
                ==
                (∀ (Map %k %v): -- %0 h1; %1 d, %2 P2, %3 P1, %4 h
                  (∀ (Map %k %v): -- %0 h2; %1 h1, %2 d, %3 P2, %4 P1, %5 h
                    (((~Bool.Implies : bool → bool → bool)
                      (((~Bool.And : bool → bool → bool)
                        (((((~Map.split : (Map %k %v) → (Map %k %v) → (Map %k %v) → %v → bool)
                          %0) %5) %1) %2))
                        (%4 %1)))
                      (%3 %0)))))))]
    ])

end -- public section

end Core
