/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Lambda.LTy
import all Strata.DL.Lambda.LTy

/-! ## Sorts

Ground monomorphic types. They name the sort of a value in the denotational
semantics (`Strata.DL.Lambda.Denote.LExprDenote`) and the element types of
collection literals (`LConst.mapConst`, `LConst.sequenceConst`) and datatype values
(`LConst.dataConst`). Their properties, and
their decidable equality, are in `Strata.DL.Lambda.LSortProps`.
-/

namespace Lambda

/-- A sort is a ground monomorphic type — an `LMonoTy` with no free type
variables. We use a separate type rather than `LMonoTy` to avoid carrying
around proofs that a type has no type variables. -/
public inductive LSort where
  /-- A named type constructor applied to sort arguments. -/
  | tcons (name : String) (args : List LSort)
  /-- A bit vector sort of the given size. -/
  | bitvec (size : Nat)
deriving Repr, Hashable

public section

/-- The Boolean sort. -/
protected abbrev LSort.bool : LSort := .tcons "bool" []
/-- The integer sort. -/
protected abbrev LSort.int : LSort := .tcons "int" []
/-- The real sort. -/
protected abbrev LSort.real : LSort := .tcons "real" []
/-- The string sort. -/
protected abbrev LSort.string : LSort := .tcons "string" []
/-- The sort of the strings of carrier `c`. -/
protected abbrev LSort.strOf (c : Strata.Str.Carrier) : LSort := .tcons (strTyName c) []
/-- The sort `Map k v` of the total maps from `k` to `v`. -/
protected abbrev LSort.map (k v : LSort) : LSort := .tcons "Map" [k, v]
/-- The sort `Sequence a` of the finite sequences of `a`. -/
protected abbrev LSort.seq (a : LSort) : LSort := .tcons "Sequence" [a]

end

/-- Boolean equality of sorts, structurally. -/
public def LSort_eqb (s1 s2: LSort) : Bool :=
  match s1, s2 with
  | .tcons n1 a1, .tcons n2 a2 =>
    n1 == n2 && LSort_eqb_list a1 a2
  | .bitvec s1, .bitvec s2 => s1 == s2
  | _ , _ => false
where LSort_eqb_list : List LSort → List LSort → Bool
  | [], [] => true
  | x :: xs, y :: ys => LSort_eqb x y && LSort_eqb_list xs ys
  | _, _ => false

/-- Recursion on sorts with the hypothesis on the arguments of a constructor stated by list
    membership. -/
public def LSort.rec' (P : LSort → Sort u)
    (htcons : ∀ name args, (∀ x, x ∈ args → P x) → P (.tcons name args))
    (hbitvec : ∀ n, P (.bitvec n)) : ∀ s, P s
  | .tcons name args => htcons name args (fun x _ => rec' P htcons hbitvec x)
  | .bitvec n => hbitvec n

/-- The monomorphic type (without type variables) naming a sort. -/
@[expose] public def LSort.toMonoTy : LSort → LMonoTy
  | .tcons name args => .tcons name (map args)
  | .bitvec n => .bitvec n
where
  map : List LSort → List LMonoTy
  | [] => []
  | s :: ss => toMonoTy s :: map ss

/-- Whether a sort mentions the `Map` type constructor anywhere. The evaluators of the map
and sequence operations decline at a key or element sort with `Map`. -/
@[expose] public def LSort.hasMap : LSort → Bool
  | .tcons name args => name == "Map" || hasMapList args
  | .bitvec _ => false
where
  hasMapList : List LSort → Bool
  | [] => false
  | s :: ss => hasMap s || hasMapList ss

/-- Iterated arrow at the sort level: `mkArrow ret [s₁, s₂] = s₁ → s₂ → ret`. -/
@[expose] public def LSort.mkArrow (ret : LSort) : List LSort → LSort
  | [] => ret
  | s :: ss => .tcons "arrow" [s, LSort.mkArrow ret ss]

/-- Whether a sort can be the sort of a datatype value (`LConst.dataConst`): a type
constructor other than the built-in `bool`, `int`, `real`, the five string types (`string`,
`cpString`, `u16String`, `u8String`, `u32String`), `arrow`, `Map` and `Sequence`. -/
@[expose] public def LSort.isDataSort : LSort → Bool
  | .tcons name _ => !["bool", "int", "real", "string", "cpString", "u16String", "u8String",
      "u32String", "arrow", "Map", "Sequence"].contains name
  | .bitvec _ => false

/-- Whether syntactic equality of well-typed constants of a sort is semantic equality: the sorts
built from `bool`, `int`, `real`, the five string types, `bitvec n` and `Sequence`. A map literal is not
canonical (two different literals can denote the same map, e.g. when the key sort is finite),
nor is a datatype value (`LConst.dataConst`), whose operator need not be a constructor. -/
@[expose] public def LSort.litCanonical : LSort → Bool
  | .tcons "bool" [] | .tcons "int" [] | .tcons "real" [] => true
  | .tcons "string" [] | .tcons "cpString" [] | .tcons "u16String" [] | .tcons "u8String" []
  | .tcons "u32String" [] => true
  | .bitvec _ => true
  | .tcons "Sequence" [a] => litCanonical a
  | _ => false

end Lambda

namespace Lambda

/-- The sort a monomorphic type names, if it has no type variables. -/
@[expose] public def LMonoTy.toSort? : LMonoTy → Option LSort
  | .ftvar _ => none
  | .bitvec n => some (.bitvec n)
  | .tcons name args => (toSortList? args).map (.tcons name)
where
  toSortList? : List LMonoTy → Option (List LSort)
  | [] => some []
  | t :: ts => match toSort? t, toSortList? ts with
    | some s, some ss => some (s :: ss)
    | _, _ => none

public section

/-! ### Substituting sorts for opaque types

`substOpaque σ` replaces every nullary type constructor `n` that `σ` maps to a sort `s` by `s`,
in a sort, a monotype and a type scheme. The opaque types a pass declares are nullary type
constructors, so this is how an opaque type is read as a given sort. -/

/-- A substitution of sorts for nullary type constructors, by name. -/
abbrev OpaqueTypeSubst := String → Option LSort

/-- `σ` maps no built-in type: only names that `LSort.isDataSort` accepts. -/
@[expose] def OpaqueTypeSubst.AvoidsBuiltins (σ : OpaqueTypeSubst) : Prop :=
  ∀ n s, σ n = some s → (LSort.tcons n []).isDataSort = true

/-- Replace every nullary type constructor that `σ` maps by its sort. -/
@[expose] def LSort.substOpaque (σ : OpaqueTypeSubst) : LSort → LSort
  | .tcons name [] => (σ name).getD (.tcons name [])
  | .tcons name (a :: as) => .tcons name (map (a :: as))
  | .bitvec n => .bitvec n
where
  map : List LSort → List LSort
  | [] => []
  | s :: ss => substOpaque σ s :: map ss

/-- Replace every nullary type constructor that `σ` maps by the type of its sort. -/
@[expose] def LMonoTy.substOpaque (σ : OpaqueTypeSubst) : LMonoTy → LMonoTy
  | .ftvar x => .ftvar x
  | .tcons name [] => ((σ name).map LSort.toMonoTy).getD (.tcons name [])
  | .tcons name (a :: as) => .tcons name (map (a :: as))
  | .bitvec n => .bitvec n
where
  map : List LMonoTy → List LMonoTy
  | [] => []
  | t :: ts => substOpaque σ t :: map ts

/-- `LMonoTy.substOpaque` on the body of a type scheme. -/
@[expose] def LTy.substOpaque (σ : OpaqueTypeSubst) : LTy → LTy
  | .forAll xs τ => .forAll xs (τ.substOpaque σ)

/-! ### Type names -/

/-- Every type constructor name the sort mentions satisfies `p`. -/
@[expose] def LSort.allTyNames (p : String → Bool) : LSort → Bool
  | .bitvec _ => true
  | .tcons name args => p name && map args
where
  map : List LSort → Bool
  | [] => true
  | s :: ss => allTyNames p s && map ss

end -- public section

end Lambda
