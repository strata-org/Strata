/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Lambda.Denote.LExprAnnotated
public import Strata.DL.Lambda.Factory
public import Strata.DL.Lambda.LExprCtorsInProps
meta import Init.Grind.Cases
import Std.Tactic.BVDecide.Normalize.BitVec
import Std.Tactic.BVDecide.Normalize.Prop
public import Strata.Util.HListProps
public import Strata.Util.Real

/-!
## Core Denotational Semantics

Defines the `denote` function and the relational `Denotes` predicate mapping
well-typed lambda expressions to Lean values. `Denotes` is used to prove
correct unfolding lemmas for `denote` that minimize exposure to dependent types.
Also defines interpretation structures (`OpInterp`, `IdentInterp`,
`FactoryG.InterpConsistent`, etc.) and satisfaction/validity.

- `LExpr.denote` — denotation function for well-typed expressions
- `Denotes` — relational specification of `denote`
- `denote_Denotes` / `Denotes_denote` — soundness and completeness of `Denotes` w.r.t. `denote`
- `Den` — `Denotes` at some typing proof, for stating what a term denotes without naming one
- `denote_boolConst` / `denote_intConst` / `denote_strConst` / `denote_bitvecConst` —
  denotations of primitive literals
- `constVal` — the value of a literal at a sort, including map and sequence literals
  (`SortDenote` interprets `Map k v` as functions and `Sequence a` as lists); `constVal_isSome`
  (with `constValEntries_isSome` / `constValElems_isSome`) — every well-typed literal has a value
  at its sort; `denoteConst` / `denoteCollection` — the denotation of a literal. Their
  equations and laws are in `LExprDenoteConsts`.
- `ConstrInterpConsistent` — the datatype properties assumed of constructor interpretations:
  disjointness, injectivity and induction (`constr_induction`), with inversion
  derived as `ConstrInterpConsistent.constr_inversion`;
  stated with `constrApp` (a constructor applied to arguments) and `FactoryG.IsDatatypeSort`
  (a sort that a constructor of the factory returns)
- `Interp` / `Satisfiable` / `Valid` / `LogConseq` — semantic notions over consistent interpretations
-/

namespace Lambda

/-! ### Sorts and Type Denotation -/

/-- Substitute all free type variables in a monomorphic type, producing a
ground sort. -/
@[expose] public def LMonoTy.substTyVars (ρ : TyIdentifier → LSort) : LMonoTy → LSort
  | LMonoTy.ftvar name      => ρ name
  | LMonoTy.bitvec n        => .bitvec n
  | LMonoTy.tcons name args => .tcons name (map args)
-- Need to define `map` to avoid well-founded recursion so that this reduces
where
  map : List LMonoTy → List LSort
  | [] => []
  | x :: xs => substTyVars ρ x :: map xs

/-- Substituting any type-variable valuation into the monomorphic type naming a sort gives back that
    sort. -/
public theorem LSort.toMonoTy_substTyVars (ρ : TyIdentifier → LSort) (s : LSort) :
    (s.toMonoTy).substTyVars ρ = s := by
  induction s using LSort.ind with
  | htcons name args ih =>
    simp only [LSort.toMonoTy, LMonoTy.substTyVars, LSort.tcons.injEq, true_and]
    induction args with
    | nil => rfl
    | cons a as iha =>
      simp only [LSort.toMonoTy.map, LMonoTy.substTyVars.map, List.cons.injEq]
      exact ⟨ih a List.mem_cons_self, iha fun x hx => ih x (List.mem_cons_of_mem _ hx)⟩
  | hbitvec n => rfl

/-- Reading every type variable of a type as the sort `t` (`LMonoTy.sortAt`) is substituting the
    valuation sending every type variable to `t`. -/
public theorem LMonoTy.sortAt_eq_substTyVars (t : LSort) :
    LMonoTy.sortAt t = LMonoTy.substTyVars (fun _ => t) := by
  funext τ
  induction τ with
  | ftvar _ | bitvec _ => rfl
  | tcons n args ih =>
    simp only [LMonoTy.sortAt, LMonoTy.substTyVars, LSort.tcons.injEq, true_and]
    induction args with
    | nil => rfl
    | cons a as iha =>
      simp only [LMonoTy.sortAt.map, LMonoTy.substTyVars.map, List.cons.injEq]
      exact ⟨ih a List.mem_cons_self, iha fun x hx => ih x (List.mem_cons_of_mem _ hx)⟩

/-- A sort is determined by its monomorphic type. -/
public theorem LSort.toMonoTy_injective {s t : LSort} (h : s.toMonoTy = t.toMonoTy) : s = t := by
  rw [← LSort.toMonoTy_substTyVars (fun _ => .bool) s, h, LSort.toMonoTy_substTyVars]

/-- Whether a sort is the integer sort. -/
@[expose] public def LSort.isInt : LSort → Bool
  | .tcons "int" [] => true
  | _ => false

/-- Interpretation of type constructors: maps a constructor name and its
sort arguments to a Lean `Type`.

A `TyConstrInterp` is total, so every constructor name is interpreted. Three
kinds of type constructors may be encountered:
1. Defined type constructors (ADTs in the `TypeFactory`): their interpretation
   is constrained by `Factory.ConstrInterpConsistent` together with
   `FactoryG.ConstrWellFormed` (see `Assumptions.lean`).
2. Uninterpreted type constructors: their interpretation is arbitrary; proofs
   must hold for any interpretation.
3. Type constructors not appearing in any Core program: by typing, these never
   appear in proof goals we care about, so their interpretation may be chosen
   arbitrarily (e.g. `Unit`). -/
@[expose] public def TyConstrInterp := String → List LSort → Type

/-- Every type produced by a `TyConstrInterp` is inhabited. This holds for
inductive datatypes defined in Core because `adt_inhab` ensures the existence
of an inhabited constructor. -/
public class TyConstrInterp.AllInhabited (tcInterp : TyConstrInterp) : Type where
  inhabited : ∀ name args, Inhabited (tcInterp name args)

/-- Interpret a sort into a Lean `Type`. Built-in sorts (bool, int, real,
the five string sorts, bitvec, arrow) are mapped to their Lean counterparts (the strings of a
carrier `c`, `LSort.strOf c`, to `Strata.Str.StrOf c`), a `Map k v` to
the functions from `k` to `v` and a `Sequence a` to the lists of `a`; all
others are delegated to `tcInterp`.

`Map` and `Sequence` are built in because they have literals
(`LConst.mapConst`, `LConst.sequenceConst`), which must denote values whatever
`tcInterp` is. Maps are total and extensional, and sequences finite, as in the
SMT-LIB theories of arrays and sequences. So `Map` with two arguments and `Sequence`
with one, like the string sorts' names without arguments, are reserved type-constructor names
for every Lambda language: a client
type constructor registered under one of them has the built-in meaning, whatever
`tcInterp` says.

The `real` sort denotes `Strata.Util.Real`, the real numbers, a complete ordered
field. A rational literal `r` denotes `Real.ofRat r`. -/
@[expose] public def SortDenote (tcInterp : TyConstrInterp) : LSort → Type
  | .tcons "bool" []      => Bool
  | .tcons "int" []       => Int
  | .tcons "real" []      => Strata.Util.Real
  | .tcons "string" []    => Strata.SmtStr
  | .tcons "cpString" []  => Strata.Str.StrOf .codePoints
  | .tcons "u16String" [] => Strata.Str.StrOf .units
  | .tcons "u8String" []  => Strata.Str.StrOf .bytes
  | .tcons "u32String" [] => Strata.Str.StrOf .units32
  | .bitvec n             => BitVec n
  | .tcons "arrow" [a, b] => SortDenote tcInterp a → SortDenote tcInterp b
  | .tcons "Map" [k, v]   => SortDenote tcInterp k → SortDenote tcInterp v
  | .tcons "Sequence" [a] => List (SortDenote tcInterp a)
  | .tcons name args      => tcInterp name args

/-- A string of carrier `c` as a value of the sort of the strings of `c`, which it is by
    definition for each carrier. -/
@[expose] public def SortDenote.ofStrOf (tcInterp : TyConstrInterp) :
    (c : Strata.Str.Carrier) → Strata.Str.StrOf c → SortDenote tcInterp (.strOf c)
  | .smt, x => x
  | .codePoints, x => x
  | .units, x => x
  | .bytes, x => x
  | .units32, x => x

/--
Every sort denotes an inhabited type, given that the type constructor
interpretation produces inhabited types.
-/
@[reducible]
public def SortDenote.inhabited (tcInterp : TyConstrInterp)
    (h : ∀ name args, Inhabited (tcInterp name args))
    (s : LSort) : Inhabited (SortDenote tcInterp s) := by
  induction s using LSort.rec' with
  | htcons name args ih =>
    unfold SortDenote
    split
    · exact ⟨false⟩
    · exact ⟨(0 : Int)⟩
    · exact ⟨(0 : Strata.Util.Real)⟩
    · exact ⟨Strata.SmtStr.empty⟩
    · exact ⟨Strata.Str.StrOf.empty _⟩
    · exact ⟨Strata.Str.StrOf.empty _⟩
    · exact ⟨Strata.Str.StrOf.empty _⟩
    · exact ⟨Strata.Str.StrOf.empty _⟩
    . rename_i n _; exact ⟨(0 : BitVec n)⟩
    · exact ⟨fun _ => (ih _ (by simp_all)).default⟩
    · exact ⟨fun _ => (ih _ (by simp_all)).default⟩
    · exact ⟨[]⟩
    · exact h _ _
  | hbitvec n => exact ⟨(0 : BitVec n)⟩

public instance SortDenote.instInhabited [TyConstrInterp.AllInhabited tcInterp]
    (s : LSort) : Inhabited (SortDenote tcInterp s) :=
  SortDenote.inhabited tcInterp TyConstrInterp.AllInhabited.inhabited s

/-- Type-variable valuation: maps each type variable to a sort. This is a total
function; type variables that do not appear in the term's type may be assigned
any sort (e.g. `int`) since their value will never be used. -/
public abbrev TyVarVal := TyIdentifier → LSort

/-- Two-pass type denotation: substitute type variables, then interpret. -/
public abbrev TyDenote (tcInterp : TyConstrInterp)
    (ρ : TyVarVal) (ty : LMonoTy) : Type :=
  SortDenote tcInterp (LMonoTy.substTyVars ρ ty)

/-! ### Bound Variable Valuation -/

/-- Bound variable valuation: an `HList` of semantic values indexed by the
typing context. -/
public abbrev BVarVal (tcInterp : TyConstrInterp)
    (ρ : TyVarVal) (Δ : List LMonoTy) :=
  HList (TyDenote tcInterp ρ) Δ

/-! ### Interpreting Free Variables and Operators -/

/-- Maps each identifier and sort to a semantic value of that sort.
Used for both operator interpretations (`OpInterp`) and free-variable
valuations (`FreeVarVal`). -/
@[expose, reducible] public def IdentInterp (T : LExprParams)
    (tcInterp : TyConstrInterp) :=
  Identifier T.IDMeta → (s : LSort) → SortDenote tcInterp s

/-- Operator interpretation: gives meaning to each named operation.
Takes the string name (not the full identifier with metadata) so that
the semantics is independent of metadata.
Need because Factory lookup only depends on the name -/
@[expose] public def OpInterp
    (tcInterp : TyConstrInterp) :=
  String → (s : LSort) → SortDenote tcInterp s
/-- Free-variable valuation: maps each free variable to its value. -/
public abbrev FreeVarVal := IdentInterp

/-- How a valuation `V` gives meaning to the locations `L` of an expression: the value of a location
at a sort, from the values of its children, each paired with its sort. -/
public class LocValuation (tcInterp : TyConstrInterp) (L : outParam Type) (V : Type) where
  val : V → L → List (Σ s : LSort, SortDenote tcInterp s) → (s : LSort) → SortDenote tcInterp s

/-- A variable valuation gives each variable its value and ignores the children of a location. -/
public instance LocValuation.ofIdentInterp {I : Type} {tcInterp : TyConstrInterp} :
    LocValuation tcInterp (Identifier I) (Identifier I → (s : LSort) → SortDenote tcInterp s) where
  val fv x _ s := fv x s

/-- The value of a variable is its entry in the valuation, whatever its children. -/
@[simp] public theorem LocValuation.val_identInterp {I : Type} {tcInterp : TyConstrInterp}
    (fv : Identifier I → (s : LSort) → SortDenote tcInterp s) (x : Identifier I)
    (cs : List (Σ s : LSort, SortDenote tcInterp s)) (s : LSort) :
    LocValuation.val fv x cs s = fv x s := rfl

/-- Update an identifier interpretation so that the names in `bindings` map to
the corresponding values from `vals`. Names not in `bindings` keep their
original interpretation. -/
public def IdentInterp.withArgs [DecidableEq T.IDMeta]
    {tcInterp : TyConstrInterp}
    (fvarVal : IdentInterp T tcInterp)
    (bindings : List (Identifier T.IDMeta × LSort))
    (vals : HList (SortDenote tcInterp) (bindings.map Prod.snd))
    : IdentInterp T tcInterp :=
  fun x s =>
  match bindings, vals with
  | [], .nil => fvarVal x s
  | (name, s1) :: rest, .cons v vs =>
    if x = name then
      if hs : s = s1 then hs ▸ v
      else (fvarVal.withArgs rest vs) x s
    else (fvarVal.withArgs rest vs) x s


/-! ### Denotational Semantics -/

/-! ### Constants -/

open Classical in
/-- The map with default value `dv` sending each key of `kvs` to the value of its
first entry with that key. -/
@[expose] public noncomputable def SortDenote.mapOf {tcInterp : TyConstrInterp} {k v : LSort}
    (dv : SortDenote tcInterp v) (kvs : List (SortDenote tcInterp k × SortDenote tcInterp v)) :
    SortDenote tcInterp (.map k v) :=
  fun x => match kvs.find? (fun p => decide (p.1 = x)) with
    | some p => p.2
    | none => dv

/-- The sequence of the values `xs`. -/
@[expose] public def SortDenote.seqOf {tcInterp : TyConstrInterp} {a : LSort}
    (xs : List (SortDenote tcInterp a)) : SortDenote tcInterp (.seq a) :=
  xs

/-- Apply a curried `SortDenote` value of iterated-arrow sort to an `HList`
of argument values. -/
public def SortDenote.applyArgs (tcInterp : TyConstrInterp)
    : {args : List LSort} → {ret : LSort} →
      SortDenote tcInterp (LSort.mkArrow ret args) →
      HList (SortDenote tcInterp) args →
      SortDenote tcInterp ret
  | [], _, f, .nil => f
  | _ :: _, _, f, .cons x xs => applyArgs tcInterp (f x) xs

mutual
/-- The value of constant `c` at sort `s` under the operator interpretation `opInterp`: `none`
unless `c` is well typed (`LConst.wt`) and declares sort `s`. A map literal denotes
`SortDenote.mapOf` of its default and entries, a sequence literal the list of its elements, and a
datatype value the interpretation of its operator applied to the values of its arguments, as the
expression applying that operator to them does. -/
@[expose] public noncomputable def constVal (tcInterp : TyConstrInterp)
    (opInterp : OpInterp tcInterp) (s : LSort) : LConst → Option (SortDenote tcInterp s)
  | .boolConst b =>
    if h : LSort.bool = s then some (h ▸ (show SortDenote tcInterp .bool from b)) else none
  | .intConst i =>
    if h : LSort.int = s then some (h ▸ (show SortDenote tcInterp .int from i)) else none
  | .rationalConst r =>
    if h : LSort.real = s then
      some (h ▸ (show SortDenote tcInterp .real from Strata.Util.Real.ofRat r))
    else none
  | .strConst c x =>
    if h : LSort.strOf c = s then some (h ▸ SortDenote.ofStrOf tcInterp c x) else none
  | .bitvecConst n b =>
    if h : LSort.bitvec n = s then some (h ▸ (show SortDenote tcInterp (.bitvec n) from b))
    else none
  | .mapConst k v d ⟨es⟩ =>
    if h : LSort.map k v = s then
      match constVal tcInterp opInterp v d, constValEntries tcInterp opInterp k v es with
      | some dv, some kvs => some (h ▸ SortDenote.mapOf dv kvs)
      | _, _ => none
    else none
  | .sequenceConst a ⟨es⟩ =>
    if h : LSort.seq a = s then
      (constValElems tcInterp opInterp a es).map (fun xs => h ▸ SortDenote.seqOf xs)
    else none
  | .dataConst n as srt ⟨es⟩ =>
    if h : srt = s ∧ srt.isDataSort = true then
      (constValArgs tcInterp opInterp as es).map
        (fun xs => h.1 ▸ SortDenote.applyArgs tcInterp (opInterp n (LSort.mkArrow srt as)) xs)
    else none
/-- The values of the entries of a map literal at key sort `k` and value sort `v`,
if all of them have one. -/
@[expose] public noncomputable def constValEntries (tcInterp : TyConstrInterp)
    (opInterp : OpInterp tcInterp) (k v : LSort) :
    List (LConst × LConst) → Option (List (SortDenote tcInterp k × SortDenote tcInterp v))
  | [] => some []
  | (a, b) :: r =>
    match constVal tcInterp opInterp k a, constVal tcInterp opInterp v b,
      constValEntries tcInterp opInterp k v r with
    | some x, some y, some r' => some ((x, y) :: r')
    | _, _, _ => none
/-- The values of the elements of a sequence literal at sort `a`, if all of them
have one. -/
@[expose] public noncomputable def constValElems (tcInterp : TyConstrInterp)
    (opInterp : OpInterp tcInterp) (a : LSort) :
    List LConst → Option (List (SortDenote tcInterp a))
  | [] => some []
  | e :: r =>
    match constVal tcInterp opInterp a e, constValElems tcInterp opInterp a r with
    | some x, some r' => some (x :: r')
    | _, _ => none
/-- The values of the arguments of a datatype value at the argument sorts `ss`, if there is one
argument of each sort and all of them have one. -/
@[expose] public noncomputable def constValArgs (tcInterp : TyConstrInterp)
    (opInterp : OpInterp tcInterp) :
    (ss : List LSort) → List LConst → Option (HList (SortDenote tcInterp) ss)
  | [], [] => some .nil
  | s :: ss, e :: r =>
    match constVal tcInterp opInterp s e, constValArgs tcInterp opInterp ss r with
    | some x, some xs => some (.cons x xs)
    | _, _ => none
  | _, _ => none
end

mutual
/-- A well-typed constant has a value at the sort it declares. -/
public theorem constVal_isSome (tcInterp : TyConstrInterp) (opInterp : OpInterp tcInterp) :
    ∀ (c : LConst), c.wt = true → (constVal tcInterp opInterp c.sort c).isSome
  | .boolConst _, _ | .intConst _, _ | .rationalConst _, _ | .strConst _ _, _
  | .bitvecConst _ _, _ => by
    unfold constVal
    split
    · rfl
    · exact absurd rfl ‹_›
  | .mapConst k v d ⟨es⟩, h => by
    simp only [LConst.wt, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hd, hds⟩, hes⟩ := h
    have h1 := constVal_isSome tcInterp opInterp d hd
    rw [hds] at h1
    have h2 := constValEntries_isSome tcInterp opInterp k v es hes
    obtain ⟨dv, hdv⟩ := Option.isSome_iff_exists.mp h1
    obtain ⟨kvs, hkvs⟩ := Option.isSome_iff_exists.mp h2
    unfold constVal
    split
    · simp only [hdv, hkvs]; rfl
    · exact absurd rfl ‹_›
  | .sequenceConst a ⟨es⟩, h => by
    have h2 := constValElems_isSome tcInterp opInterp a es h
    unfold constVal
    split
    · rw [Option.isSome_map]; exact h2
    · exact absurd rfl ‹_›
  | .dataConst n as srt ⟨es⟩, h => by
    simp only [LConst.wt, Bool.and_eq_true] at h
    have h2 := constValArgs_isSome tcInterp opInterp as es h.2
    unfold constVal
    split
    · rw [Option.isSome_map]; exact h2
    · exact absurd (And.intro rfl h.1) ‹_›
/-- The entries of a well-typed map literal have values. -/
public theorem constValEntries_isSome (tcInterp : TyConstrInterp) (opInterp : OpInterp tcInterp)
    (k v : LSort) : ∀ (es : List (LConst × LConst)), LConst.wtEntries k v es = true →
      (constValEntries tcInterp opInterp k v es).isSome
  | [], _ => rfl
  | (a, b) :: r, h => by
    simp only [LConst.wtEntries, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨ha, has⟩, hb⟩, hbs⟩, hr⟩ := h
    have h1 := constVal_isSome tcInterp opInterp a ha
    have h2 := constVal_isSome tcInterp opInterp b hb
    rw [has] at h1; rw [hbs] at h2
    have h3 := constValEntries_isSome tcInterp opInterp k v r hr
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h1
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp h2
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp h3
    simp [constValEntries, hx, hy, hz]
/-- The elements of a well-typed sequence literal have values. -/
public theorem constValElems_isSome (tcInterp : TyConstrInterp) (opInterp : OpInterp tcInterp)
    (s : LSort) : ∀ (es : List LConst), LConst.wtElems s es = true →
      (constValElems tcInterp opInterp s es).isSome
  | [], _ => rfl
  | e :: r, h => by
    simp only [LConst.wtElems, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨he, hes⟩, hr⟩ := h
    have h1 := constVal_isSome tcInterp opInterp e he
    rw [hes] at h1
    have h3 := constValElems_isSome tcInterp opInterp s r hr
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h1
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp h3
    simp [constValElems, hx, hz]
/-- The arguments of a well-typed datatype value have values. -/
public theorem constValArgs_isSome (tcInterp : TyConstrInterp) (opInterp : OpInterp tcInterp) :
    ∀ (ss : List LSort) (es : List LConst), LConst.wtArgs ss es = true →
      (constValArgs tcInterp opInterp ss es).isSome
  | [], [], _ => rfl
  | s :: ss, e :: r, h => by
    simp only [LConst.wtArgs, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨he, hes⟩, hr⟩ := h
    have h1 := constVal_isSome tcInterp opInterp e he
    rw [hes] at h1
    have h3 := constValArgs_isSome tcInterp opInterp ss r hr
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h1
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp h3
    simp [constValArgs, hx, hz]
  | [], _ :: _, h | _ :: _, [], h => by simp [LConst.wtArgs] at h
end

/-- A well-typed constant has the type naming the sort it declares. -/
public theorem LConst.ty_of_wt {c : LConst} (h : c.wt = true) : c.ty = c.sort.toMonoTy := by
  cases c <;> simp_all [LConst.ty, LConst.sort, LSort.toMonoTy, LSort.toMonoTy.map] <;> rfl

/-- A constant that is not well typed has type `bool`. -/
public theorem LConst.ty_of_not_wt {c : LConst} (h : c.wt = false) : c.ty = .bool := by
  cases c <;> simp_all [LConst.ty, LConst.wt]

/-- The value of a collection literal or datatype value at its type: its value at its sort if it
is well typed (`constVal`), and `false` otherwise (its type is then `bool`). -/
@[expose] public noncomputable def denoteCollection (tcInterp : TyConstrInterp)
    (opInterp : OpInterp tcInterp) (vt : TyVarVal) (c : LConst) : TyDenote tcInterp vt c.ty :=
  if h : c.wt = true then
    cast (congrArg (SortDenote tcInterp)
        (by rw [LConst.ty_of_wt h, LSort.toMonoTy_substTyVars])).symm
      ((constVal tcInterp opInterp c.sort c).get (constVal_isSome tcInterp opInterp c h))
  else
    cast (congrArg (SortDenote tcInterp)
        (by rw [LConst.ty_of_not_wt (Bool.eq_false_iff.mpr h)]; rfl)).symm
      (show SortDenote tcInterp .bool from false)

/-- Denote a constant literal. -/
public noncomputable def denoteConst (tcInterp : TyConstrInterp) (opInterp : OpInterp tcInterp)
    (vt : TyVarVal) : (c : LConst) → TyDenote tcInterp vt c.ty
    | .boolConst b     => b
    | .intConst i      => i
    | .rationalConst r => Strata.Util.Real.ofRat r
    | .strConst c s    => SortDenote.ofStrOf tcInterp c s
    | .bitvecConst _ b => b
    | .mapConst k v d es => denoteCollection tcInterp opInterp vt (.mapConst k v d es)
    | .sequenceConst a es => denoteCollection tcInterp opInterp vt (.sequenceConst a es)
    | .dataConst n as s es => denoteCollection tcInterp opInterp vt (.dataConst n as s es)

mutual
/-- The value of a constant depends on the operator interpretation only at the operators of its
datatype values (`LConst.dataOps`). -/
private theorem constVal_congr_opInterp {tcInterp : TyConstrInterp} {op₁ op₂ : OpInterp tcInterp} :
    ∀ (s : LSort) (c : LConst), (∀ p ∈ c.dataOps, op₁ p.1 p.2 = op₂ p.1 p.2) →
      constVal tcInterp op₁ s c = constVal tcInterp op₂ s c
  | _, .boolConst _, _ | _, .intConst _, _ | _, .rationalConst _, _ | _, .strConst _ _, _
  | _, .bitvecConst _ _, _ => by unfold constVal; rfl
  | _, .mapConst k v d ⟨es⟩, h => by
    simp only [LConst.dataOps, List.mem_append] at h
    unfold constVal
    rw [constVal_congr_opInterp v d (fun p hp => h p (.inl hp)),
      constValEntries_congr_opInterp k v es (fun p hp => h p (.inr hp))]
  | _, .sequenceConst a ⟨es⟩, h => by
    unfold constVal
    rw [constValElems_congr_opInterp a es h]
  | _, .dataConst n as srt ⟨es⟩, h => by
    simp only [LConst.dataOps, List.mem_cons] at h
    unfold constVal
    rw [h _ (.inl rfl), constValArgs_congr_opInterp as es (fun p hp => h p (.inr hp))]
/-- `constVal_congr_opInterp` for the entries of a map literal. -/
private theorem constValEntries_congr_opInterp {tcInterp : TyConstrInterp}
    {op₁ op₂ : OpInterp tcInterp} :
    ∀ (k v : LSort) (es : List (LConst × LConst)),
      (∀ p ∈ LConst.dataOpsEntries es, op₁ p.1 p.2 = op₂ p.1 p.2) →
      constValEntries tcInterp op₁ k v es = constValEntries tcInterp op₂ k v es
  | _, _, [], _ => rfl
  | k, v, (a, b) :: r, h => by
    simp only [LConst.dataOpsEntries, List.mem_append] at h
    unfold constValEntries
    rw [constVal_congr_opInterp k a (fun p hp => h p (.inl (.inl hp))),
      constVal_congr_opInterp v b (fun p hp => h p (.inl (.inr hp))),
      constValEntries_congr_opInterp k v r (fun p hp => h p (.inr hp))]
/-- `constVal_congr_opInterp` for the elements of a sequence literal. -/
private theorem constValElems_congr_opInterp {tcInterp : TyConstrInterp}
    {op₁ op₂ : OpInterp tcInterp} :
    ∀ (a : LSort) (es : List LConst), (∀ p ∈ LConst.dataOpsElems es, op₁ p.1 p.2 = op₂ p.1 p.2) →
      constValElems tcInterp op₁ a es = constValElems tcInterp op₂ a es
  | _, [], _ => rfl
  | a, e :: r, h => by
    simp only [LConst.dataOpsElems, List.mem_append] at h
    unfold constValElems
    rw [constVal_congr_opInterp a e (fun p hp => h p (.inl hp)),
      constValElems_congr_opInterp a r (fun p hp => h p (.inr hp))]
/-- `constVal_congr_opInterp` for the arguments of a datatype value. -/
private theorem constValArgs_congr_opInterp {tcInterp : TyConstrInterp}
    {op₁ op₂ : OpInterp tcInterp} :
    ∀ (ss : List LSort) (es : List LConst),
      (∀ p ∈ LConst.dataOpsElems es, op₁ p.1 p.2 = op₂ p.1 p.2) →
      constValArgs tcInterp op₁ ss es = constValArgs tcInterp op₂ ss es
  | [], [], _ | [], _ :: _, _ | _ :: _, [], _ => by unfold constValArgs; rfl
  | s :: ss, e :: r, h => by
    simp only [LConst.dataOpsElems, List.mem_append] at h
    unfold constValArgs
    rw [constVal_congr_opInterp s e (fun p hp => h p (.inl hp)),
      constValArgs_congr_opInterp ss r (fun p hp => h p (.inr hp))]
end

/-- The denotation of a constant depends on the operator interpretation only at the operators of
its datatype values (`LConst.dataOps`). -/
public theorem denoteConst_congr_opInterp (tcInterp : TyConstrInterp) {op₁ op₂ : OpInterp tcInterp}
    (vt : TyVarVal) {c : LConst} (h : ∀ p ∈ c.dataOps, op₁ p.1 p.2 = op₂ p.1 p.2) :
    denoteConst tcInterp op₁ vt c = denoteConst tcInterp op₂ vt c := by
  have hget : ∀ {α : Type} {o o' : Option α} (h : o = o') (p : o.isSome) (p' : o'.isSome),
      o.get p = o'.get p' := by intro _ _ _ h; subst h; intros; rfl
  have hcoll : denoteCollection tcInterp op₁ vt c = denoteCollection tcInterp op₂ vt c := by
    unfold denoteCollection
    split
    · exact congrArg _ (hget (constVal_congr_opInterp _ c h) _ _)
    · rfl
  cases c <;> first | rfl | exact hcoll

/-- Interpret a well-typed annotated `LExpr` into a Lean value.

`opInterp` and `fvarVal` take sorts (ground types) rather than monomorphic
types, making them independent of the type variable valuation `ρ`. This
cleanly separates interpretations (fixed for a theory) from valuations
(vary per context), enabling change-of-valuation theorems.

Noncomputable due to `Classical.propDecidable` in the `eq` and `quant`
cases; used only for reasoning, not computation. -/
public noncomputable def LExpr.denote
    {T : LExprParams} {L I : Type} [LocShape T.mono L I] [LawfulLocShape T.mono L I]
    {V : Type} (tcInterp : TyConstrInterp)
    (opInterp : OpInterp tcInterp)
    [LocValuation tcInterp L V]
    (fvarVal : V)
    (vt : TyVarVal)
    {Δ : List LMonoTy}
    (bvarVal : BVarVal tcInterp vt Δ)
    (e : LExpr T.mono L) (τ : LMonoTy)
    (h : HasTypeA Δ e τ)
    : TyDenote tcInterp vt τ :=
  match e with
  | .const _ c =>
    HasTypeA.const_inv h ▸ denoteConst tcInterp opInterp vt c
  | .op _ o (some ty) =>
    HasTypeA.op_inv h ▸ opInterp o.name (ty.substTyVars vt)
  | .op _ _ none => absurd (HasTypeA_to_typeCheck h) (by simp)
  | .read m l (some ty) =>
    HasTypeA.fvar_inv h ▸ LocValuation.val fvarVal l
      ((LocShape.children (T := T.mono) (I := I) l).attach.map fun (p : {c // c ∈ LocShape.children (T := T.mono) (I := I) l}) =>
        have hc : (typeCheck Δ p.1).isSome = true := HasTypeA.read_children h p.1 p.2
        have hr := LExpr.rank_lt_read m l (some ty) p
        ⟨((typeCheck Δ p.1).get hc).substTyVars vt,
          denote tcInterp opInterp fvarVal vt bvarVal p.1 ((typeCheck Δ p.1).get hc)
            (LExpr.typeCheck_to_HasTypeA (Option.some_get hc).symm)⟩)
      (ty.substTyVars vt)
  | .read _ _ none => absurd (HasTypeA_to_typeCheck h) (by simp)
  | .bvar _ i =>
    bvarVal.get i (HasTypeA.bvar_inv h)
  | .abs _ _ (some aty) body =>
    let ⟨rty, h_eq, h_body⟩ := HasTypeA.abs_inv h
    h_eq ▸ fun (x : TyDenote tcInterp vt aty) =>
      denote tcInterp opInterp fvarVal vt (.cons x bvarVal) body rty h_body
  | .abs _ _ none _ => absurd (HasTypeA_to_typeCheck h) (by simp)
  | .app _ fn arg =>
    let ⟨aty, h_fn, h_arg⟩ := HasTypeA.app_inv h
    (denote tcInterp opInterp fvarVal vt bvarVal fn (.arrow aty τ) h_fn)
      (denote tcInterp opInterp fvarVal vt bvarVal arg aty h_arg)
  | .ite _ c t e =>
    let ⟨h_c, h_t, h_e⟩ := HasTypeA.ite_inv h
    let cond : Bool := denote tcInterp opInterp fvarVal vt bvarVal c .bool h_c
    if cond
    then denote tcInterp opInterp fvarVal vt bvarVal t τ h_t
    else denote tcInterp opInterp fvarVal vt bvarVal e τ h_e
  | .eq _ e1 e2 =>
    let ⟨ty', h_bool, h_1, h_2⟩ := HasTypeA.eq_inv h
    let v1 := denote tcInterp opInterp fvarVal vt bvarVal e1 ty' h_1
    let v2 := denote tcInterp opInterp fvarVal vt bvarVal e2 ty' h_2
    h_bool ▸ (Classical.propDecidable (v1 = v2) |>.decide)
  | .quant _ k _ (some qty) tr body =>
    let ⟨_τ_tr, h_bool, _h_tr, h_body⟩ := HasTypeA.quant_inv h
    let pred := fun x : TyDenote tcInterp vt qty =>
      (denote tcInterp opInterp fvarVal vt (.cons x bvarVal) body .bool h_body : Bool) = true
    h_bool ▸ (Classical.propDecidable
      (match k with | .all => ∀ x, pred x | .exist => ∃ x, pred x)
      |>.decide)
  | .quant _ _ _ none _ _ =>
    absurd (HasTypeA_to_typeCheck h) (by simp)
termination_by e.rank
decreasing_by all_goals (simp only [LExpr.rank] at *; omega)

/-! ### Relational Denotational Semantics

An inductive predicate relating well-typed expressions to their semantic values.
Unlike the functional `denote`, this avoids typecasts (`▸`) and
`Classical.propDecidable` — each constructor directly fixes the result type,
and `eq`/`quant` state their conditions propositionally. -/

/-- `Denotes tcInterp opInterp fvarVal vt bvarVal e τ h v` holds when the
well-typed expression `e` (of type `τ` in context `Δ`) denotes the value `v`. -/
inductive Denotes
    {T : LExprParams} {L I : Type} [LocShape T.mono L I] [LawfulLocShape T.mono L I]
    {V : Type} (tcInterp : TyConstrInterp)
    (opInterp : OpInterp tcInterp)
    [LocValuation tcInterp L V]
    (fvarVal : V)
    (vt : TyVarVal)
    : {Δ : List LMonoTy} → (bvarVal : BVarVal tcInterp vt Δ) →
      (e : LExpr T.mono L) → (τ : LMonoTy) → LExpr.HasTypeA Δ e τ →
      TyDenote tcInterp vt τ → Prop where
  | const : ∀ {Δ} (bvarVal : BVarVal tcInterp vt Δ) {m c h},
      Denotes tcInterp opInterp fvarVal vt bvarVal (.const m c) c.ty h (denoteConst tcInterp opInterp vt c)
  | op : ∀ {Δ} (bvarVal : BVarVal tcInterp vt Δ) {m o ty h},
      Denotes tcInterp opInterp fvarVal vt bvarVal (.op m o (some ty)) ty h (opInterp o.name (ty.substTyVars vt))
  | read : ∀ {Δ} (bvarVal : BVarVal tcInterp vt Δ) {m l ty h}
      {τs : ∀ c, c ∈ LocShape.children (T := T.mono) (I := I) l → LMonoTy}
      {hs : ∀ c hc, LExpr.HasTypeA Δ c (τs c hc)}
      {vs : ∀ c hc, TyDenote tcInterp vt (τs c hc)},
      (∀ c hc, Denotes tcInterp opInterp fvarVal vt bvarVal c (τs c hc) (hs c hc) (vs c hc)) →
      Denotes tcInterp opInterp fvarVal vt bvarVal (.read m l (some ty)) ty h
        (LocValuation.val fvarVal l
          ((LocShape.children (T := T.mono) (I := I) l).attach.map
            fun (p : {c // c ∈ LocShape.children (T := T.mono) (I := I) l}) =>
              (⟨(τs p.1 p.2).substTyVars vt, vs p.1 p.2⟩ : Σ s : LSort, SortDenote tcInterp s))
          (ty.substTyVars vt))
  | bvar : ∀ {Δ} (bvarVal : BVarVal tcInterp vt Δ) {m i τ} {h_lookup : Δ[i]? = some τ} {h},
      Denotes tcInterp opInterp fvarVal vt bvarVal (.bvar m i) τ h (bvarVal.get i h_lookup)
  | abs : ∀ {Δ} (bvarVal : BVarVal tcInterp vt Δ) {m name aty rty body h_body h}
      {f : TyDenote tcInterp vt aty → TyDenote tcInterp vt rty},
      (∀ x, Denotes tcInterp opInterp fvarVal vt (.cons x bvarVal) body rty h_body (f x)) →
      Denotes tcInterp opInterp fvarVal vt bvarVal (.abs m name (some aty) body) (.arrow aty rty) h f
  | app : ∀ {Δ} (bvarVal : BVarVal tcInterp vt Δ) {m fn arg aty τ h_fn h_arg h}
      {vf : TyDenote tcInterp vt (.arrow aty τ)} {va},
      Denotes tcInterp opInterp fvarVal vt bvarVal fn (.arrow aty τ) h_fn vf →
      Denotes tcInterp opInterp fvarVal vt bvarVal arg aty h_arg va →
      Denotes tcInterp opInterp fvarVal vt bvarVal (.app m fn arg) τ h (vf va)
  | ite_true : ∀ {Δ} (bvarVal : BVarVal tcInterp vt Δ) {m c t e τ h_c h_t h} {v : TyDenote tcInterp vt τ},
      Denotes tcInterp opInterp fvarVal vt bvarVal c .bool h_c true →
      Denotes tcInterp opInterp fvarVal vt bvarVal t τ h_t v →
      Denotes tcInterp opInterp fvarVal vt bvarVal (.ite m c t e) τ h v
  | ite_false : ∀ {Δ} (bvarVal : BVarVal tcInterp vt Δ) {m c t e τ h_c h_e h} {v : TyDenote tcInterp vt τ},
      Denotes tcInterp opInterp fvarVal vt bvarVal c .bool h_c false →
      Denotes tcInterp opInterp fvarVal vt bvarVal e τ h_e v →
      Denotes tcInterp opInterp fvarVal vt bvarVal (.ite m c t e) τ h v
  | eq_true : ∀ {Δ} (bvarVal : BVarVal tcInterp vt Δ) {m e1 e2 τ' h1 h2 h}
      {v : TyDenote tcInterp vt τ'},
      Denotes tcInterp opInterp fvarVal vt bvarVal e1 τ' h1 v →
      Denotes tcInterp opInterp fvarVal vt bvarVal e2 τ' h2 v →
      Denotes tcInterp opInterp fvarVal vt bvarVal (.eq m e1 e2) .bool h true
  | eq_false : ∀ {Δ} (bvarVal : BVarVal tcInterp vt Δ) {m e1 e2 τ' h1 h2 h}
      {v1 v2 : TyDenote tcInterp vt τ'},
      Denotes tcInterp opInterp fvarVal vt bvarVal e1 τ' h1 v1 →
      Denotes tcInterp opInterp fvarVal vt bvarVal e2 τ' h2 v2 →
      v1 ≠ v2 →
      Denotes tcInterp opInterp fvarVal vt bvarVal (.eq m e1 e2) .bool h false
  | quant_all_true : ∀ {Δ} (bvarVal : BVarVal tcInterp vt Δ)
      {m name qty tr body h_body h},
      (∀ x : TyDenote tcInterp vt qty,
        Denotes tcInterp opInterp fvarVal vt (.cons x bvarVal) body .bool h_body true) →
      Denotes tcInterp opInterp fvarVal vt bvarVal (.quant m .all name (some qty) tr body) .bool h true
  | quant_all_false : ∀ {Δ} (bvarVal : BVarVal tcInterp vt Δ)
      {m name qty tr body h_body h},
      (w : TyDenote tcInterp vt qty) →
      Denotes tcInterp opInterp fvarVal vt (.cons w bvarVal) body .bool h_body false →
      Denotes tcInterp opInterp fvarVal vt bvarVal (.quant m .all name (some qty) tr body) .bool h false
  | quant_exist_true : ∀ {Δ} (bvarVal : BVarVal tcInterp vt Δ)
      {m name qty tr body h_body h},
      (w : TyDenote tcInterp vt qty) →
      Denotes tcInterp opInterp fvarVal vt (.cons w bvarVal) body .bool h_body true →
      Denotes tcInterp opInterp fvarVal vt bvarVal (.quant m .exist name (some qty) tr body) .bool h true
  | quant_exist_false : ∀ {Δ} (bvarVal : BVarVal tcInterp vt Δ)
      {m name qty tr body h_body h},
      (∀ x : TyDenote tcInterp vt qty,
        Denotes tcInterp opInterp fvarVal vt (.cons x bvarVal) body .bool h_body false) →
      Denotes tcInterp opInterp fvarVal vt bvarVal (.quant m .exist name (some qty) tr body) .bool h false

/-- A variable has no children, so it denotes its value at the sort of its annotation. -/
theorem Denotes.read_var {T : LExprParams} {tcInterp : TyConstrInterp}
    {opInterp : OpInterp tcInterp} {fvarVal : FreeVarVal T tcInterp} {vt : TyVarVal}
    {Δ : List LMonoTy} (bvarVal : BVarVal tcInterp vt Δ) {m : T.Metadata} {x : T.Identifier}
    {ty : LMonoTy} {h : @LExpr.HasTypeA T (Identifier T.IDMeta) T.IDMeta _ _ Δ (.read m x (some ty)) ty} :
    Denotes tcInterp opInterp fvarVal vt bvarVal (.read m x (some ty) : LExprM T) ty h
      (fvarVal x (ty.substTyVars vt)) :=
  Denotes.read bvarVal (τs := fun _ hc => absurd hc (by simp)) (hs := fun _ hc => absurd hc (by simp))
    (vs := fun _ hc => absurd hc (by simp)) (fun _ hc => absurd hc (by simp))

/-! ### Equivalence between functional and relational semantics -/

theorem denote_Denotes
    {T : LExprParams} {L I : Type} [LocShape T.mono L I] [LawfulLocShape T.mono L I] {V : Type}
    (tcInterp : TyConstrInterp)
    (opInterp : OpInterp tcInterp)
    [LocValuation tcInterp L V] (fvarVal : V)
    (vt : TyVarVal)
    {Δ : List LMonoTy}
    (bvarVal : BVarVal tcInterp vt Δ)
    (e : LExpr T.mono L) (τ : LMonoTy)
    (h : LExpr.HasTypeA Δ e τ)
    : Denotes tcInterp opInterp fvarVal vt bvarVal e τ h
        (LExpr.denote tcInterp opInterp fvarVal vt bvarVal e τ h) := by
  match e with
  | .const _ c =>
    have heq := HasTypeA.const_inv h
    subst heq; unfold LExpr.denote; exact .const bvarVal
  | .op _ _ (some ty) =>
    have heq := HasTypeA.op_inv h
    subst heq; unfold LExpr.denote; exact .op bvarVal
  | .op _ _ none => exact absurd (LExpr.HasTypeA_to_typeCheck h) (by simp)
  | .read m l (some ty) =>
    have heq := HasTypeA.fvar_inv h
    subst heq
    unfold LExpr.denote
    exact .read bvarVal
      (τs := fun c hc => (LExpr.typeCheck Δ c).get (HasTypeA.read_children h c hc))
      (hs := fun c hc => LExpr.typeCheck_to_HasTypeA (Option.some_get (HasTypeA.read_children h c hc)).symm)
      (vs := fun c hc => LExpr.denote tcInterp opInterp fvarVal vt bvarVal c
        ((LExpr.typeCheck Δ c).get (HasTypeA.read_children h c hc))
        (LExpr.typeCheck_to_HasTypeA (Option.some_get (HasTypeA.read_children h c hc)).symm))
      (fun c hc =>
        have _hr := LExpr.rank_lt_read m l (some τ) ⟨c, hc⟩
        denote_Denotes tcInterp opInterp fvarVal vt bvarVal c _ _)
  | .read _ _ none => exact absurd (LExpr.HasTypeA_to_typeCheck h) (by simp)
  | .bvar _ i =>
    unfold LExpr.denote; exact .bvar bvarVal
  | .abs _ _ (some aty) body =>
    let ⟨rty, h_eq, h_body⟩ := HasTypeA.abs_inv h
    subst h_eq
    unfold LExpr.denote
    split
    rename_i x rty' h_eq' h_body' heq
    cases h_eq'
    exact .abs bvarVal fun x => denote_Denotes tcInterp opInterp fvarVal vt (.cons x bvarVal) body _ h_body'
  | .abs _ _ none _ => exact absurd (LExpr.HasTypeA_to_typeCheck h) (by simp)
  | .app _ fn arg =>
    let ⟨aty, h_fn, h_arg⟩ := HasTypeA.app_inv h
    unfold LExpr.denote
    split
    rename_i x aty' h_fn' h_arg' heq
    exact .app bvarVal
      (denote_Denotes tcInterp opInterp fvarVal vt bvarVal fn _ h_fn')
      (denote_Denotes tcInterp opInterp fvarVal vt bvarVal arg _ h_arg')
  | .ite _ c t e' =>
    let ⟨h_c, h_t, h_e⟩ := HasTypeA.ite_inv h
    unfold LExpr.denote
    split
    rename_i _ h_c' h_t' h_e'
    dsimp only
    split
    · rename_i htrue
      exact .ite_true bvarVal
        (htrue ▸ denote_Denotes tcInterp opInterp fvarVal vt bvarVal c _ h_c')
        (denote_Denotes tcInterp opInterp fvarVal vt bvarVal t _ h_t')
    · rename_i hntrue
      have hf : LExpr.denote tcInterp opInterp fvarVal vt bvarVal _ _ h_c' = false :=
        Bool.eq_false_iff.mpr hntrue
      exact .ite_false bvarVal
        (hf ▸ denote_Denotes tcInterp opInterp fvarVal vt bvarVal c _ h_c')
        (denote_Denotes tcInterp opInterp fvarVal vt bvarVal e' _ h_e')
  | .eq _ e1 e2 =>
    let ⟨ty', h_bool, h_1, h_2⟩ := HasTypeA.eq_inv h
    subst h_bool
    unfold LExpr.denote
    split
    rename_i x ty'' h_bool' h_1' h_2' heq
    by_cases hv : LExpr.denote tcInterp opInterp fvarVal vt bvarVal e1 ty'' h_1' =
                  LExpr.denote tcInterp opInterp fvarVal vt bvarVal e2 ty'' h_2'
    · simp only [hv, decide_true]
      exact .eq_true bvarVal
        (denote_Denotes tcInterp opInterp fvarVal vt bvarVal e1 _ h_1')
        (hv ▸ denote_Denotes tcInterp opInterp fvarVal vt bvarVal e2 _ h_2')
    · simp only [hv, decide_false]
      exact .eq_false bvarVal
        (denote_Denotes tcInterp opInterp fvarVal vt bvarVal e1 _ h_1')
        (denote_Denotes tcInterp opInterp fvarVal vt bvarVal e2 _ h_2')
        hv
  | .quant _ .all _ (some qty) tr body =>
    let ⟨τ_tr, h_bool, h_tr, h_body⟩ := HasTypeA.quant_inv h
    subst h_bool
    unfold LExpr.denote
    split
    rename_i x τ_tr' h_bool' h_tr' h_body' heq
    by_cases hv : ∀ x : TyDenote tcInterp vt qty,
      (LExpr.denote tcInterp opInterp fvarVal vt (.cons x bvarVal) body .bool h_body' : Bool) = true
    · dsimp only
      rw [@decide_eq_true _ (Classical.propDecidable _) hv]
      exact .quant_all_true bvarVal fun x =>
        hv x ▸ denote_Denotes tcInterp opInterp fvarVal vt (.cons x bvarVal) body _ h_body'
    · simp only [hv, decide_false]
      have ⟨w, hw⟩ := Classical.not_forall.mp hv
      have hwf : (LExpr.denote tcInterp opInterp fvarVal vt (.cons w bvarVal) body .bool h_body' : Bool) = false :=
        Bool.eq_false_iff.mpr hw
      exact .quant_all_false bvarVal w
        (hwf ▸ denote_Denotes tcInterp opInterp fvarVal vt (.cons w bvarVal) body _ h_body')
  | .quant _ .exist _ (some qty) tr body =>
    let ⟨τ_tr, h_bool, h_tr, h_body⟩ := HasTypeA.quant_inv h
    subst h_bool
    unfold LExpr.denote
    split
    rename_i x τ_tr' h_bool' h_tr' h_body' heq
    by_cases hv : ∃ x : TyDenote tcInterp vt qty,
      (LExpr.denote tcInterp opInterp fvarVal vt (.cons x bvarVal) body .bool h_body' : Bool) = true
    · simp only [hv, decide_true]
      have ⟨w, hw⟩ := hv
      exact .quant_exist_true bvarVal w
        (hw ▸ denote_Denotes tcInterp opInterp fvarVal vt (.cons w bvarVal) body _ h_body')
    · simp only [hv, decide_false]
      exact .quant_exist_false bvarVal fun x =>
        let hf : (LExpr.denote tcInterp opInterp fvarVal vt (.cons x bvarVal) body .bool h_body' : Bool) = false :=
          Bool.eq_false_iff.mpr (fun hp => hv ⟨x, hp⟩)
        hf ▸ denote_Denotes tcInterp opInterp fvarVal vt (.cons x bvarVal) body _ h_body'
  | .quant _ _ _ none _ _ =>
    exact absurd (LExpr.HasTypeA_to_typeCheck h) (by simp)
termination_by e.rank
decreasing_by all_goals (first | (simp only [LExpr.rank] at *; omega) | omega)

/-- Sorted values of equal types with heterogeneously equal values are equal. -/
theorem sigma_sort_eq_of_ty {tcInterp : TyConstrInterp} {vt : TyVarVal} {τ₁ τ₂ : LMonoTy}
    {v₁ : TyDenote tcInterp vt τ₁} {v₂ : TyDenote tcInterp vt τ₂} (hτ : τ₁ = τ₂) (hv : HEq v₁ v₂) :
    (⟨τ₁.substTyVars vt, v₁⟩ : Σ s : LSort, SortDenote tcInterp s) = ⟨τ₂.substTyVars vt, v₂⟩ := by
  subst hτ; cases hv; rfl

/-- The denotation of an expression does not depend on the proof that it has a type. -/
theorem denote_heq_of_ty
    {T : LExprParams} {L I : Type} [LocShape T.mono L I] [LawfulLocShape T.mono L I] {V : Type}
    {tcInterp : TyConstrInterp} {opInterp : OpInterp tcInterp}
    [LocValuation tcInterp L V] {fvarVal : V} {vt : TyVarVal} {Δ : List LMonoTy}
    {bvarVal : BVarVal tcInterp vt Δ} {e : LExpr T.mono L} {τ₁ τ₂ : LMonoTy}
    (hτ : τ₁ = τ₂) (h₁ : LExpr.HasTypeA Δ e τ₁) (h₂ : LExpr.HasTypeA Δ e τ₂) :
    HEq (LExpr.denote tcInterp opInterp fvarVal vt bvarVal e τ₁ h₁)
      (LExpr.denote tcInterp opInterp fvarVal vt bvarVal e τ₂ h₂) := by
  subst hτ; rfl

theorem Denotes_denote
    {T : LExprParams} {L I : Type} [LocShape T.mono L I] [LawfulLocShape T.mono L I] {V : Type}
    {tcInterp : TyConstrInterp}
    {opInterp : OpInterp tcInterp}
    [LocValuation tcInterp L V] {fvarVal : V}
    {vt : TyVarVal}
    {Δ : List LMonoTy}
    {bvarVal : BVarVal tcInterp vt Δ}
    {e : LExpr T.mono L} {τ : LMonoTy}
    {h : LExpr.HasTypeA Δ e τ}
    {v : TyDenote tcInterp vt τ}
    (hd : Denotes tcInterp opInterp fvarVal vt bvarVal e τ h v)
    : v = LExpr.denote tcInterp opInterp fvarVal vt bvarVal e τ h := by
  induction hd with
  | const => unfold LExpr.denote; simp
  | op => unfold LExpr.denote; simp
  | read _ hch ih =>
    rename_i m l ty h τs hs vs
    unfold LExpr.denote
    refine congrArg (fun xs => LocValuation.val fvarVal l xs (ty.substTyVars vt)) ?_
    apply List.map_congr_left
    intro p _
    have hc := HasTypeA.read_children h p.1 p.2
    have h2 := LExpr.typeCheck_to_HasTypeA (Option.some_get hc).symm
    apply sigma_sort_eq_of_ty (HasTypeA_unique (hs p.1 p.2) h2)
    rw [ih p.1 p.2]
    exact denote_heq_of_ty (HasTypeA_unique (hs p.1 p.2) h2) _ _
  | bvar => unfold LExpr.denote; simp
  | abs _ hbody ih =>
    unfold LExpr.denote
    split; rename_i rty h_eq h_body heq
    cases h_eq; funext x; exact ih x
  | app _ hf ha ihf iha =>
    rename_i fn arg tya tyb htyfn htyarg htyapp vf va
    unfold LExpr.denote
    split; rename_i aty h_fn h_arg heq
    obtain rfl := HasTypeA_unique htyarg h_arg
    rw [ihf, iha]
  | ite_true _ hc ht ihc iht =>
    unfold LExpr.denote
    split; rename_i _ h_c h_t h_e
    dsimp only
    split
    · exact iht
    · rename_i hntrue
      have : LExpr.denote tcInterp opInterp fvarVal vt _ _ _ h_c = true := ihc.symm
      contradiction
  | ite_false _ hc he ihc ihe =>
    unfold LExpr.denote
    split; rename_i _ h_c h_t h_e
    dsimp only
    split
    · rename_i htrue
      have : LExpr.denote tcInterp opInterp fvarVal vt _ _ _ h_c = false := ihc.symm
      simp_all
    · exact ihe
  | eq_true _ h1 h2 ih1 ih2 =>
    rename_i bvarVal  _ _ _ _ htye1 htye2 _ _
    unfold LExpr.denote
    split
    rename_i x ty' h_bool h_1 h_2 heq
    have := HasTypeA_unique htye1 h_1
    subst_vars
    exact Eq.symm (@decide_eq_true _ (Classical.propDecidable _) ih2)
  | eq_false _ h1 h2 hne ih1 ih2 =>
    rename_i bvarVal  _ _ _ _ htye1 htye2 _ _ _
    unfold LExpr.denote
    split
    rename_i x ty' h_bool h_1 h_2 heq
    have := HasTypeA_unique htye1 h_1
    subst_vars
    exact Eq.symm (@decide_eq_false _ (Classical.propDecidable _) hne)
  | quant_all_true _ hall ih =>
    unfold LExpr.denote
    split; rename_i x τ_tr h_bool h_tr h_body heq
    exact Eq.symm (@decide_eq_true _ (Classical.propDecidable _) fun x => (ih x).symm)
  | quant_all_false _ w hbody ih =>
    unfold LExpr.denote
    split; rename_i x τ_tr h_bool h_tr h_body heq
    apply Eq.symm
    apply decide_eq_false_iff_not.mpr
    intro hall; have := (hall w).symm.trans ih.symm; contradiction
  | quant_exist_true _ w hbody ih =>
    unfold LExpr.denote
    split; rename_i x τ_tr h_bool h_tr h_body heq
    have hexists : ∃ x, LExpr.denote tcInterp opInterp fvarVal vt (.cons x _) _ .bool h_body = true :=
      ⟨w, ih.symm⟩
    exact Eq.symm (@decide_eq_true _ (Classical.propDecidable _) hexists)
  | quant_exist_false _ hall ih =>
    unfold LExpr.denote
    split; rename_i x τ_tr h_bool h_tr h_body heq
    apply Eq.symm
    apply decide_eq_false_iff_not.mpr
    intro ⟨w, hw⟩; have := hw.symm.trans (ih w).symm; contradiction

/-- `e` has type `τ` under `Δ` and denotes `x` at the valuation `bvarVal`: `Denotes` holds at
some typing proof. Every typing proof gives the same value (`Den.denote_eq`). -/
def Den {T : LExprParams} (tcInterp : TyConstrInterp) (opInterp : OpInterp tcInterp)
    (fvarVal : FreeVarVal T tcInterp) (vt : TyVarVal) {Δ : List LMonoTy}
    (bvarVal : BVarVal tcInterp vt Δ) (e : LExprM T) (τ : LMonoTy)
    (x : TyDenote tcInterp vt τ) : Prop :=
  ∃ h, Denotes tcInterp opInterp fvarVal vt bvarVal e τ h x

/-! ### Unfolding lemmas for `denote`

These lemmas expose the structure of `denote` for each expression form,
proved via `Denotes` to avoid dependent-type casts from the `_inv` lemmas. -/

/-- Unfolding lemma for `denote` of a constant. -/
public theorem denote_const
    {T : LExprParams} {L I : Type} [LocShape T.mono L I] [LawfulLocShape T.mono L I] {V : Type}
    (tcInterp : TyConstrInterp)
    (opInterp : OpInterp tcInterp)
    [LocValuation tcInterp L V] (fvarVal : V)
    (vt : TyVarVal)
    {m : T.mono.base.Metadata} {c : LConst} {τ : LMonoTy} {Δ : List LMonoTy}
    (bvarVal : BVarVal tcInterp vt Δ)
    (h : @LExpr.HasTypeA T L I _ _ Δ (.const m c) τ)
    : LExpr.denote tcInterp opInterp fvarVal vt bvarVal (.const m c) τ h =
      HasTypeA.const_inv h ▸ denoteConst tcInterp opInterp vt c := by rw [LExpr.denote]

public theorem denote_intConst
    {T : LExprParams} {L I : Type} [LocShape T.mono L I] [LawfulLocShape T.mono L I] {V : Type}
    (tcInterp : TyConstrInterp)
    (opInterp : OpInterp tcInterp)
    [LocValuation tcInterp L V] (fvarVal : V)
    (vt : TyVarVal)
    {m : T.mono.base.Metadata} {i : Int} {Δ : List LMonoTy}
    (bvarVal : BVarVal tcInterp vt Δ)
    (h : @LExpr.HasTypeA T L I _ _ Δ (.const m (.intConst i)) (.tcons "int" []))
    : LExpr.denote tcInterp opInterp fvarVal vt bvarVal (.const m (.intConst i)) (.tcons "int" []) h = i := by
  rw [denote_const]; rfl

public theorem denote_boolConst
    {T : LExprParams} {L I : Type} [LocShape T.mono L I] [LawfulLocShape T.mono L I] {V : Type}
    (tcInterp : TyConstrInterp)
    (opInterp : OpInterp tcInterp)
    [LocValuation tcInterp L V] (fvarVal : V)
    (vt : TyVarVal)
    {m : T.mono.base.Metadata} {b : Bool} {Δ : List LMonoTy}
    (bvarVal : BVarVal tcInterp vt Δ)
    (h : @LExpr.HasTypeA T L I _ _ Δ (.const m (.boolConst b)) (.tcons "bool" []))
    : LExpr.denote tcInterp opInterp fvarVal vt bvarVal (.const m (.boolConst b)) (.tcons "bool" []) h = b := by
  rw [denote_const]; rfl

/-- A string literal denotes to its string value. -/
public theorem denote_strConst
    {T : LExprParams} {L I : Type} [LocShape T.mono L I] [LawfulLocShape T.mono L I] {V : Type}
    (tcInterp : TyConstrInterp)
    (opInterp : OpInterp tcInterp)
    [LocValuation tcInterp L V] (fvarVal : V)
    (vt : TyVarVal)
    {m : T.Metadata} {s : Strata.SmtStr} {Δ : List LMonoTy}
    (bvarVal : BVarVal tcInterp vt Δ)
    (h : @LExpr.HasTypeA T L I _ _ Δ (.const m (.strConst .smt s)) .string) :
    LExpr.denote tcInterp opInterp fvarVal vt bvarVal
      (.const m (.strConst .smt s)) .string h = s := by
  rw [denote_const]; rfl

/-- A string literal of carrier `c` denotes its string, as a value of the sort `LSort.strOf c`. -/
public theorem denote_strConstOf
    {T : LExprParams} {L I : Type} [LocShape T.mono L I] [LawfulLocShape T.mono L I] {V : Type}
    (tcInterp : TyConstrInterp)
    (opInterp : OpInterp tcInterp)
    [LocValuation tcInterp L V] (fvarVal : V)
    (vt : TyVarVal)
    {m : T.Metadata} {c : Strata.Str.Carrier} {s : Strata.Str.StrOf c} {Δ : List LMonoTy}
    (bvarVal : BVarVal tcInterp vt Δ)
    (h : @LExpr.HasTypeA T L I _ _ Δ (.const m (.strConst c s)) (.strOf c)) :
    LExpr.denote tcInterp opInterp fvarVal vt bvarVal
      (.const m (.strConst c s)) (.strOf c) h = SortDenote.ofStrOf tcInterp c s := by
  rw [denote_const]; rfl

/-- A bitvector literal denotes to its bitvector value. -/
public theorem denote_bitvecConst
    {T : LExprParams} {L I : Type} [LocShape T.mono L I] [LawfulLocShape T.mono L I] {V : Type}
    (tcInterp : TyConstrInterp)
    (opInterp : OpInterp tcInterp)
    [LocValuation tcInterp L V] (fvarVal : V)
    (vt : TyVarVal)
    {m : T.Metadata} {n : Nat} {b : BitVec n} {Δ : List LMonoTy}
    (bvarVal : BVarVal tcInterp vt Δ)
    (h : @LExpr.HasTypeA T L I _ _ Δ (.const m (.bitvecConst n b)) (.bitvec n)) :
    LExpr.denote tcInterp opInterp fvarVal vt bvarVal
      (.const m (.bitvecConst n b)) (.bitvec n) h = b := by
  rw [denote_const]; rfl

/-- Unfolding lemma for `denote` of an operator. -/
public theorem denote_op
    {T : LExprParams} {L I : Type} [LocShape T.mono L I] [LawfulLocShape T.mono L I] {V : Type}
    (tcInterp : TyConstrInterp)
    (opInterp : OpInterp tcInterp)
    [LocValuation tcInterp L V] (fvarVal : V)
    (vt : TyVarVal)
    {m : T.mono.base.Metadata} {o : T.Identifier} {ty : LMonoTy} {τ : LMonoTy} {Δ : List LMonoTy}
    (bvarVal : BVarVal tcInterp vt Δ)
    (h : @LExpr.HasTypeA T L I _ _ Δ (.op m o (some ty)) τ)
    : LExpr.denote tcInterp opInterp fvarVal vt bvarVal (.op m o (some ty)) τ h =
      HasTypeA.op_inv h ▸ opInterp o.name (ty.substTyVars vt) := by rw [LExpr.denote]

/-- Unfolding lemma for `denote` of a free variable. -/
public theorem denote_fvar
    {T : LExprParams}
    (tcInterp : TyConstrInterp)
    (opInterp : OpInterp tcInterp)
    (fvarVal : FreeVarVal T tcInterp)
    (vt : TyVarVal)
    {m : T.mono.base.Metadata} {name : T.Identifier} {ty : LMonoTy} {τ : LMonoTy} {Δ : List LMonoTy}
    (bvarVal : BVarVal tcInterp vt Δ)
    (h : LExpr.HasTypeA Δ (.read m name (some ty)) τ)
    : LExpr.denote tcInterp opInterp fvarVal vt bvarVal (.read m name (some ty)) τ h =
      HasTypeA.fvar_inv h ▸ fvarVal name (ty.substTyVars vt) := by rw [LExpr.denote]; rfl

/-- Unfolding lemma for `denote` of a bound variable. -/
public theorem denote_bvar
    {T : LExprParams} {L I : Type} [LocShape T.mono L I] [LawfulLocShape T.mono L I] {V : Type}
    (tcInterp : TyConstrInterp)
    (opInterp : OpInterp tcInterp)
    [LocValuation tcInterp L V] (fvarVal : V)
    (vt : TyVarVal)
    {m : T.mono.base.Metadata} {i : Nat} {τ : LMonoTy} {Δ : List LMonoTy}
    (bvarVal : BVarVal tcInterp vt Δ)
    (h : @LExpr.HasTypeA T L I _ _ Δ (.bvar m i) τ)
    : LExpr.denote tcInterp opInterp fvarVal vt bvarVal (.bvar m i) τ h =
      bvarVal.get i (HasTypeA.bvar_inv h) := by rw [LExpr.denote]

/-- Unfolding lemma for `denote` of an application. -/
public theorem denote_app
    {T : LExprParams} {L I : Type} [LocShape T.mono L I] [LawfulLocShape T.mono L I] {V : Type}
    {tcInterp : TyConstrInterp}
    {opInterp : OpInterp tcInterp}
    [LocValuation tcInterp L V] {fvarVal : V}
    {vt : TyVarVal}
    {m : T.Metadata} {fn arg : LExpr T.mono L} {aty τ : LMonoTy} {Δ : List LMonoTy}
    (bvarVal : BVarVal tcInterp vt Δ)
    (h_fn : LExpr.HasTypeA Δ fn (.arrow aty τ))
    (h_arg : LExpr.HasTypeA Δ arg aty)
    (h_app : LExpr.HasTypeA Δ (.app m fn arg) τ)
    : LExpr.denote tcInterp opInterp fvarVal vt bvarVal (.app m fn arg) τ h_app =
      (LExpr.denote tcInterp opInterp fvarVal vt bvarVal fn (.arrow aty τ) h_fn)
        (LExpr.denote tcInterp opInterp fvarVal vt bvarVal arg aty h_arg) := by
  have hd_fn := denote_Denotes tcInterp opInterp fvarVal vt bvarVal fn (.arrow aty τ) h_fn
  have hd_arg := denote_Denotes tcInterp opInterp fvarVal vt bvarVal arg aty h_arg
  have hd_app := Denotes.app bvarVal (h := h_app) hd_fn hd_arg
  exact (Denotes_denote hd_app).symm

/-- Unfolding lemma for `denote` of an abstraction. -/
public theorem denote_abs
    {T : LExprParams} {L I : Type} [LocShape T.mono L I] [LawfulLocShape T.mono L I] {V : Type}
    {tcInterp : TyConstrInterp}
    {opInterp : OpInterp tcInterp}
    [LocValuation tcInterp L V] {fvarVal : V}
    {vt : TyVarVal}
    {m : T.Metadata} {name : String} {body : LExpr T.mono L} {aty rty : LMonoTy} {Δ : List LMonoTy}
    (bvarVal : BVarVal tcInterp vt Δ)
    (h_body : LExpr.HasTypeA (aty :: Δ) body rty)
    (h_abs : LExpr.HasTypeA Δ (.abs m name (some aty) body) (.arrow aty rty))
    : LExpr.denote tcInterp opInterp fvarVal vt bvarVal
        (.abs m name (some aty) body) (.arrow aty rty) h_abs =
      fun x => LExpr.denote tcInterp opInterp fvarVal vt (.cons x bvarVal) body rty h_body := by
  have hd_body : ∀ x, Denotes tcInterp opInterp fvarVal vt (.cons x bvarVal) body rty h_body
      (LExpr.denote tcInterp opInterp fvarVal vt (.cons x bvarVal) body rty h_body) :=
    fun x => denote_Denotes tcInterp opInterp fvarVal vt (.cons x bvarVal) body rty h_body
  have hd_abs := Denotes.abs bvarVal (h := h_abs) hd_body
  exact (Denotes_denote hd_abs).symm

/-- Unfolding lemma for `denote` of `eq` when operands are equal. -/
public theorem denote_eq_true
    {T : LExprParams} {L I : Type} [LocShape T.mono L I] [LawfulLocShape T.mono L I] {V : Type}
    {tcInterp : TyConstrInterp}
    {opInterp : OpInterp tcInterp}
    [LocValuation tcInterp L V] {fvarVal : V}
    {vt : TyVarVal}
    {m : T.Metadata} {e1 e2 : LExpr T.mono L} {ty' : LMonoTy} {Δ : List LMonoTy}
    (bvarVal : BVarVal tcInterp vt Δ)
    (h_1 : LExpr.HasTypeA Δ e1 ty')
    (h_2 : LExpr.HasTypeA Δ e2 ty')
    (h_eq : LExpr.HasTypeA Δ (.eq m e1 e2) .bool)
    (heq : LExpr.denote tcInterp opInterp fvarVal vt bvarVal e1 ty' h_1 =
           LExpr.denote tcInterp opInterp fvarVal vt bvarVal e2 ty' h_2)
    : LExpr.denote tcInterp opInterp fvarVal vt bvarVal (.eq m e1 e2) .bool h_eq = true := by
  have hd1 := denote_Denotes tcInterp opInterp fvarVal vt bvarVal e1 ty' h_1
  have hd2 := denote_Denotes tcInterp opInterp fvarVal vt bvarVal e2 ty' h_2
  rw [heq] at hd1
  exact (Denotes_denote (Denotes.eq_true bvarVal (h := h_eq) hd1 hd2)).symm

/-- Unfolding lemma for `denote` of `eq` when operands are not equal. -/
public theorem denote_eq_false
    {T : LExprParams} {L I : Type} [LocShape T.mono L I] [LawfulLocShape T.mono L I] {V : Type}
    {tcInterp : TyConstrInterp}
    {opInterp : OpInterp tcInterp}
    [LocValuation tcInterp L V] {fvarVal : V}
    {vt : TyVarVal}
    {m : T.Metadata} {e1 e2 : LExpr T.mono L} {ty' : LMonoTy} {Δ : List LMonoTy}
    (bvarVal : BVarVal tcInterp vt Δ)
    (h_1 : LExpr.HasTypeA Δ e1 ty')
    (h_2 : LExpr.HasTypeA Δ e2 ty')
    (h_eq : LExpr.HasTypeA Δ (.eq m e1 e2) .bool)
    (hne : LExpr.denote tcInterp opInterp fvarVal vt bvarVal e1 ty' h_1 ≠
           LExpr.denote tcInterp opInterp fvarVal vt bvarVal e2 ty' h_2)
    : LExpr.denote tcInterp opInterp fvarVal vt bvarVal (.eq m e1 e2) .bool h_eq = false := by
  have hd1 := denote_Denotes tcInterp opInterp fvarVal vt bvarVal e1 ty' h_1
  have hd2 := denote_Denotes tcInterp opInterp fvarVal vt bvarVal e2 ty' h_2
  exact (Denotes_denote (Denotes.eq_false bvarVal (h := h_eq) hd1 hd2 hne)).symm

/-- If an equality denotes `true`, its operands have equal denotations. -/
public theorem denote_eq_true_implies_eq
    {T : LExprParams} {L I : Type} [LocShape T.mono L I] [LawfulLocShape T.mono L I] {V : Type}
    {tcInterp : TyConstrInterp}
    {opInterp : OpInterp tcInterp}
    [LocValuation tcInterp L V] {fvarVal : V}
    {vt : TyVarVal}
    {m : T.Metadata} {e1 e2 : LExpr T.mono L} {ty' : LMonoTy} {Δ : List LMonoTy}
    (bvarVal : BVarVal tcInterp vt Δ)
    (h_1 : LExpr.HasTypeA Δ e1 ty')
    (h_2 : LExpr.HasTypeA Δ e2 ty')
    (h_eq : LExpr.HasTypeA Δ (.eq m e1 e2) .bool)
    (htrue : LExpr.denote tcInterp opInterp fvarVal vt bvarVal
      (.eq m e1 e2) .bool h_eq = true) :
    LExpr.denote tcInterp opInterp fvarVal vt bvarVal e1 ty' h_1 =
      LExpr.denote tcInterp opInterp fvarVal vt bvarVal e2 ty' h_2 := by
  let ⟨ty'', h_bool, h1', h2'⟩ := HasTypeA.eq_inv h_eq
  cases h_bool
  unfold LExpr.denote at htrue
  split at htrue
  rename_i x ty''' h_bool' h1'' h2'' heq
  have hden : LExpr.denote tcInterp opInterp fvarVal vt bvarVal e1 ty''' h1'' =
      LExpr.denote tcInterp opInterp fvarVal vt bvarVal e2 ty''' h2'' :=
    @of_decide_eq_true _ (Classical.propDecidable _) htrue
  have hty : ty''' = ty' := HasTypeA_unique h1'' h_1
  subst ty'''
  have hp1 : h1'' = h_1 := Subsingleton.elim _ _
  have hp2 : h2'' = h_2 := Subsingleton.elim _ _
  subst hp1
  subst hp2
  exact hden

/-- Unfolding lemma for `denote` of an `ite`. -/
public theorem denote_ite
    {T : LExprParams} {L I : Type} [LocShape T.mono L I] [LawfulLocShape T.mono L I] {V : Type}
    {tcInterp : TyConstrInterp}
    {opInterp : OpInterp tcInterp}
    [LocValuation tcInterp L V] {fvarVal : V}
    {vt : TyVarVal}
    {m : T.Metadata} {c t e : LExpr T.mono L} {τ : LMonoTy} {Δ : List LMonoTy}
    (bvarVal : BVarVal tcInterp vt Δ)
    (h_c : LExpr.HasTypeA Δ c .bool)
    (h_t : LExpr.HasTypeA Δ t τ)
    (h_e : LExpr.HasTypeA Δ e τ)
    (h_ite : LExpr.HasTypeA Δ (.ite m c t e) τ)
    : LExpr.denote tcInterp opInterp fvarVal vt bvarVal (.ite m c t e) τ h_ite =
      bif LExpr.denote tcInterp opInterp fvarVal vt bvarVal c .bool h_c
      then LExpr.denote tcInterp opInterp fvarVal vt bvarVal t τ h_t
      else LExpr.denote tcInterp opInterp fvarVal vt bvarVal e τ h_e := by
  cases hb : LExpr.denote tcInterp opInterp fvarVal vt bvarVal c .bool h_c with
  | true =>
    simp only [cond_eq_ite, ↓reduceIte]
    have hd_c := denote_Denotes tcInterp opInterp fvarVal vt bvarVal c .bool h_c
    rw [hb] at hd_c
    have hd_t := denote_Denotes tcInterp opInterp fvarVal vt bvarVal t τ h_t
    have hd_ite := Denotes.ite_true bvarVal (h := h_ite) hd_c hd_t
    exact (Denotes_denote hd_ite).symm
  | false =>
    simp only [cond_eq_ite, Bool.false_eq_true, ↓reduceIte]
    have hd_c := denote_Denotes tcInterp opInterp fvarVal vt bvarVal c .bool h_c
    rw [hb] at hd_c
    have hd_e := denote_Denotes tcInterp opInterp fvarVal vt bvarVal e τ h_e
    have hd_ite := Denotes.ite_false bvarVal (h := h_ite) hd_c hd_e
    exact (Denotes_denote hd_ite).symm

/-- Unfolding lemma for `denote` of `quant .all` when the body is true for all values. -/
public theorem denote_quant_all_true
    {T : LExprParams} {L I : Type} [LocShape T.mono L I] [LawfulLocShape T.mono L I] {V : Type}
    {tcInterp : TyConstrInterp}
    {opInterp : OpInterp tcInterp}
    [LocValuation tcInterp L V] {fvarVal : V}
    {vt : TyVarVal}
    {m : T.Metadata} {name : String} {tr body : LExpr T.mono L} {qty : LMonoTy} {Δ : List LMonoTy}
    (bvarVal : BVarVal tcInterp vt Δ)
    (h_body : LExpr.HasTypeA (qty :: Δ) body .bool)
    (h_quant : LExpr.HasTypeA Δ (.quant m .all name (some qty) tr body) .bool)
    (hall : ∀ x : TyDenote tcInterp vt qty,
      (LExpr.denote tcInterp opInterp fvarVal vt (.cons x bvarVal) body .bool h_body : Bool) = true)
    : LExpr.denote tcInterp opInterp fvarVal vt bvarVal
        (.quant m .all name (some qty) tr body) .bool h_quant = true := by
  have hd := Denotes.quant_all_true bvarVal (h := h_quant) fun x =>
    hall x ▸ denote_Denotes tcInterp opInterp fvarVal vt (.cons x bvarVal) body .bool h_body
  exact (Denotes_denote hd).symm

/-- Unfolding lemma for `denote` of `quant .all` when the body is false for some value. -/
public theorem denote_quant_all_false
    {T : LExprParams} {L I : Type} [LocShape T.mono L I] [LawfulLocShape T.mono L I] {V : Type}
    {tcInterp : TyConstrInterp}
    {opInterp : OpInterp tcInterp}
    [LocValuation tcInterp L V] {fvarVal : V}
    {vt : TyVarVal}
    {m : T.Metadata} {name : String} {tr body : LExpr T.mono L} {qty : LMonoTy} {Δ : List LMonoTy}
    (bvarVal : BVarVal tcInterp vt Δ)
    (h_body : LExpr.HasTypeA (qty :: Δ) body .bool)
    (h_quant : LExpr.HasTypeA Δ (.quant m .all name (some qty) tr body) .bool)
    (w : TyDenote tcInterp vt qty)
    (hw : (LExpr.denote tcInterp opInterp fvarVal vt (.cons w bvarVal) body .bool h_body : Bool) = false)
    : LExpr.denote tcInterp opInterp fvarVal vt bvarVal
        (.quant m .all name (some qty) tr body) .bool h_quant = false := by
  have hd := Denotes.quant_all_false bvarVal (h := h_quant) w
    (hw ▸ denote_Denotes tcInterp opInterp fvarVal vt (.cons w bvarVal) body .bool h_body)
  exact (Denotes_denote hd).symm

/-- Unfolding lemma for `denote` of `quant .exist` when the body is true for some value. -/
public theorem denote_quant_exist_true
    {T : LExprParams} {L I : Type} [LocShape T.mono L I] [LawfulLocShape T.mono L I] {V : Type}
    {tcInterp : TyConstrInterp}
    {opInterp : OpInterp tcInterp}
    [LocValuation tcInterp L V] {fvarVal : V}
    {vt : TyVarVal}
    {m : T.Metadata} {name : String} {tr body : LExpr T.mono L} {qty : LMonoTy} {Δ : List LMonoTy}
    (bvarVal : BVarVal tcInterp vt Δ)
    (h_body : LExpr.HasTypeA (qty :: Δ) body .bool)
    (h_quant : LExpr.HasTypeA Δ (.quant m .exist name (some qty) tr body) .bool)
    (w : TyDenote tcInterp vt qty)
    (hw : (LExpr.denote tcInterp opInterp fvarVal vt (.cons w bvarVal) body .bool h_body : Bool) = true)
    : LExpr.denote tcInterp opInterp fvarVal vt bvarVal
        (.quant m .exist name (some qty) tr body) .bool h_quant = true := by
  have hd := Denotes.quant_exist_true bvarVal (h := h_quant) w
    (hw ▸ denote_Denotes tcInterp opInterp fvarVal vt (.cons w bvarVal) body .bool h_body)
  exact (Denotes_denote hd).symm

/-- Unfolding lemma for `denote` of `quant .exist` when the body is false for all values. -/
public theorem denote_quant_exist_false
    {T : LExprParams} {L I : Type} [LocShape T.mono L I] [LawfulLocShape T.mono L I] {V : Type}
    {tcInterp : TyConstrInterp}
    {opInterp : OpInterp tcInterp}
    [LocValuation tcInterp L V] {fvarVal : V}
    {vt : TyVarVal}
    {m : T.Metadata} {name : String} {tr body : LExpr T.mono L} {qty : LMonoTy} {Δ : List LMonoTy}
    (bvarVal : BVarVal tcInterp vt Δ)
    (h_body : LExpr.HasTypeA (qty :: Δ) body .bool)
    (h_quant : LExpr.HasTypeA Δ (.quant m .exist name (some qty) tr body) .bool)
    (hall : ∀ x : TyDenote tcInterp vt qty,
      (LExpr.denote tcInterp opInterp fvarVal vt (.cons x bvarVal) body .bool h_body : Bool) = false)
    : LExpr.denote tcInterp opInterp fvarVal vt bvarVal
        (.quant m .exist name (some qty) tr body) .bool h_quant = false := by
  have hd := Denotes.quant_exist_false bvarVal (h := h_quant) fun x =>
    (hall x) ▸ denote_Denotes tcInterp opInterp fvarVal vt (.cons x bvarVal) body .bool h_body
  exact (Denotes_denote hd).symm

/-! ### Factory-consistent interpretations

We define what it means for an `opInterp` to be *consistent* with a factory:
for every function that has a body, the interpretation of the op applied to
argument values equals the denotation of the body under a valuation that maps
the formal parameters to those argument values. -/

section FactoryConsistent

variable {T : LExprParams}
variable (tcInterp : TyConstrInterp)
variable (opInterp : OpInterp tcInterp)

/-- An `opInterp` is consistent with an `LFunc` whose definition is given by
`body`: for every choice of argument values, the interpretation of the op
applied to those arguments equals the denotation of the body under the
valuation that maps the formal parameters to those arguments. -/
public def LFuncG.InterpConsistentBody [DecidableEq T.IDMeta]
    (f : LFunc T) (body : LExprM T) : Prop :=
  ∀ (vt : TyVarVal)
    (fvarVal : FreeVarVal T tcInterp),
  let bindings : List (Identifier T.IDMeta × LSort) :=
    f.inputs.map (fun (id, ty) => (id, LMonoTy.substTyVars vt ty))
  let inputSorts := bindings.map Prod.snd
  let outputSort := LMonoTy.substTyVars vt f.output
  let fullSort := LSort.mkArrow outputSort inputSorts
  ∀ (h_body : LExpr.HasTypeA [] body f.output)
    (args : HList (SortDenote tcInterp) inputSorts),
    SortDenote.applyArgs tcInterp (opInterp f.name.name fullSort) args =
    LExpr.denote tcInterp opInterp
      (fvarVal.withArgs bindings args)
      vt .nil body f.output h_body

/-- Denote a list of well-typed expressions into an `HList` of semantic values. -/
public noncomputable def denoteArgs
    (fvarVal : FreeVarVal T tcInterp) (vt : TyVarVal)
    {Δ : List LMonoTy} (bvarVal : BVarVal tcInterp vt Δ) :
    (argExprs : List (LExprM T)) → (tys : List LMonoTy)  →
      List.Rel₂ (LExpr.HasTypeA Δ) argExprs tys →
      HList (SortDenote tcInterp) (tys.map (LMonoTy.substTyVars vt))
  | [], [], _ => .nil
  | e :: es, ty :: tys, h =>
    .cons (LExpr.denote tcInterp opInterp fvarVal vt bvarVal e ty h.head)
          (denoteArgs fvarVal vt bvarVal es tys h.tail)

/-- An `opInterp` is consistent with an `LFunc` whose definition is given by
a `concreteEval` function: whenever `ceval md opTy argExprs = some resultExpr`,
where `opTy` is the function's type instantiated by a type substitution
`tySubst` (`LFuncG.instTy`), every datatype value in the constants of the arguments and of the
result names a constructor of the factory `F` (`LExpr.CtorsIn`), and all expressions are
well-typed at the instantiated types, the denotation of the result equals the interpretation of
the op applied to the denotations of the arguments. -/
public def LFuncG.InterpConsistentEval [DecidableEq T.IDMeta]
    (F : @Factory T) (f : LFunc T) (ceval : ConcreteEval T) : Prop :=
  ∀ (vt : TyVarVal)
    (fvarVal : FreeVarVal T tcInterp)
    (md : T.Metadata)
    (tySubst : Subst)
    (argExprs : List (LExprM T))
    (resultExpr : LExprM T),
  let instInputTys := (List.map Prod.snd f.inputs).map (LMonoTy.subst tySubst)
  let instOutputTy := LMonoTy.subst tySubst f.output
  ceval md (some (f.instTy tySubst)) argExprs = some resultExpr →
  (∀ a ∈ argExprs, a.CtorsIn F) → resultExpr.CtorsIn F →
  let inputSorts := instInputTys.map (LMonoTy.substTyVars vt)
  let outputSort := LMonoTy.substTyVars vt instOutputTy
  let fullSort := LSort.mkArrow outputSort inputSorts
  ∀ (h_args : List.Rel₂ (LExpr.HasTypeA []) argExprs instInputTys)
    (h_result : LExpr.HasTypeA [] resultExpr instOutputTy),
  LExpr.denote tcInterp opInterp fvarVal vt .nil resultExpr instOutputTy h_result =
    SortDenote.applyArgs tcInterp (opInterp f.name.name fullSort)
      (denoteArgs tcInterp opInterp fvarVal vt .nil argExprs instInputTys h_args)

end FactoryConsistent

section FactoryInterpConsistent

variable {T : LExprParams}
variable (tcInterp : TyConstrInterp)
variable (opInterp : OpInterp tcInterp)

/-- A factory is consistent with an `opInterp` when every function with a body
is `InterpConsistentBody` and every function with a `concreteEval` is
`InterpConsistentEval` on the expressions whose datatype values are constructors of `F`. -/
public def FactoryG.InterpConsistent [DecidableEq T.IDMeta] (F : @Factory T) : Prop :=
  (∀ (f : String), (hf : f ∈ F) → ∀ body, (F[f]).body = some body →
    LFuncG.InterpConsistentBody tcInterp opInterp (F[f]) body) ∧
  (∀ (f : String), (hf : f ∈ F) → ∀ ceval, (F[f]).concreteEval = some ceval →
    LFuncG.InterpConsistentEval tcInterp opInterp F (F[f]) ceval)

/-- An interpretation satisfies the axioms of a factory when every well-typed
axiom of every function denotes `true` for every type-variable valuation and
free-variable valuation. The SMT encoder sends these axioms to the solver along
with the definitions that use their functions, so a model of the factory must
satisfy them. -/
public def FactoryG.AxiomsSatisfied [DecidableEq T.IDMeta] (F : @Factory T) : Prop :=
  ∀ (f : String), (hf : f ∈ F) → ∀ ax ∈ (F[f]).axioms,
    ∀ (vt : TyVarVal) (fvarVal : FreeVarVal T tcInterp) (h : LExpr.HasTypeA [] ax .bool),
      (LExpr.denote tcInterp opInterp fvarVal vt .nil ax .bool h : Bool) = true

end FactoryInterpConsistent

section ConstrConsistent

variable {T : LExprParams}
variable (tcInterp : TyConstrInterp)
variable (opInterp : OpInterp tcInterp)

/-! ### ADT Interpretation Consistency

These properties express that the semantic interpretation (`opInterp`) of
datatype constructors satisfies the standard algebraic datatype axioms:
disjointness, injectivity and induction (inversion follows from induction).

Note that this approach involves axiomatizing ADTs rather than representing
them as inductive types in Lean. See Section 5 of
https://dl.acm.org/doi/10.1145/3632902 for an explanation of this method
and a demonstration of how one could provide models for the axioms.
-/

/-- The value of the constructor function `f` applied to `args`, with its type
variables instantiated by `vt`. -/
public noncomputable def constrApp (f : LFunc T) (vt : TyVarVal)
    (args : HList (SortDenote tcInterp) (f.inputs.values.map (LMonoTy.substTyVars vt))) :
    SortDenote tcInterp (LMonoTy.substTyVars vt f.output) :=
  SortDenote.applyArgs tcInterp
    (opInterp f.name.name
      (LSort.mkArrow (LMonoTy.substTyVars vt f.output)
        (f.inputs.values.map (LMonoTy.substTyVars vt)))) args

/-- A sort is a datatype sort of `F` when some constructor of `F` has it as
its result sort under some type-variable valuation. Datatype instances such as
`List int` and `List (List int)` are distinct datatype sorts. -/
public def FactoryG.IsDatatypeSort (F : @Factory T) (s : LSort) : Prop :=
  ∃ f ∈ F.toArray, f.isConstr = true ∧ ∃ vt : TyVarVal, LMonoTy.substTyVars vt f.output = s

/-- Datatype properties of an interpretation of the factory's constructors:
disjointness, injectivity and induction. Inversion follows from induction
(`ConstrInterpConsistent.constr_inversion`). Induction contradicts any nonempty
interpretation of an uninhabited datatype such as `Foo := Mk (x : Foo)`, and
injectivity rules out non-strictly-positive ones such as
`Foo := Mk (f : Foo → bool)`. `TypeFactory.checkMutualBlockInhab` and
`checkConstructorArgsWF` reject such datatypes, but `TypeFactoryWF` records
neither. Without them no interpretation may satisfy this structure, and
statements assuming it hold vacuously. -/
public structure ConstrInterpConsistent
    (F : @Factory T) : Prop where
  /-- Constructor disjointness (global): two constructor functions with
  different names, when fully applied, produce different values, provided
  their result sorts are equal. This is required to ensure that we can
  distinguish the intepretations of different ADT instances when checking
  equality. This is sound: there are an infinite number of isomorphic
  inductive types in Lean.-/
  constr_disjoint :
    ∀ (f1 f2 : LFunc T),
      f1 ∈ F.toArray → f2 ∈ F.toArray →
      f1.isConstr = true → f2.isConstr = true →
      f1.name.name ≠ f2.name.name →
      ∀ (vt : TyVarVal),
        let inputSorts1 := f1.inputs.values.map (LMonoTy.substTyVars vt)
        let inputSorts2 := f2.inputs.values.map (LMonoTy.substTyVars vt)
        let outputSort1 := LMonoTy.substTyVars vt f1.output
        let outputSort2 := LMonoTy.substTyVars vt f2.output
        let fullSort1 := LSort.mkArrow outputSort1 inputSorts1
        let fullSort2 := LSort.mkArrow outputSort2 inputSorts2
        ∀ (heq : outputSort1 = outputSort2)
          (args1 : HList (SortDenote tcInterp) inputSorts1)
          (args2 : HList (SortDenote tcInterp) inputSorts2),
          heq ▸ SortDenote.applyArgs tcInterp (opInterp f1.name.name fullSort1) args1 ≠
          SortDenote.applyArgs tcInterp (opInterp f2.name.name fullSort2) args2
  /-- A2. Constructor injectivity: a constructor function is injective in its
  arguments. -/
  constr_injective :
    ∀ (f : LFunc T),
      f ∈ F.toArray →
      f.isConstr = true →
      ∀ (vt : TyVarVal),
        let inputSorts := f.inputs.values.map (LMonoTy.substTyVars vt)
        let outputSort := LMonoTy.substTyVars vt f.output
        let fullSort := LSort.mkArrow outputSort inputSorts
        ∀ (args1 args2 : HList (SortDenote tcInterp) inputSorts),
          SortDenote.applyArgs tcInterp (opInterp f.name.name fullSort) args1 =
          SortDenote.applyArgs tcInterp (opInterp f.name.name fullSort) args2 →
          args1 = args2
  /-- Induction over all datatype sorts at once. A family of predicates `P`,
  one for each datatype sort, holds of every value of every datatype sort if it
  is preserved by every constructor: whenever all arguments of datatype sort
  satisfy their predicate, so does the constructor application. Arguments of
  other sorts (integers, functions, `Map`, `Sequence`, ...) carry no
  hypothesis. This covers mutually recursive datatypes, and datatypes instantiated at other
  datatypes (such as `List (List int)`), in a single principle. -/
  constr_induction :
    ∀ (P : (s : LSort) → SortDenote tcInterp s → Prop),
      (∀ f ∈ F.toArray, f.isConstr = true → ∀ (vt : TyVarVal)
        (args : HList (SortDenote tcInterp) (f.inputs.values.map (LMonoTy.substTyVars vt))),
          HList.All (fun s x => F.IsDatatypeSort s → P s x) args →
          P _ (constrApp tcInterp opInterp f vt args)) →
      ∀ (s : LSort) (v : SortDenote tcInterp s), F.IsDatatypeSort s → P s v

end ConstrConsistent



/-! ### Interpretations, Satisfiability, and Validity

An `Interp` bundles a type-constructor interpretation and an operator
interpretation together with proofs that the interpretation is consistent
with a given factory: function bodies denote correctly, the factory's axioms
hold, and the constructor properties (disjointness, injectivity, induction)
hold. Satisfiability and validity are defined over consistent interpretations. -/

/-- A consistent interpretation of a factory: bundles `tcInterp` and
`opInterp` with proofs that the interpretation is inhabited, consistent
with function definitions, satisfies the factory's axioms, and respects ADT
axioms. -/
public structure Interp {T : LExprParams} (F : @Factory T) [DecidableEq T.IDMeta] where
  tcInterp : TyConstrInterp
  opInterp : OpInterp tcInterp
  allInhabited : TyConstrInterp.AllInhabited tcInterp
  interpConsistent : FactoryG.InterpConsistent tcInterp opInterp F
  axiomsSatisfied : FactoryG.AxiomsSatisfied tcInterp opInterp F
  constrConsistent : ConstrInterpConsistent tcInterp opInterp F

section Satisfaction

variable {T : LExprParams} [DecidableEq T.IDMeta]
variable {F : @Factory T}

/-- An interpretation satisfies a bool-typed formula `e` when `e` denotes
`true` for *every* type-variable valuation and free-variable valuation.
Non-closed formulas are treated as universally quantified (universal
closure over both type and term variables). -/
def Interp.satisfies (I : Interp F)
    (e : LExprM T)
    (h : LExpr.HasTypeA [] e .bool)
    : Prop :=
  ∀ (vt : TyVarVal) (fvarVal : FreeVarVal T I.tcInterp),
    (LExpr.denote I.tcInterp I.opInterp fvarVal vt .nil e .bool h : Bool) = true

/-- A formula is *satisfiable* if there exists a consistent interpretation
that satisfies it. -/
def Satisfiable (F : @Factory T)
    (e : LExprM T)
    (h : LExpr.HasTypeA [] e .bool)
    : Prop :=
  ∃ (I : Interp F),
    I.satisfies e h

/-- A formula is *valid* if every consistent interpretation satisfies it. -/
def Valid (F : @Factory T)
    (e : LExprM T)
    (h : LExpr.HasTypeA [] e .bool)
    : Prop :=
  ∀ (I : Interp F),
    I.satisfies e h

/-- Logical consequence: `e` is a consequence of `Δ` when every consistent
interpretation that satisfies all formulas in `Δ` also satisfies `e`. -/
def LogConseq (F : @Factory T)
    (Δ : List (LExprM T))
    (hΔ : ∀ d ∈ Δ, LExpr.HasTypeA [] d .bool)
    (e : LExprM T)
    (h : LExpr.HasTypeA [] e .bool)
    : Prop :=
  ∀ (I : Interp F),
    (∀ d (hd : d ∈ Δ), I.satisfies d (hΔ d hd)) →
    I.satisfies e h

end Satisfaction

end Lambda
