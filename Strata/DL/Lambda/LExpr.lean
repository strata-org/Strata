/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Lambda.LTy
public import Strata.DL.Lambda.LSortProps
public import Strata.DL.Lambda.Identifiers
public import Strata.DL.Util.SmtStr
public import Lean.Meta.Basic
public import Strata.Util.PtrCache
import Strata.Util.DecidableEq
-- `withPtrEq`'s body, so `LExpr.beqPtr`'s equation with `LExpr.beq` can unfold it.
import all Init.Util

/-! ## Lambda Expressions with Quantifiers

Lambda expressions are formalized by the inductive type `LExpr`. Type
formalization is described in `Strata.DL.Lambda.LTy`.
-/

---------------------------------------------------------------------

namespace Lambda
open Std (ToFormat Format format)

public section

inductive QuantifierKind
  | all
  | exist
  deriving Repr, DecidableEq

/-
Traceable class for combining multiple metadata with labeled provenance.

Takes a list of (reason, metadata) pairs and combines them into a single metadata.
Each pair describes why that metadata is being included in the combination.

Usage:
  Traceable.combine [("function", fnMeta), ("argument", argMeta), ("context", ctxMeta)]
-/
class Traceable (Reason: Type) (Metadata : Type) where
  combine : List (Reason × Metadata) → Metadata

/--
Expected interface for pure expressions that can be used to specialize the
Imperative dialect.
-/
structure LExprParams : Type 1 where
  /-- The type of metadata allowed on expressions. -/
  Metadata: Type
  /-- The type of metadata allowed on identifiers. -/
  IDMeta : Type
  deriving Inhabited

/--
Extended LExprParams that includes TypeType parameter.
-/
structure LExprParamsT : Type 1 where
  /-- The base parameters, with the types for expression and identifier metadata. -/
  base : LExprParams
  /-- The type of types used to annotate expressions. -/
  TypeType : Type
  deriving Inhabited

/--
Dot notation syntax: T.mono transforms LExprParams into LExprParamsT with LMonoTy.
-/
abbrev LExprParams.mono (T : LExprParams) : LExprParamsT :=
  ⟨T, LMonoTy⟩

abbrev LExprParams.Identifier (T : LExprParams) := Lambda.Identifier T.IDMeta

structure Typed (T: Type) where
  underlying: T
  type: LMonoTy

-- Metadata annotated with a type
abbrev LExprParams.typed (T: LExprParams): LExprParams :=
  ⟨ Typed T.Metadata, T.IDMeta ⟩

abbrev LExprParamsT.typed (T: LExprParamsT): LExprParamsT :=
  ⟨T.base.typed, LMonoTy⟩

/--
Lambda constants.

Constants are integers, strings, reals, bitvectors of a fixed length,
booleans, literals of the collection types `Map k v` and `Sequence a`
built from constants, and datatype values built from constants.

A collection literal names the sorts of its elements, so its type is known even
when it has no elements. Its elements are not checked against those sorts by
construction; `LConst.wt` checks them, and `LConst.ty` gives a collection
literal that fails the check the type `bool` (see `LConst.ty`).
-/
inductive LConst : Type where
  /-- An unbounded integer constant. -/
  | intConst (i: Int)

  /-- A string constant of carrier `c`: a sequence of naturals each below `c`'s bound
  (`Strata.Str.StrOf c`). Its type is `LMonoTy.strOf c`; the strings of `Strata.Str.Carrier.smt`
  are SMT-LIB 2.6 strings (`Strata.SmtStr`), Core's `smtString`. -/
  | strConst (c : Strata.Str.Carrier) (s : Strata.Str.StrOf c)

  /-- A literal of type `real`. Literals are exact rationals because every real
  written in Strata's finite literal notation (a decimal or `frac{n, d}`) is
  rational. `Rat` normalizes each value to a canonical representation, so two
  literals are equal exactly when their stored values are equal. -/
  | rationalConst (r: Rat)

  /-- A bit vector constant, represented using Lean's `BitVec` type. -/
  | bitvecConst (n: Nat) (b: BitVec n)

  /-- A Boolean constant. -/
  | boolConst (b: Bool)

  /-- A literal of type `Map keySort valSort`: the total map sending each key of
  `entries` to its value and every other key to `dflt`. When two entries have
  the same key, the first one counts. The literals the evaluator builds have
  distinct keys and no entry whose value is `dflt` (see `LConst.mapUpdate`). -/
  | mapConst (keySort valSort : LSort) (dflt : LConst) (entries : Array (LConst × LConst))

  /-- A literal of type `Sequence elemSort`: the finite sequence `elems`. -/
  | sequenceConst (elemSort : LSort) (elems : Array LConst)

  /-- A datatype value: the operator `name`, at type `argSorts → sort`
  (`LSort.mkArrow sort argSorts`), applied to the constants `args`. It occurs as a default, key,
  value or element of a collection literal, which cannot hold an expression.

  Whether `name` is a constructor is not part of its well-typedness (`LConst.wt`), which knows no
  factory; it is checked where a factory is known.

  A datatype value is opaque to the traversals of an expression's operators (`LExpr.getOps`,
  `LExpr.OpsConsistent`, `FactoryG.OpsClosed`): they do not look inside constants. This is sound
  because no verification phase creates a datatype value, and the factory wrapper that creates
  them (`Core.extendDataLits`) turns one back into constructor operators only after checking the
  constructor against its factory. -/
  | dataConst (name : String) (argSorts : List LSort) (sort : LSort) (args : Array LConst)
deriving Repr, Hashable

namespace LConst

mutual
/-- Decidable equality of constants. Written by hand because `deriving DecidableEq`
does not support the nested occurrences of `LConst` in `Array`. -/
def decEqConst : (a b : LConst) → Decidable (a = b)
  | .intConst i, .intConst j =>
    if h : i = j then isTrue (h ▸ rfl) else isFalse (by intro e; cases e; exact h rfl)
  | .strConst c i, .strConst d j =>
    if hc : c = d then
      if h : hc ▸ i = j then isTrue (by subst hc h; rfl)
      else isFalse (by intro e; cases e; exact h rfl)
    else isFalse (by intro e; cases e; exact hc rfl)
  | .rationalConst i, .rationalConst j =>
    if h : i = j then isTrue (h ▸ rfl) else isFalse (by intro e; cases e; exact h rfl)
  | .bitvecConst n i, .bitvecConst n' j =>
    if hn : n = n' then
      if h : hn ▸ i = j then isTrue (by subst hn h; rfl)
      else isFalse (by intro e; cases e; exact h rfl)
    else isFalse (by intro e; cases e; exact hn rfl)
  | .boolConst i, .boolConst j =>
    if h : i = j then isTrue (h ▸ rfl) else isFalse (by intro e; cases e; exact h rfl)
  | .mapConst k v d ⟨es⟩, .mapConst k' v' d' ⟨es'⟩ =>
    if hk : k = k' then
      if hv : v = v' then
        match decEqConst d d', decEqConstEntries es es' with
        | isTrue h1, isTrue h2 => isTrue (by subst hk hv h1 h2; rfl)
        | isFalse h1, _ => isFalse (by intro e; cases e; exact h1 rfl)
        | _, isFalse h2 => isFalse (by intro e; cases e; exact h2 rfl)
      else isFalse (by intro e; cases e; exact hv rfl)
    else isFalse (by intro e; cases e; exact hk rfl)
  | .sequenceConst a ⟨es⟩, .sequenceConst a' ⟨es'⟩ =>
    if ha : a = a' then
      match decEqConstElems es es' with
      | isTrue h => isTrue (by subst ha h; rfl)
      | isFalse h => isFalse (by intro e; cases e; exact h rfl)
    else isFalse (by intro e; cases e; exact ha rfl)
  | .dataConst n as s ⟨es⟩, .dataConst n' as' s' ⟨es'⟩ =>
    if h : n = n' ∧ as = as' ∧ s = s' then
      match decEqConstElems es es' with
      | isTrue h' => isTrue (by obtain ⟨rfl, rfl, rfl⟩ := h; subst h'; rfl)
      | isFalse h' => isFalse (by intro e; cases e; exact h' rfl)
    else isFalse (by intro e; cases e; exact h ⟨rfl, rfl, rfl⟩)
  | .intConst _, .strConst .. | .intConst _, .rationalConst _ | .intConst _, .bitvecConst ..
  | .intConst _, .boolConst _ | .intConst _, .mapConst .. | .intConst _, .sequenceConst ..
  | .strConst .., .intConst _ | .strConst .., .rationalConst _ | .strConst .., .bitvecConst ..
  | .strConst .., .boolConst _ | .strConst .., .mapConst .. | .strConst .., .sequenceConst ..
  | .rationalConst _, .intConst _ | .rationalConst _, .strConst ..
  | .rationalConst _, .bitvecConst .. | .rationalConst _, .boolConst _
  | .rationalConst _, .mapConst .. | .rationalConst _, .sequenceConst ..
  | .bitvecConst .., .intConst _ | .bitvecConst .., .strConst ..
  | .bitvecConst .., .rationalConst _ | .bitvecConst .., .boolConst _
  | .bitvecConst .., .mapConst .. | .bitvecConst .., .sequenceConst ..
  | .boolConst _, .intConst _ | .boolConst _, .strConst .. | .boolConst _, .rationalConst _
  | .boolConst _, .bitvecConst .. | .boolConst _, .mapConst .. | .boolConst _, .sequenceConst ..
  | .mapConst .., .intConst _ | .mapConst .., .strConst .. | .mapConst .., .rationalConst _
  | .mapConst .., .bitvecConst .. | .mapConst .., .boolConst _ | .mapConst .., .sequenceConst ..
  | .sequenceConst .., .intConst _ | .sequenceConst .., .strConst ..
  | .sequenceConst .., .rationalConst _ | .sequenceConst .., .bitvecConst ..
  | .sequenceConst .., .boolConst _ | .sequenceConst .., .mapConst ..
  | .dataConst .., .intConst _ | .dataConst .., .strConst .. | .dataConst .., .rationalConst _
  | .dataConst .., .bitvecConst .. | .dataConst .., .boolConst _ | .dataConst .., .mapConst ..
  | .dataConst .., .sequenceConst .. | .intConst _, .dataConst .. | .strConst .., .dataConst ..
  | .rationalConst _, .dataConst .. | .bitvecConst .., .dataConst .. | .boolConst _, .dataConst ..
  | .mapConst .., .dataConst .. | .sequenceConst .., .dataConst .. =>
    isFalse (by intro e; cases e)
def decEqConstEntries : (a b : List (LConst × LConst)) → Decidable (a = b)
  | [], [] => isTrue rfl
  | [], _ :: _ | _ :: _, [] => isFalse (by intro e; cases e)
  | (x, y) :: r, (x', y') :: r' =>
    match decEqConst x x', decEqConst y y', decEqConstEntries r r' with
    | isTrue h1, isTrue h2, isTrue h3 => isTrue (by subst h1 h2 h3; rfl)
    | isFalse h, _, _ => isFalse (by intro e; cases e; exact h rfl)
    | _, isFalse h, _ => isFalse (by intro e; cases e; exact h rfl)
    | _, _, isFalse h => isFalse (by intro e; cases e; exact h rfl)
def decEqConstElems : (a b : List LConst) → Decidable (a = b)
  | [], [] => isTrue rfl
  | [], _ :: _ | _ :: _, [] => isFalse (by intro e; cases e)
  | x :: r, x' :: r' =>
    match decEqConst x x', decEqConstElems r r' with
    | isTrue h1, isTrue h2 => isTrue (by subst h1 h2; rfl)
    | isFalse h, _ => isFalse (by intro e; cases e; exact h rfl)
    | _, isFalse h => isFalse (by intro e; cases e; exact h rfl)
end

instance : DecidableEq LConst := decEqConst

end LConst

/--
Lambda expressions with quantifiers.

Like Lean's own expressions, we use the locally nameless
representation for this abstract syntax.
See this [paper](https://chargueraud.org/research/2009/ln/main.pdf)
for details.

We leave placeholders for type annotations only for constants
(`.const`), operations (`.op`), binders (`.abs`, `.quant`), and free
variables (`.read`).

LExpr is parameterized by `LExprParamsT`, which includes arbitrary metadata,
user-allowed type annotations (optional), and special metadata to attach to
`Identifier`s. Type inference adds any missing type annotations.
-/
inductive LExpr (T : LExprParamsT) (L : Type) : Type where
  /-- A constant (in the sense of literals). -/
  | const   (m: T.base.Metadata) (c: LConst)
  /-- A built-in operation, referred to by name. -/
  | op      (m: T.base.Metadata) (o : Identifier T.base.IDMeta) (ty : Option T.TypeType)
  /-- A bound variable, in de Bruijn form. -/
  | bvar    (m: T.base.Metadata) (deBruijnIndex : Nat)
  /-- A read of a location, with an optional type annotation. `L` is the type of
  locations the expression may read; Core uses the identifier of a variable. -/
  | read    (m: T.base.Metadata) (loc : L) (ty : Option T.TypeType)
  /-- An abstraction, where `prettyName` is a display name (empty string if none provided) and `ty` is the (optional) type of bound variable. -/
  | abs     (m: T.base.Metadata) (prettyName : String) (ty : Option T.TypeType) (e : LExpr T L)
  /-- A quantified expression, where `k` indicates whether it is universally or
  existentially quantified, `prettyName` is a display name (empty string if none provided) and `ty` is the type of bound variable; `trigger` is
  a trigger pattern (primarily for use with SMT). -/
  | quant   (m: T.base.Metadata) (k : QuantifierKind) (prettyName : String) (ty : Option T.TypeType) (trigger: LExpr T L) (e : LExpr T L)
  /-- A function application. -/
  | app     (m: T.base.Metadata) (fn e : LExpr T L)
  /-- A conditional expression. This is a constructor rather than a built-in
  operation because it occurs so frequently. -/
  | ite     (m: T.base.Metadata) (c t e : LExpr T L)
  /-- An equality expression. This is a constructor rather than a built-in
  operation because it occurs so frequently. -/
  | eq      (m: T.base.Metadata) (e1 e2 : LExpr T L)

/-- The structure of the locations `L` that expressions `LExpr T L` read; `I` is the metadata type of
the identifiers of the variables among them. A location can contain expressions (the receiver of
a field, the array and the index of an element), its `children`. Traversals of expressions descend
into the children of the locations they meet, through `mapChildren`, and terminate because of
`locRank` (see `LawfulLocShape`). `I` is determined by `L`, so that instances do not mention
`T.base.IDMeta`, which instance lookup cannot see through for concrete `T`. -/
class LocShape (T : LExprParamsT) (L : Type) (I : outParam Type) where
  /-- The expressions a location contains. -/
  children : L → List (LExpr T L)
  /-- Rebuild a location with each of its children replaced. -/
  mapChildren : (l : L) → ((c : LExpr T L) → c ∈ children l → LExpr T L) → L
  /-- A measure of a location, larger than the measure of each of its children. -/
  locRank : L → Nat
  /-- The variables a location names itself, not through its children. -/
  vars : L → List (Identifier I)
  /-- The variable a location is, if it is one. -/
  toVar? : L → Option (Identifier I)
  /-- The location that is a given variable. -/
  ofVar : Identifier I → L

/-- The measure of an expression, larger than the measure of each subexpression and of each child
of a location it reads. -/
@[expose] def LExpr.rank {T : LExprParamsT} {L : Type} {I : Type} [LocShape T L I] :
    LExpr T L → Nat
  | .const .. | .op .. | .bvar .. => 0
  | .read _ l _ => LocShape.locRank (T := T) (I := I) l + 1
  | .abs _ _ _ e => e.rank + 1
  | .quant _ _ _ _ tr e => tr.rank + e.rank + 1
  | .app _ f e => f.rank + e.rank + 1
  | .ite _ c t e => c.rank + t.rank + e.rank + 1
  | .eq _ a b => a.rank + b.rank + 1

/-- The laws of `LocShape`: the children of a location have a smaller measure than the location,
rebuilding a location with replaced children replaces exactly its children, rebuilding it with its
own children gives it back, and the variables of a location are the variable it is, if it is one. -/
class LawfulLocShape (T : LExprParamsT) (L : Type) (I : outParam Type) [LocShape T L I] : Prop where
  rank_child : ∀ (l : L), ∀ c ∈ LocShape.children (T := T) (I := I) l,
    LExpr.rank c < LocShape.locRank (T := T) (I := I) l
  children_mapChildren : ∀ (l : L) (f : (c : LExpr T L) → c ∈ LocShape.children (I := I) l → LExpr T L),
    LocShape.children (I := I) (LocShape.mapChildren l f) =
      (LocShape.children (I := I) l).attach.map (fun p => f p.1 p.2)
  toVar?_ofVar : ∀ (x : Identifier I), LocShape.toVar? (T := T) (LocShape.ofVar (T := T) x : L) = some x
  ofVar_toVar? : ∀ (l : L) (x : Identifier I), LocShape.toVar? (T := T) l = some x →
    l = LocShape.ofVar (T := T) x
  children_ofVar : ∀ (x : Identifier I), LocShape.children (T := T) (LocShape.ofVar (T := T) x : L) = []
  vars_ofVar : ∀ (x : Identifier I), LocShape.vars (T := T) (LocShape.ofVar (T := T) x : L) = [x]
  vars_of_toVar?_none : ∀ (l : L), LocShape.toVar? (T := T) l = none → ∀ x ∈ LocShape.vars (T := T) l, False
  mapChildren_id : ∀ (l : L), LocShape.mapChildren (T := T) (I := I) l (fun c _ => c) = l

/-- Locations that are variables have no children. -/
@[default_instance] instance {T : LExprParamsT} {I : Type} : LocShape T (Identifier I) I where
  children _ := []
  mapChildren l _ := l
  locRank _ := 0
  vars l := [l]
  toVar? l := some l
  ofVar x := x

@[default_instance] instance {T : LExprParamsT} {I : Type} : LawfulLocShape T (Identifier I) I where
  rank_child _ c h := by simp [LocShape.children] at h
  children_mapChildren _ _ := rfl
  mapChildren_id _ := rfl
  toVar?_ofVar _ := rfl
  ofVar_toVar? _ _ h := by simpa [LocShape.toVar?, LocShape.ofVar] using h
  children_ofVar _ := rfl
  vars_ofVar _ := rfl
  vars_of_toVar?_none _ h := by simp [LocShape.toVar?] at h

@[simp] theorem LocShape.children_identifier {T : LExprParamsT} {I : Type} (l : Identifier I) :
    LocShape.children (T := T) l = [] := rfl

@[simp] theorem LocShape.vars_identifier {T : LExprParamsT} {I : Type} (l : Identifier I) :
    LocShape.vars (T := T) l = [l] := rfl

@[simp] theorem LocShape.toVar?_identifier {T : LExprParamsT} {I : Type} (l : Identifier I) :
    LocShape.toVar? (T := T) l = some l := rfl

@[simp] theorem LocShape.ofVar_identifier {T : LExprParamsT} {I : Type} (l : Identifier I) :
    (LocShape.ofVar (T := T) l : Identifier I) = l := rfl

@[simp] theorem LocShape.locRank_identifier {T : LExprParamsT} {I : Type} (l : Identifier I) :
    LocShape.locRank (T := T) l = 0 := rfl

@[simp] theorem LocShape.mapChildren_identifier {T : LExprParamsT} {I : Type} (l : Identifier I)
    (f : (c : LExpr T (Identifier I)) → c ∈ LocShape.children (T := T) l → LExpr T (Identifier I)) :
    LocShape.mapChildren (T := T) l f = l := rfl

/-- Each child of the location of a read has a smaller measure than the read. -/
theorem LExpr.rank_lt_read {T : LExprParamsT} {L I : Type} [LocShape T L I] [LawfulLocShape T L I]
    (m : T.base.Metadata) (l : L) (ty : Option T.TypeType)
    (p : {c : LExpr T L // c ∈ LocShape.children (T := T) (I := I) l}) :
    LExpr.rank (I := I) p.1 < LExpr.rank (I := I) (LExpr.read m l ty : LExpr T L) := by
  simp only [LExpr.rank]
  exact Nat.lt_succ_of_lt (LawfulLocShape.rank_child l p.1 p.2)

instance [Repr T.base.Metadata] [Repr T.TypeType] [Repr T.base.IDMeta] [Repr L] : Repr (LExpr T L) where
  reprPrec e prec :=
    let rec go : LExpr T L → Std.Format
      | .const m c =>
        f!"LExpr.const {repr m} {repr c}"
      | .op m o ty =>
        match ty with
        | none => f!"LExpr.op {repr m} {repr o} none"
        | some ty => f!"LExpr.op {repr m} {repr o} (some {repr ty})"
      | .bvar m i => f!"LExpr.bvar {repr m} {repr i}"
      | .read m name ty =>
        match ty with
        | none => f!"LExpr.read {repr m} {repr name} none"
        | some ty => f!"LExpr.read {repr m} {repr name} (some {repr ty})"
      | .abs m name ty e =>
        match ty with
        | none => f!"LExpr.abs {repr m} {repr name} none ({go e})"
        | some ty => f!"LExpr.abs {repr m} {repr name} (some {repr ty}) ({go e})"
      | .quant m k name ty tr e =>
        let kindStr := match k with | .all => "QuantifierKind.all" | .exist => "QuantifierKind.exist"
        match ty with
        | none => f!"LExpr.quant {repr m} {kindStr} {repr name} none ({go tr}) ({go e})"
        | some ty => f!"LExpr.quant {repr m} {kindStr} {repr name} (some {repr ty}) ({go tr}) ({go e})"
      | .app m fn e => f!"LExpr.app {repr m} ({go fn}) ({go e})"
      | .ite m c t e => f!"LExpr.ite {repr m} ({go c}) ({go t}) ({go e})"
      | .eq m e1 e2 => f!"LExpr.eq {repr m} ({go e1}) ({go e2})"
    if prec > 0 then Std.Format.paren (go e) else go e

-- Boolean equality function for LExpr
@[grind]
def LExpr.beq [BEq T.base.Metadata] [BEq T.TypeType] [BEq (Identifier T.base.IDMeta)] [BEq L] : LExpr T L → LExpr T L → Bool
  | .const m1 c1, e2 =>
    match e2 with
    | .const m2 c2 => m1 == m2 && c1 == c2
    | _ => false
  | .op m1 o1 ty1, e2 =>
    match e2 with
    | .op m2 o2 ty2 => m1 == m2 && o1 == o2 && ty1 == ty2
    | _ => false
  | .bvar m1 i1, e2 =>
    match e2 with
    | .bvar m2 i2 => m1 == m2 && i1 == i2
    | _ => false
  | .read m1 n1 ty1, e2 =>
    match e2 with
    | .read m2 n2 ty2 => m1 == m2 && n1 == n2 && ty1 == ty2
    | _ => false
  | .abs m1 name1 ty1 e1', e2 =>
    match e2 with
    | .abs m2 name2 ty2 e2' => m1 == m2 && name1 == name2 && ty1 == ty2 && LExpr.beq e1' e2'
    | _ => false
  | .quant m1 k1 name1 ty1 tr1 e1', e2 =>
    match e2 with
    | .quant m2 k2 name2 ty2 tr2 e2' =>
      m1 == m2 && k1 == k2 && name1 == name2 && ty1 == ty2 && LExpr.beq tr1 tr2 && LExpr.beq e1' e2'
    | _ => false
  | .app m1 fn1 e1', e2 =>
    match e2 with
    | .app m2 fn2 e2' => m1 == m2 && LExpr.beq fn1 fn2 && LExpr.beq e1' e2'
    | _ => false
  | .ite m1 c1 t1 e1', e2 =>
    match e2 with
    | .ite m2 c2 t2 e2' =>
      m1 == m2 && LExpr.beq c1 c2 && LExpr.beq t1 t2 && LExpr.beq e1' e2'
    | _ => false
  | .eq m1 e1a e1b, e2 =>
    match e2 with
    | .eq m2 e2a e2b => m1 == m2 && LExpr.beq e1a e2a && LExpr.beq e1b e2b
    | _ => false

instance [BEq T.base.Metadata] [BEq T.TypeType] [BEq (Identifier T.base.IDMeta)] [BEq L] : BEq (LExpr T L) where
  beq := LExpr.beq

-- First, prove that beq is sound and complete
theorem LExpr.beq_eq {T : LExprParamsT} [DecidableEq T.base.Metadata] [DecidableEq T.TypeType] [DecidableEq T.base.IDMeta] [DecidableEq L]
  (e1 e2 : LExpr T L) : LExpr.beq e1 e2 = true ↔ e1 = e2 := by
  solve_beq e1 e2

-- Now use this theorem in DecidableEq
instance instDecidableEqLExpr {T: LExprParamsT} [DecidableEq T.base.Metadata] [DecidableEq T.TypeType] [DecidableEq T.base.IDMeta] [DecidableEq L] : DecidableEq (LExpr T L) :=
  fun e1 e2 =>
    if h : LExpr.beq e1 e2 then
      isTrue (LExpr.beq_eq e1 e2 |>.mp h)
    else
      isFalse (fun heq => h (LExpr.beq_eq e1 e2 |>.mpr heq))

/-- `LExpr.beq a b`, settling pointer-equal subterms at once through Lean core's `withPtrEq`.
    Its equation with `LExpr.beq` is checked by the kernel; a proof that runs it through
    `native_decide` trusts core's pointer test (`withPtrEqUnsafe`). -/
def LExpr.beqPtr {T : LExprParamsT} [DecidableEq T.base.Metadata] [DecidableEq T.TypeType]
    [DecidableEq T.base.IDMeta] [DecidableEq L] (a b : LExpr T L) : {r : Bool // r = LExpr.beq a b} :=
  let body : Unit → {r : Bool // r = LExpr.beq a b} := fun _ =>
    -- The recursive calls sit inside `&&`, so a mismatch stops the comparison.
    match a, b with
    | .app m1 f1 x1, .app m2 f2 x2 =>
      ⟨m1 == m2 && (LExpr.beqPtr f1 f2).1 && (LExpr.beqPtr x1 x2).1, by
        rw [(LExpr.beqPtr f1 f2).2, (LExpr.beqPtr x1 x2).2]; rfl⟩
    | .eq m1 x1 y1, .eq m2 x2 y2 =>
      ⟨m1 == m2 && (LExpr.beqPtr x1 x2).1 && (LExpr.beqPtr y1 y2).1, by
        rw [(LExpr.beqPtr x1 x2).2, (LExpr.beqPtr y1 y2).2]; rfl⟩
    | .ite m1 c1 t1 f1, .ite m2 c2 t2 f2 =>
      ⟨m1 == m2 && (LExpr.beqPtr c1 c2).1 && (LExpr.beqPtr t1 t2).1 && (LExpr.beqPtr f1 f2).1, by
        rw [(LExpr.beqPtr c1 c2).2, (LExpr.beqPtr t1 t2).2, (LExpr.beqPtr f1 f2).2]; rfl⟩
    | .abs m1 n1 ty1 b1, .abs m2 n2 ty2 b2 =>
      ⟨m1 == m2 && n1 == n2 && ty1 == ty2 && (LExpr.beqPtr b1 b2).1, by
        rw [(LExpr.beqPtr b1 b2).2]; rfl⟩
    | .quant m1 k1 n1 ty1 tr1 b1, .quant m2 k2 n2 ty2 tr2 b2 =>
      ⟨m1 == m2 && k1 == k2 && n1 == n2 && ty1 == ty2 && (LExpr.beqPtr tr1 tr2).1 &&
          (LExpr.beqPtr b1 b2).1, by
        rw [(LExpr.beqPtr tr1 tr2).2, (LExpr.beqPtr b1 b2).2]; rfl⟩
    | a, b => ⟨LExpr.beq a b, rfl⟩
  ⟨withPtrEq a b (fun u => (body u).1)
      (fun h => by rw [(body ()).2, h]; exact (LExpr.beq_eq b b).mpr rfl),
   (body ()).2⟩

/-- `DecidableEq (LExpr T L)` through `LExpr.beqPtr`; the compiled code of `instDecidableEqLExpr`,
    so `native_decide` on an `LExpr` equality trusts core's `withPtrEqUnsafe`. -/
def LExpr.decEqPtr {T : LExprParamsT} [DecidableEq T.base.Metadata] [DecidableEq T.TypeType]
    [DecidableEq T.base.IDMeta] [DecidableEq L] : DecidableEq (LExpr T L) :=
  fun e1 e2 =>
    let r := LExpr.beqPtr e1 e2
    if h : r.1 then
      isTrue (LExpr.beq_eq e1 e2 |>.mp (by rw [← r.2]; exact h))
    else
      isFalse (fun heq => h (by rw [r.2]; exact LExpr.beq_eq e1 e2 |>.mpr heq))

/-- The compiled code of `instDecidableEqLExpr` is `LExpr.decEqPtr`. -/
@[csimp] theorem instDecidableEqLExpr_eq_decEqPtr :
    @instDecidableEqLExpr = @LExpr.decEqPtr := by
  funext T L _ _ _ _ a b
  exact Subsingleton.elim _ _

/-- Expressions whose locations are identifiers, as in Core. -/
abbrev LExprId (T : LExprParamsT) : Type := LExpr T (Identifier T.base.IDMeta)

/-- Expressions of Core-style parameters `T.mono`, with the identifier type written without
projections through the parameter structure, so that `simp` lemmas about them index stably. -/
abbrev LExprM (T : LExprParams) : Type := LExpr T.mono (Identifier T.IDMeta)

/-- As `LExprM`, for parameters with an arbitrary type annotation type `G`. -/
abbrev LExprG (T : LExprParams) (G : Type) : Type := LExpr ⟨T, G⟩ (Identifier T.IDMeta)

/-- Runtime implementation of `beqIgnoringMetadataFast`, with a pointer-equality
    fast path at every recursion level. Its arms mirror the pure
    `beqIgnoringMetadata` below, and returning `true` on a pointer hit is correct
    because a pointer hit means the two nodes are the same object and
    `beqIgnoringMetadata` is reflexive (`beqIgnoringMetadata_refl`, which needs the
    `LawfulBEq` instances this definition carries). The fast path settles in
    `O(DAG)` the common case where two occurrences of a subterm differ only in a
    root metadata node and share every child, where the plain structural compare
    would recurse the whole shared DAG as a `2^n` logical tree. It is not checked by
    the kernel: a proof that runs it through `native_decide` or `ofReduceBool` trusts
    it. -/
unsafe def LExpr.beqIgnoringMetadataUnsafe [BEq T.TypeType] [LawfulBEq T.TypeType]
    [BEq (Identifier T.base.IDMeta)] [LawfulBEq (Identifier T.base.IDMeta)] [BEq L] [LawfulBEq L] :
    LExpr T L → LExpr T L → Bool
  | a, b =>
    if ptrEq a b then true else
    match a, b with
    | .const _ c1, .const _ c2 => c1 == c2
    | .op _ o1 ty1, .op _ o2 ty2 => o1 == o2 && ty1 == ty2
    | .bvar _ i1, .bvar _ i2 => i1 == i2
    | .read _ n1 ty1, .read _ n2 ty2 => n1 == n2 && ty1 == ty2
    | .abs _ n1 ty1 e1, .abs _ n2 ty2 e2 =>
      n1 == n2 && ty1 == ty2 && beqIgnoringMetadataUnsafe e1 e2
    | .quant _ k1 n1 ty1 tr1 e1, .quant _ k2 n2 ty2 tr2 e2 =>
      k1 == k2 && n1 == n2 && ty1 == ty2 &&
        beqIgnoringMetadataUnsafe tr1 tr2 && beqIgnoringMetadataUnsafe e1 e2
    | .app _ f1 a1, .app _ f2 a2 =>
      beqIgnoringMetadataUnsafe f1 f2 && beqIgnoringMetadataUnsafe a1 a2
    | .ite _ c1 t1 e1, .ite _ c2 t2 e2 =>
      beqIgnoringMetadataUnsafe c1 c2 && beqIgnoringMetadataUnsafe t1 t2 && beqIgnoringMetadataUnsafe e1 e2
    | .eq _ a1 b1, .eq _ a2 b2 => beqIgnoringMetadataUnsafe a1 a2 && beqIgnoringMetadataUnsafe b1 b2
    | _, _ => false

/-- Structural equality that ignores the metadata on every node. It decides the
same relation as `eqModuloMeta` (equality of the metadata-erased expressions)
without building erased copies of its arguments, which matters for passes such
as CSE that compare many large, shared terms. -/
def LExpr.beqIgnoringMetadata [BEq T.TypeType] [BEq (Identifier T.base.IDMeta)] [BEq L] :
    LExpr T L → LExpr T L → Bool
  | .const _ c1, .const _ c2 => c1 == c2
  | .op _ o1 ty1, .op _ o2 ty2 => o1 == o2 && ty1 == ty2
  | .bvar _ i1, .bvar _ i2 => i1 == i2
  | .read _ n1 ty1, .read _ n2 ty2 => n1 == n2 && ty1 == ty2
  | .abs _ n1 ty1 e1, .abs _ n2 ty2 e2 =>
    n1 == n2 && ty1 == ty2 && beqIgnoringMetadata e1 e2
  | .quant _ k1 n1 ty1 tr1 e1, .quant _ k2 n2 ty2 tr2 e2 =>
    k1 == k2 && n1 == n2 && ty1 == ty2 &&
      beqIgnoringMetadata tr1 tr2 && beqIgnoringMetadata e1 e2
  | .app _ f1 a1, .app _ f2 a2 => beqIgnoringMetadata f1 f2 && beqIgnoringMetadata a1 a2
  | .ite _ c1 t1 e1, .ite _ c2 t2 e2 =>
    beqIgnoringMetadata c1 c2 && beqIgnoringMetadata t1 t2 && beqIgnoringMetadata e1 e2
  | .eq _ a1 b1, .eq _ a2 b2 => beqIgnoringMetadata a1 a2 && beqIgnoringMetadata b1 b2
  | _, _ => false

/-- The `@[implemented_by]` form of `beqIgnoringMetadata` that CSE uses, where the
    pointer fast path matters. Logically it *is* `beqIgnoringMetadata` (its body
    calls it), so every fact about it transfers; its runtime is
    `beqIgnoringMetadataUnsafe`. -/
@[implemented_by LExpr.beqIgnoringMetadataUnsafe]
def LExpr.beqIgnoringMetadataFast {T : LExprParamsT} [BEq T.TypeType] [LawfulBEq T.TypeType]
    [BEq (Identifier T.base.IDMeta)] [LawfulBEq (Identifier T.base.IDMeta)] [BEq L] [LawfulBEq L] (a b : LExpr T L) : Bool :=
  LExpr.beqIgnoringMetadata a b

def LExpr.noTrigger {T : LExprParamsT} {L : Type} (m : T.base.Metadata) : LExpr T L := .bvar m 0
def LExpr.allTr {T : LExprParamsT} {L : Type} (m : T.base.Metadata) (name : String) (ty : Option T.TypeType) := @LExpr.quant T L m .all name ty
def LExpr.all {T : LExprParamsT} {L : Type} (m : T.base.Metadata) (name : String) (ty : Option T.TypeType) := @LExpr.quant T L m .all name ty (LExpr.noTrigger m)
def LExpr.existTr {T : LExprParamsT} {L : Type} (m : T.base.Metadata) (name : String) (ty : Option T.TypeType) := @LExpr.quant T L m .exist name ty
def LExpr.exist {T : LExprParamsT} {L : Type} (m : T.base.Metadata) (name : String) (ty : Option T.TypeType) := @LExpr.quant T L m .exist name ty (LExpr.noTrigger m)

@[expose, match_pattern]
def LExpr.intConst (m : T.base.Metadata) (n: Int) : LExpr T L := .const m <| LConst.intConst n
@[expose, match_pattern]
def LExpr.strConst (m : T.base.Metadata) (s: Strata.SmtStr) : LExpr T L :=
  .const m <| LConst.strConst .smt s

/-- The string constant `s` of carrier `c`. -/
@[expose, match_pattern]
def LExpr.strConstOf (m : T.base.Metadata) (c : Strata.Str.Carrier) (s : Strata.Str.StrOf c) :
    LExpr T L := .const m <| LConst.strConst c s

/-- The string constant of a Lean string known to be in SMT-LIB's alphabet (no code point at or
    above `0x30000`), such as a literal the code writes. Not for input: use
    `Strata.SmtStr.ofString?` and fail on `none`. -/
@[expose]
def LExpr.strConst! (m : T.base.Metadata) (s: String) : LExpr T L :=
  .const m <| LConst.strConst .smt (Strata.SmtStr.ofString! s)
@[expose, match_pattern]
def LExpr.rationalConst (m : T.base.Metadata) (r: Rat) : LExpr T L := .const m <| LConst.rationalConst r
@[expose, match_pattern]
def LExpr.bitvecConst (m : T.base.Metadata) (n: Nat) (b: BitVec n) : LExpr T L := .const m <| LConst.bitvecConst n b
@[expose, match_pattern]
def LExpr.boolConst (m : T.base.Metadata) (b: Bool) : LExpr T L := .const m <| LConst.boolConst b

abbrev LExpr.absUntyped {T : LExprParamsT} {L : Type} (m : T.base.Metadata) := @LExpr.abs T L m ""  .none
abbrev LExpr.allUntypedTr {T : LExprParamsT} {L : Type} (m : T.base.Metadata) := @LExpr.quant T L m .all "" .none
abbrev LExpr.allUntyped {T : LExprParamsT} {L : Type} (m : T.base.Metadata) := @LExpr.quant T L m .all "" .none (LExpr.noTrigger m)
abbrev LExpr.existUntypedTr {T : LExprParamsT} {L : Type} (m : T.base.Metadata) := @LExpr.quant T L m .exist "" .none
abbrev LExpr.existUntyped {T : LExprParamsT} {L : Type} (m : T.base.Metadata) := @LExpr.quant T L m .exist "" .none (LExpr.noTrigger m)

/--
A "have" binding `have x = value in body` is syntactic sugar for applying the
abstraction `λ x. body` to `value`. It introduces no new AST node: it desugars
to the corresponding `abs`/`app`, with `name` kept as the abstraction's pretty
name and `ty` the (optional) annotation on the bound variable. As with the other
binders, `body` refers to the bound value positionally (i.e., via `bvar 0`).
-/
def LExpr.mkHave {T : LExprParamsT} (m : T.base.Metadata) (name : String)
    (ty : Option T.TypeType) (value body : LExpr T L) : LExpr T L :=
  .app m (.abs m name ty body) value

/--
A type ascription `(e : ty)` is the identity on `e` with its bound variable
annotated `ty`, `(λ x : ty. x) e`. It introduces no new AST node: the binder
annotation makes type inference unify the type of `e` with `ty`, which fixes
type parameters of `e` that nothing else determines.
-/
def LExpr.mkAscription {T : LExprParamsT} {L : Type} (m : T.base.Metadata) (ty : T.TypeType)
    (e : LExpr T L) : LExpr T L :=
  LExpr.mkHave m LExpr.ascriptionBinder (some ty) e (.bvar m 0)

/-- Whether `f` is the identity abstraction `λ x : ty. x` that `LExpr.mkAscription` applies.
    A written abstraction with the same binder name and body is an identity too, so erasing it
    keeps its meaning. -/
@[expose] def LExpr.isAscriptionHead {T : LExprParamsT} {L : Type} : LExpr T L → Bool
  | .abs _ n (some _) (.bvar _ 0) => n == LExpr.ascriptionBinder
  | _ => false

/-- The expression and type of an ascription built by `LExpr.mkAscription`, or `none` for any
    other expression. -/
def LExpr.ascription? {T : LExprParamsT} {L : Type} : LExpr T L → Option (LExpr T L × T.TypeType)
  | .app _ f e =>
    match f with
    | .abs _ _ (some ty) _ => if f.isAscriptionHead then some (e, ty) else none
    | _ => none
  | _ => none

/-- The type ascriptions `(e' : ty)` of `e`, outermost first, as pairs `(e', ty)`. -/
def LExpr.ascriptions {T : LExprParamsT} {L : Type} : LExpr T L → List (LExpr T L × T.TypeType)
  | .app m f a =>
    let inner := f.ascriptions ++ a.ascriptions
    match (LExpr.app m f a).ascription? with
    | some p => p :: inner
    | none => inner
  | .abs _ _ _ b => b.ascriptions
  | .quant _ _ _ _ tr b => tr.ascriptions ++ b.ascriptions
  | .ite _ c t f => c.ascriptions ++ t.ascriptions ++ f.ascriptions
  | .eq _ a b => a.ascriptions ++ b.ascriptions
  | _ => []

/-- `e` with every ascription `(e' : ty)` replaced by `e'`. Once type inference has fixed the
    instances inside `e'`, the identity around it has no further use. -/
@[expose] def LExpr.eraseAscriptions {T : LExprParamsT} {L : Type} : LExpr T L → LExpr T L
  | .const m c => .const m c
  | .op m o ty => .op m o ty
  | .bvar m i => .bvar m i
  | .read m x ty => .read m x ty
  | .app m f a =>
    if f.isAscriptionHead then a.eraseAscriptions
    else .app m f.eraseAscriptions a.eraseAscriptions
  | .abs m name ty b => .abs m name ty b.eraseAscriptions
  | .quant m qk name ty tr b => .quant m qk name ty tr.eraseAscriptions b.eraseAscriptions
  | .ite m c t f => .ite m c.eraseAscriptions t.eraseAscriptions f.eraseAscriptions
  | .eq m a b => .eq m a.eraseAscriptions b.eraseAscriptions

/-- Whether `e` contains a type ascription, that is, whether `e.ascriptions` is nonempty. -/
def LExpr.hasAscription {T : LExprParamsT} {L : Type} : LExpr T L → Bool
  | .app _ f a => f.isAscriptionHead || f.hasAscription || a.hasAscription
  | .abs _ _ _ b => b.hasAscription
  | .quant _ _ _ _ tr b => tr.hasAscription || b.hasAscription
  | .ite _ c t f => c.hasAscription || t.hasAscription || f.hasAscription
  | .eq _ a b => a.hasAscription || b.hasAscription
  | _ => false

@[simp, expose]
def LExpr.sizeOf: LExpr T L → Nat
  | LExpr.abs _ _ _ e => 2 + sizeOf e
  | LExpr.quant _ _ _ _ tr e => 3 + sizeOf e + sizeOf tr
  | LExpr.app _ fn e => 3 + sizeOf fn + sizeOf e
  | LExpr.ite _ c t e => 4 + sizeOf c + sizeOf t + sizeOf e
  | LExpr.eq _ e1 e2 => 3 + sizeOf e1 + sizeOf e2
  | _ => 1

/--
The sort a constant declares: the sort of a primitive constant, `Map k v` or
`Sequence a` for a collection literal, whatever its elements are, and the sort of a datatype
value. -/
@[expose]
def LConst.sort : LConst → LSort
  | .intConst _ => .int
  | .strConst c _ => .strOf c
  | .bitvecConst n _ => .bitvec n
  | .rationalConst _ => .real
  | .boolConst _ => .bool
  | .mapConst k v _ _ => .map k v
  | .sequenceConst a _ => .seq a
  | .dataConst _ _ s _ => s

mutual
/-- A constant is well typed when every element of every collection literal in it
has the sort its literal declares for it (and is itself well typed), and every datatype value in
it has a datatype sort (`LSort.isDataSort`) and one well-typed argument of each of its argument
sorts. Primitive constants are always well typed. -/
@[expose]
def LConst.wt : LConst → Bool
  | .intConst _ | .strConst _ _ | .rationalConst _ | .bitvecConst _ _ | .boolConst _ => true
  | .mapConst k v d ⟨es⟩ => d.wt && decide (d.sort = v) && LConst.wtEntries k v es
  | .sequenceConst a ⟨es⟩ => LConst.wtElems a es
  | .dataConst _ as s ⟨es⟩ => s.isDataSort && LConst.wtArgs as es
/-- Every entry of a map literal is well typed at key sort `k` and value sort `v`. -/
@[expose]
def LConst.wtEntries (k v : LSort) : List (LConst × LConst) → Bool
  | [] => true
  | (a, b) :: rest =>
    a.wt && decide (a.sort = k) && b.wt && decide (b.sort = v) && LConst.wtEntries k v rest
/-- Every element of a sequence literal is well typed at sort `s`. -/
@[expose]
def LConst.wtElems (s : LSort) : List LConst → Bool
  | [] => true
  | a :: rest => a.wt && decide (a.sort = s) && LConst.wtElems s rest
/-- The arguments of a datatype value are well typed at the argument sorts `ss`: one argument of
each sort, in order. -/
@[expose]
def LConst.wtArgs : List LSort → List LConst → Bool
  | [], [] => true
  | s :: ss, a :: rest => a.wt && decide (a.sort = s) && LConst.wtArgs ss rest
  | _, _ => false
end

mutual
/-- The number of constants a constant is built from: itself and, for a collection literal,
those of its default, keys, values and elements, and for a datatype value those of its
arguments. -/
@[expose]
def LConst.size : LConst → Nat
  | .intConst _ | .strConst _ _ | .rationalConst _ | .bitvecConst _ _ | .boolConst _ => 1
  | .mapConst _ _ d ⟨es⟩ => 1 + d.size + LConst.sizeEntries es
  | .sequenceConst _ ⟨es⟩ => 1 + LConst.sizeElems es
  | .dataConst _ _ _ ⟨es⟩ => 1 + LConst.sizeElems es
/-- The number of constants the keys and values of map entries are built from. -/
@[expose]
def LConst.sizeEntries : List (LConst × LConst) → Nat
  | [] => 0
  | (a, b) :: rest => a.size + b.size + LConst.sizeEntries rest
/-- The number of constants the elements of a sequence are built from. -/
@[expose]
def LConst.sizeElems : List LConst → Nat
  | [] => 0
  | a :: rest => a.size + LConst.sizeElems rest
end

mutual
/-- Whether a constant is or contains a datatype value (`LConst.dataConst`). -/
@[expose]
def LConst.hasData : LConst → Bool
  | .intConst _ | .strConst _ _ | .rationalConst _ | .bitvecConst _ _ | .boolConst _ => false
  | .mapConst _ _ d ⟨es⟩ => d.hasData || LConst.hasDataEntries es
  | .sequenceConst _ ⟨es⟩ => LConst.hasDataElems es
  | .dataConst .. => true
/-- Whether a key or value of map entries is or contains a datatype value. -/
@[expose]
def LConst.hasDataEntries : List (LConst × LConst) → Bool
  | [] => false
  | (a, b) :: rest => a.hasData || b.hasData || LConst.hasDataEntries rest
/-- Whether an element of a sequence is or contains a datatype value. -/
@[expose]
def LConst.hasDataElems : List LConst → Bool
  | [] => false
  | a :: rest => a.hasData || LConst.hasDataElems rest
end

mutual
/-- Whether a constant is or contains a map literal (`LConst.mapConst`). Two literals that hold
no map literal and no datatype value have the same value only if they are the same literal, so
the evaluators compare such literals syntactically. -/
@[expose]
def LConst.hasMapLit : LConst → Bool
  | .intConst _ | .strConst _ _ | .rationalConst _ | .bitvecConst _ _ | .boolConst _ => false
  | .mapConst .. => true
  | .sequenceConst _ ⟨es⟩ => LConst.hasMapLitElems es
  | .dataConst _ _ _ ⟨es⟩ => LConst.hasMapLitElems es
/-- Whether an element of a sequence is or contains a map literal. -/
@[expose]
def LConst.hasMapLitElems : List LConst → Bool
  | [] => false
  | a :: rest => a.hasMapLit || LConst.hasMapLitElems rest
end

mutual
/-- The operators of the datatype values in a constant, each with the sort of its value
(`LSort.mkArrow sort argSorts`). A constant's denotation reads the operator interpretation only
at these. -/
@[expose]
def LConst.dataOps : LConst → List (String × LSort)
  | .intConst _ | .strConst _ _ | .rationalConst _ | .bitvecConst _ _ | .boolConst _ => []
  | .mapConst _ _ d ⟨es⟩ => d.dataOps ++ LConst.dataOpsEntries es
  | .sequenceConst _ ⟨es⟩ => LConst.dataOpsElems es
  | .dataConst n as s ⟨es⟩ => (n, LSort.mkArrow s as) :: LConst.dataOpsElems es
/-- The operators of the datatype values in the keys and values of map entries. -/
@[expose]
def LConst.dataOpsEntries : List (LConst × LConst) → List (String × LSort)
  | [] => []
  | (a, b) :: rest => a.dataOps ++ b.dataOps ++ LConst.dataOpsEntries rest
/-- The operators of the datatype values in the elements of a sequence. -/
@[expose]
def LConst.dataOpsElems : List LConst → List (String × LSort)
  | [] => []
  | a :: rest => a.dataOps ++ LConst.dataOpsElems rest
end

/--
Get type of a constant `c`.

A collection literal or datatype value that is not well typed (`LConst.wt`) has type
`bool` (and denotes `false`). This keeps `ty` total and every typed constant denotable: an
element of the wrong sort has no value of the sort its literal declares, and that
sort need not have any value at all. Such a literal is a type error wherever a
collection is expected.
-/
@[expose]
def LConst.ty (c: LConst) : LMonoTy :=
  match c with
  | .intConst _ => .int
  | .strConst c _ => .strOf c
  | .bitvecConst n _ => .bitvec n
  | .rationalConst _ => .real
  | .boolConst _ => .bool
  | .mapConst k v d es =>
    cond (LConst.mapConst k v d es).wt (.tcons "Map" [k.toMonoTy, v.toMonoTy]) .bool
  | .sequenceConst a es =>
    cond (LConst.sequenceConst a es).wt (.tcons "Sequence" [a.toMonoTy]) .bool
  | .dataConst n as s es => cond (LConst.dataConst n as s es).wt s.toMonoTy .bool

/--
Get type name of a constant `c` (e.g. "int"): for a datatype value, the type constructor of its
sort.
-/
def LConst.tyName (c: LConst) : String :=
  match c with
  | .intConst _ => "int"
  | .strConst c _ => strTyName c
  | .bitvecConst _ _ => "bitvec"
  | .rationalConst _ => "real"
  | .boolConst _ => "bool"
  | .mapConst .. => "Map"
  | .sequenceConst .. => "Sequence"
  | .dataConst _ _ (.tcons n _) _ => n
  | .dataConst _ _ (.bitvec _) _ => "bitvec"

/--
Get type name of a constant `c` as a Format (e.g. "Integers")
-/
def LConst.tyNameFormat (c: LConst) : Format :=
  match c with
  | .intConst _ => f!"Integers"
  | .strConst .smt _ => f!"Strings"
  | .strConst c _ => f!"Strings ({strTyName c})"
  | .bitvecConst n _ => f!"Bit vectors of size {n}"
  | .rationalConst _ => f!"Reals"
  | .boolConst _ => f!"Booleans"
  | .mapConst .. => f!"Maps"
  | .sequenceConst .. => f!"Sequences"
  | .dataConst .. => f!"Datatype values"

/-- Whether syntactic inequality of `c` with another constant of the same type
implies semantic inequality: `c` is well typed, its sort has no `Map`, and it holds no datatype
value (`LConst.hasData`). -/
@[expose]
def LConst.eqDecidable (c : LConst) : Bool :=
  c.wt && !c.sort.hasMap && !c.hasData

/-- Whether `c` is a primitive literal (Boolean, integer, rational, string or
bit-vector), not a map or sequence literal or a datatype value. -/
@[expose]
def LConst.isPrimitive : LConst → Bool
  | .mapConst .. => false
  | .sequenceConst .. => false
  | .dataConst .. => false
  | _ => true

/-- Decide the equality of two constants of the same type: equal constants are
equal, and different ones are different when both are `LConst.eqDecidable`;
otherwise `none`. -/
@[expose]
def LConst.eql (c1 c2 : LConst) : Option Bool :=
  if c1 == c2 then some true
  else if c1.eqDecidable && c2.eqDecidable then some false
  else none

/-- The entries of a map literal with default `dflt` after setting key `k` to `v`.
If the entries have distinct keys, so does the result. Keys are
compared syntactically ("distinct" means syntactically distinct), so this is the update
of the map the literal denotes only for a key `k` holding no map literal (`LConst.hasMapLit`)
and no datatype value (`LConst.hasData`). An entry
set to the default is dropped only when the value has no datatype value (`LConst.hasData`): the
decision is syntactic. -/
@[expose]
def LConst.mapUpdate (dflt : LConst) (es : Array (LConst × LConst)) (k v : LConst) :
    Array (LConst × LConst) :=
  let es := es.filter (fun e => e.1 != k)
  if v = dflt ∧ v.hasData = false then es else es.push (k, v)

/-- The value a map literal with default `dflt` and entries `es` gives key `k`:
the value of the first entry with key `k`, else `dflt`. Keys are compared
syntactically, so this is the value of the map the literal denotes only for a key `k` holding no
map literal (`LConst.hasMapLit`) and no datatype value (`LConst.hasData`). -/
@[expose]
def LConst.mapSelect (dflt : LConst) (es : Array (LConst × LConst)) (k : LConst) : LConst :=
  match es.find? (fun e => e.1 == k) with
  | some e => e.2
  | none => dflt

---------------------------------------------------------------------

namespace LExpr

instance (T : LExprParamsT) (L : Type) [Inhabited T.base.Metadata] : Inhabited (LExpr T L) where
  default := .boolConst default false

/-- The variables an expression names, in syntax order: those of the locations it reads and those
of the expressions inside them. -/
@[expose]
def LExpr.getVars {T : LExprParamsT} {L I : Type} [LocShape T L I] [LawfulLocShape T L I]
    (e : LExpr T L) : List (Identifier I) := match e with
  | .const _ _ => [] | .bvar _ _ => [] | .op _ _ _ => []
  | .read m l ty => LocShape.vars (T := T) l ++
      (LocShape.children (T := T) (I := I) l).attach.flatMap
        (fun p => have := LExpr.rank_lt_read m l ty p; LExpr.getVars p.1)
  | .abs _ _ _ e' => LExpr.getVars e'
  | .quant _ _ _ _ tr' e' => LExpr.getVars tr' ++ LExpr.getVars e'
  | .app _ e1 e2 => LExpr.getVars e1 ++ LExpr.getVars e2
  | .ite _ c t e => LExpr.getVars c ++ LExpr.getVars t ++ LExpr.getVars e
  | .eq _ e1 e2 => LExpr.getVars e1 ++ LExpr.getVars e2
termination_by LExpr.rank (I := I) e
decreasing_by all_goals first | assumption | (simp only [LExpr.rank]; omega)

attribute [simp] Lambda.LExpr.LExpr.getVars

@[expose]
def getOps {T : LExprParamsT} {L I : Type} [LocShape T L I] [LawfulLocShape T L I]
    (e : LExpr T L) : List (Identifier T.base.IDMeta) := match e with
  | .op _ name _ => [name]
  | .const _ _ => [] | .bvar _ _ => []
  | .read m l ty =>
      (LocShape.children (T := T) (I := I) l).attach.flatMap
        (fun p => have := LExpr.rank_lt_read m l ty p; getOps (I := I) p.1)
  | .abs _ _ _ e' => getOps (I := I) e'
  | .quant _ _ _ _ tr e' => getOps (I := I) tr ++ getOps (I := I) e'
  | .app _ e1 e2 => getOps (I := I) e1 ++ getOps (I := I) e2
  | .ite _ c t e => getOps (I := I) c ++ getOps (I := I) t ++ getOps (I := I) e
  | .eq _ e1 e2 => getOps (I := I) e1 ++ getOps (I := I) e2
termination_by LExpr.rank (I := I) e
decreasing_by all_goals first | assumption | (simp only [LExpr.rank]; omega)

attribute [simp] Lambda.LExpr.getOps

/-- The constants occurring in an expression, in syntax order. -/
@[expose]
def getConsts {T : LExprParamsT} {L I : Type} [LocShape T L I] [LawfulLocShape T L I]
    (e : LExpr T L) : List LConst :=
  match e with
  | .const _ c => [c]
  | .bvar _ _ | .op _ _ _ => []
  | .read m l ty =>
      (LocShape.children (T := T) (I := I) l).attach.flatMap
        (fun p => have := LExpr.rank_lt_read m l ty p; getConsts (I := I) p.1)
  | .abs _ _ _ body => getConsts (I := I) body
  | .quant _ _ _ _ tr body => getConsts (I := I) tr ++ getConsts (I := I) body
  | .app _ fn arg => getConsts (I := I) fn ++ getConsts (I := I) arg
  | .ite _ c t f => getConsts (I := I) c ++ getConsts (I := I) t ++ getConsts (I := I) f
  | .eq _ e1 e2 => getConsts (I := I) e1 ++ getConsts (I := I) e2
termination_by LExpr.rank (I := I) e
decreasing_by all_goals first | assumption | (simp only [LExpr.rank]; omega)

attribute [simp] Lambda.LExpr.getConsts

/-- `e` with each quantifier trigger that satisfies `p` replaced by no trigger (`noTrigger m`).
    Triggers themselves are not walked. -/
@[expose]
def dropTriggers {L : Type} (p : LExpr T L → Bool) (m : T.base.Metadata) : LExpr T L → LExpr T L
  | .quant md k n ty tr b =>
    .quant md k n ty (if p tr then LExpr.noTrigger m else tr) (dropTriggers p m b)
  | .app md f a => .app md (dropTriggers p m f) (dropTriggers p m a)
  | .abs md n ty b => .abs md n ty (dropTriggers p m b)
  | .ite md c t f => .ite md (dropTriggers p m c) (dropTriggers p m t) (dropTriggers p m f)
  | .eq md a b => .eq md (dropTriggers p m a) (dropTriggers p m b)
  | e => e

def getFVarName? {T : LExprParamsT} {L I : Type} [LocShape T L I] (e : LExpr T L) :
    Option (Identifier I) :=
  match e with
  | .read _ l _ => LocShape.toVar? (T := T) l
  | _ => none

/-- Collect all free variable identifiers in an expression. -/
def collectFvarNames {T : LExprParamsT} {L I : Type} [LocShape T L I] [LawfulLocShape T L I] :
    LExpr T L → List (Identifier I)
  | .read m l ty => LocShape.vars (T := T) l ++
      (LocShape.children (T := T) (I := I) l).attach.flatMap
        (fun p => have := LExpr.rank_lt_read m l ty p; collectFvarNames p.1)
  | .abs _ _ _ e => collectFvarNames e
  | .quant _ _ _ _ tr e => collectFvarNames tr ++ collectFvarNames e
  | .app _ e1 e2 => collectFvarNames e1 ++ collectFvarNames e2
  | .ite _ c t e => collectFvarNames c ++ collectFvarNames t ++ collectFvarNames e
  | .eq _ e1 e2 => collectFvarNames e1 ++ collectFvarNames e2
  | _ => []
termination_by e => LExpr.rank (I := I) e
decreasing_by all_goals first | assumption | (simp only [LExpr.rank]; omega)

attribute [simp] Lambda.LExpr.collectFvarNames

/-- Collects type variables from user-written binder annotations (abs/quant only). Used to rule out unbound type variables in `FunctionType.lean`.
    fvar/op annotations are excluded because they carry type variables from
    external declarations unrelated to the current expression's typeArgs.

    For `.op`: function references carry the callee's own type parameters. E.g.:
      ```
      function g<U>(x: U): U { x }
      function f<T>(y: T): T { g(y) }
      ```
      After translation, `f`'s body contains `.op () "g" (some (arrow (ftvar "U") (ftvar "U")))`, but "U" should not be considered unbound here,
      merely not-yet-resolved.
      The same applies to datatype destructors (e.g. `List.head` carries `(arrow (list T) T)`
      where T is from the datatype declaration).

    For `.read`: references to variables from an enclosing scope carry that scope's type
    parameters. E.g.:
      ```
      procedure p<V>(x: V) (z: V) {
        function g<T>(y: T): T { if x == z then y else y }
        g(0);
      }
      ```
      Here `x` and `z` appear as `.read` with type annotation `(ftvar "V")`.
      "V" is not unbound here either, since it is fixed from the outer context.-/
def tyVarsOfBinderAnnotations (e : LExprId ⟨⟨M, IDMeta⟩, LMonoTy⟩) : Std.HashSet TyIdentifier :=
  match e with
  | .read _ _ (some _) => {}
  | .read _ _ none => {}
  | .op _ _ (some _) => {}
  | .op _ _ none => {}
  | .const _ _ => {}
  | .bvar _ _ => {}
  | .abs _ _ (some ty) body => LMonoTy.freeVars ty |>.foldl .insert (tyVarsOfBinderAnnotations body)
  | .abs _ _ none body => tyVarsOfBinderAnnotations body
  | .quant _ _ _ (some ty) tr body =>
    LMonoTy.freeVars ty |>.foldl .insert (tyVarsOfBinderAnnotations tr |>.union (tyVarsOfBinderAnnotations body))
  | .quant _ _ _ none tr body => (tyVarsOfBinderAnnotations tr).union (tyVarsOfBinderAnnotations body)
  | .app _ e1 e2 => (tyVarsOfBinderAnnotations e1).union (tyVarsOfBinderAnnotations e2)
  | .ite _ c t f => (tyVarsOfBinderAnnotations c).union ((tyVarsOfBinderAnnotations t).union (tyVarsOfBinderAnnotations f))
  | .eq _ e1 e2 => (tyVarsOfBinderAnnotations e1).union (tyVarsOfBinderAnnotations e2)

/-- Checks if the expression contains a lambda abstraction anywhere. -/
def hasAbs {T : LExprParamsT} {L I : Type} [LocShape T L I] [LawfulLocShape T L I] :
    LExpr T L → Bool
  | .abs _ _ _ _ => true
  | .app _ e1 e2 => hasAbs (I := I) e1 || hasAbs (I := I) e2
  | .quant _ _ _ _ tr e => hasAbs (I := I) tr || hasAbs (I := I) e
  | .ite _ c t e => hasAbs (I := I) c || hasAbs (I := I) t || hasAbs (I := I) e
  | .eq _ e1 e2 => hasAbs (I := I) e1 || hasAbs (I := I) e2
  | .const _ _ => false
  | .op _ _ _ => false
  | .bvar _ _ => false
  | .read m l ty =>
      (LocShape.children (T := T) (I := I) l).attach.any
        (fun p => have := LExpr.rank_lt_read m l ty p; hasAbs (I := I) p.1)
termination_by e => LExpr.rank (I := I) e
decreasing_by all_goals first | assumption | (simp only [LExpr.rank]; omega)

attribute [simp] Lambda.LExpr.hasAbs

/-- Checks if the expression contains a quantifier anywhere. -/
def hasQuant {T : LExprParamsT} {L I : Type} [LocShape T L I] [LawfulLocShape T L I] :
    LExpr T L → Bool
  | .quant .. => true
  | .abs _ _ _ e => hasQuant (I := I) e
  | .app _ e1 e2 => hasQuant (I := I) e1 || hasQuant (I := I) e2
  | .ite _ c t e => hasQuant (I := I) c || hasQuant (I := I) t || hasQuant (I := I) e
  | .eq _ e1 e2 => hasQuant (I := I) e1 || hasQuant (I := I) e2
  | .const _ _ => false
  | .op _ _ _ => false
  | .bvar _ _ => false
  | .read m l ty =>
      (LocShape.children (T := T) (I := I) l).attach.any
        (fun p => have := LExpr.rank_lt_read m l ty p; hasQuant (I := I) p.1)
termination_by e => LExpr.rank (I := I) e
decreasing_by all_goals first | assumption | (simp only [LExpr.rank]; omega)

def isConst {T : LExprParamsT} (e : LExpr T L) : Bool :=
  match e with
  | .const _ _ => true
  | _ => false

/-- The literals of `args`, when every argument is a constant. -/
@[expose] def constArgs? {T : LExprParamsT} : List (LExpr T L) → Option (List LConst)
  | [] => some []
  | .const _ c :: rest => (constArgs? rest).map (c :: ·)
  | _ :: _ => none

def isOp (e : LExpr T L) : Bool :=
  match e with
  | .op _ _ _ => true
  | _ => false

/-- Check if an expression is a leaf node (const, bvar, fvar, or op). -/
def isLeaf {T : LExprParamsT} (e : LExpr T L) : Bool :=
  match e with
  | .const _ _ | .bvar _ _ | .read _ _ _ | .op _ _ _ => true
  | _ => false

/-- Check if an expression contains bound variables. -/
def hasBVar {T : LExprParamsT} {L I : Type} [LocShape T L I] [LawfulLocShape T L I] :
    LExpr T L → Bool
  | .bvar _ _ => true
  | .const _ _ | .op _ _ _ => false
  | .read m l ty =>
      (LocShape.children (T := T) (I := I) l).attach.any
        (fun p => have := LExpr.rank_lt_read m l ty p; hasBVar (I := I) p.1)
  | .app _ fn arg => hasBVar (I := I) fn || hasBVar (I := I) arg
  | .ite _ c t f => hasBVar (I := I) c || hasBVar (I := I) t || hasBVar (I := I) f
  | .eq _ e1 e2 => hasBVar (I := I) e1 || hasBVar (I := I) e2
  | .abs _ _ _ body => hasBVar (I := I) body
  | .quant _ _ _ _ tr body => hasBVar (I := I) tr || hasBVar (I := I) body
termination_by e => LExpr.rank (I := I) e
decreasing_by all_goals first | assumption | (simp only [LExpr.rank]; omega)

attribute [simp] Lambda.LExpr.hasBVar

/-- Hash an optional type annotation. -/
def hashOptTy [Hashable TT] (ty : Option TT) : UInt64 :=
  match ty with
  | none => 0
  | some t => hash t

-- Per-constructor hash combiners. Used by `hashExpr` and by bottom-up
-- traversals that build hashes from pre-computed child hashes.

@[inline] def hashConst (hc : UInt64) : UInt64 := mixHash 1 hc
@[inline] def hashBVar (hi : UInt64) : UInt64 := mixHash 2 hi
@[inline] def hashFVar (hn hty : UInt64) : UInt64 := mixHash 3 (mixHash hn hty)
@[inline] def hashOp (ho hty : UInt64) : UInt64 := mixHash 4 (mixHash ho hty)
@[inline] def hashApp (hfn harg : UInt64) : UInt64 := mixHash 5 (mixHash hfn harg)
@[inline] def hashIte (hc ht hf : UInt64) : UInt64 := mixHash 6 (mixHash hc (mixHash ht hf))
@[inline] def hashEqExpr (h1 h2 : UInt64) : UInt64 := mixHash 7 (mixHash h1 h2)
@[inline] def hashAbs (hname hty hbody : UInt64) : UInt64 :=
  mixHash 8 (mixHash hname (mixHash hty hbody))
@[inline] def hashQuantExpr (hk hname hty htr hbody : UInt64) : UInt64 :=
  mixHash 9 (mixHash hk (mixHash hname (mixHash hty (mixHash htr hbody))))

/-- Hash an expression structurally, including type annotations but ignoring
    metadata. Useful for HashMap-based deduplication. -/
@[expose] def hashExpr {T : LExprParamsT} [Hashable T.TypeType] : LExprId T → UInt64
  | .const _ c => hashConst (hash c)
  | .bvar _ i => hashBVar (hash i)
  | .read _ n ty => hashFVar (hash n.name) (hashOptTy ty)
  | .op _ o ty => hashOp (hash o.name) (hashOptTy ty)
  | .app _ fn arg => hashApp (hashExpr fn) (hashExpr arg)
  | .ite _ c t f => hashIte (hashExpr c) (hashExpr t) (hashExpr f)
  | .eq _ e1 e2 => hashEqExpr (hashExpr e1) (hashExpr e2)
  | .abs _ name ty body => hashAbs (hash name) (hashOptTy ty) (hashExpr body)
  | .quant _ k name ty tr body =>
    let kh : UInt64 := match k with | .all => 0 | .exist => 1
    hashQuantExpr kh (hash name) (hashOptTy ty) (hashExpr tr) (hashExpr body)

-------------------------------------------------------------------------
-- Safe, graph-time structural operations.
-------------------------------------------------------------------------

section

open Strata.PtrCache

/-- Safe, pointer-address-memoized structural hash. Each physically distinct
    subterm is hashed exactly once, keyed by its memory address via the safe
    `PtrCache`. The returned `Result hashExpr e` carries a proof that the value
    equals `hashExpr e`. -/
def hashExprPtrCache {T : LExprParamsT} [Hashable T.TypeType] :
    (e : LExprId T) → PtrCacheM (hashExpr : LExprId T → UInt64) e
  | .const _ c => pure ⟨hashConst (hash c), by simp only [hashExpr]⟩
  | .bvar _ i => pure ⟨hashBVar (hash i), by simp only [hashExpr]⟩
  | .read _ n ty => pure ⟨hashFVar (hash n.name) (hashOptTy ty), by simp only [hashExpr]⟩
  | .op _ o ty => pure ⟨hashOp (hash o.name) (hashOptTy ty), by simp only [hashExpr]⟩
  | .app _ fn arg => do
    let rfn ← evalPtrCache fn (hashExprPtrCache fn)
    let rarg ← evalPtrCache arg (hashExprPtrCache arg)
    pure ⟨hashApp rfn.output rarg.output, by simp only [hashExpr, rfn.h, rarg.h]⟩
  | .ite _ c t f => do
    let rc ← evalPtrCache c (hashExprPtrCache c)
    let rt ← evalPtrCache t (hashExprPtrCache t)
    let rf ← evalPtrCache f (hashExprPtrCache f)
    pure ⟨hashIte rc.output rt.output rf.output, by simp only [hashExpr, rc.h, rt.h, rf.h]⟩
  | .eq _ e1 e2 => do
    let r1 ← evalPtrCache e1 (hashExprPtrCache e1)
    let r2 ← evalPtrCache e2 (hashExprPtrCache e2)
    pure ⟨hashEqExpr r1.output r2.output, by simp only [hashExpr, r1.h, r2.h]⟩
  | .abs _ name ty body => do
    let rb ← evalPtrCache body (hashExprPtrCache body)
    pure ⟨hashAbs (hash name) (hashOptTy ty) rb.output, by simp only [hashExpr, rb.h]⟩
  | .quant _ k name ty tr body => do
    let rtr ← evalPtrCache tr (hashExprPtrCache tr)
    let rb ← evalPtrCache body (hashExprPtrCache body)
    pure ⟨hashQuantExpr (match k with | .all => 0 | .exist => 1)
            (hash name) (hashOptTy ty) rtr.output rb.output,
          by cases k <;> simp only [hashExpr, rtr.h, rb.h]⟩

/-- Run the pointer-address-memoized structural hash on `e`.
    hashExprCached_eq in LExprProps.lean proves that its result equals hashExpr. -/
def hashExprCached {T : LExprParamsT} [Hashable T.TypeType] (e : LExprId T) : UInt64 :=
  ((hashExprPtrCache e).run' PtrCache.empty).output

/-- Safe, pointer-address-memoized `hasBVar`: each physically distinct subterm
    is inspected exactly once, keyed by its memory address via the safe
    `PtrCache`. The returned `Result hasBVar e` carries a proof that the value
    equals `hasBVar e`. Unlike a bare `hasBVar` walk, this is proportional to the
    number of distinct DAG nodes rather than the (possibly exponential) tree. -/
def hasBVarPtrCache {T : LExprParamsT} {L I : Type} [LocShape T L I] [LawfulLocShape T L I] :
    (e : LExpr T L) → PtrCacheM (hasBVar (I := I) : LExpr T L → Bool) e
  | .bvar _ _ => pure ⟨true, by simp only [hasBVar]⟩
  | .const _ _ => pure ⟨false, by simp only [hasBVar]⟩
  | .read m l ty => pure ⟨hasBVar (I := I) (.read m l ty), rfl⟩
  | .op _ _ _ => pure ⟨false, by simp only [hasBVar]⟩
  | .app _ fn arg => do
    let rfn ← evalPtrCache fn (hasBVarPtrCache fn)
    let rarg ← evalPtrCache arg (hasBVarPtrCache arg)
    pure ⟨rfn.output || rarg.output, by simp only [hasBVar, rfn.h, rarg.h]⟩
  | .ite _ c t f => do
    let rc ← evalPtrCache c (hasBVarPtrCache c)
    let rt ← evalPtrCache t (hasBVarPtrCache t)
    let rf ← evalPtrCache f (hasBVarPtrCache f)
    pure ⟨rc.output || rt.output || rf.output, by simp only [hasBVar, rc.h, rt.h, rf.h]⟩
  | .eq _ e1 e2 => do
    let r1 ← evalPtrCache e1 (hasBVarPtrCache e1)
    let r2 ← evalPtrCache e2 (hasBVarPtrCache e2)
    pure ⟨r1.output || r2.output, by simp only [hasBVar, r1.h, r2.h]⟩
  | .abs _ _ _ body => do
    let rb ← evalPtrCache body (hasBVarPtrCache body)
    pure ⟨rb.output, by simp only [hasBVar, rb.h]⟩
  | .quant _ _ _ _ tr body => do
    let rtr ← evalPtrCache tr (hasBVarPtrCache tr)
    let rb ← evalPtrCache body (hasBVarPtrCache body)
    pure ⟨rtr.output || rb.output, by simp only [hasBVar, rtr.h, rb.h]⟩

/-- Run the pointer-address-memoized `hasBVar` on `e`.
    hasBVarCached_eq in LExprProps.lean proves that its result equals hasBVar. -/
def hasBVarCached {T : LExprParamsT} {L I : Type} [LocShape T L I] [LawfulLocShape T L I]
    (e : LExpr T L) : Bool :=
  ((hasBVarPtrCache e).run' PtrCache.empty).output

end

-------------------------------------------------------------------------

@[expose, match_pattern]
protected def true {T : LExprParams} (m : T.Metadata) : LExpr T.mono L := .boolConst m true

@[expose, match_pattern]
protected def false {T : LExprParams} (m : T.Metadata) : LExpr T.mono L := .boolConst m false

def isTrue (T : LExprParamsT) (e : LExpr T L) : Bool :=
  match e with
  | .boolConst _ true => true
  | _ => false

def isFalse (T : LExprParamsT) (e : LExpr T L) : Bool :=
  match e with
  | .boolConst _ false => true
  | _ => false

/-- An iterated/multi-argument lambda with arguments of types `tys` and body `body`-/
def absMulti (m: Metadata) (tys: List TypeType) (body: LExpr ⟨⟨Metadata, IDMeta⟩, TypeType⟩ L)
    : LExpr ⟨⟨Metadata, IDMeta⟩, TypeType⟩ L :=
  List.foldr (fun ty e => .abs m "" (.some ty) e) body tys

/-- An iterated/multi-argument lambda with n inferred arguments and body `body`-/
def absMultiInfer (m: Metadata) (n: Nat) (body: LExpr ⟨⟨Metadata, IDMeta⟩, TypeType⟩ L)
    : LExpr ⟨⟨Metadata, IDMeta⟩, TypeType⟩ L :=
  List.foldr (fun _ e => .abs m "" .none e) body (List.range n)

/--
If `e` is an `LExpr` boolean, then denote that into a Lean `Bool`.
-/
def denoteBool {T : LExprParams} (e : LExpr ⟨T, TypeType⟩ L) : Option Bool :=
  match e with
  | .boolConst _ b => some b
  | _ => none

/--
If `e` is an `LExpr` integer, then denote that into a Lean `Int`.
-/
def denoteInt {T : LExprParams} (e : LExpr ⟨T, TypeType⟩ L) : Option Int :=
  match e with
  | .intConst _ x => x
  | _ => none

/--
If `e` is an `LExpr` real, then denote that into a Lean `Rat`.
-/
def denoteReal {T : LExprParams} (e : LExpr ⟨T, TypeType⟩ L) : Option Rat :=
  match e with
  | .rationalConst _ r => some r
  | _ => none

/--
If `e` is an `LExpr` bv<n>, then denote that into a Lean `BitVec n`.
-/
def denoteBitVec {T : LExprParams} (n : Nat) (e : LExpr ⟨T, TypeType⟩ L) : Option (BitVec n) :=
  match e with
  | .bitvecConst _ n' b => if n == n' then some (BitVec.ofNat n b.toNat) else none
  | _ => none

/--
If `e` is an `LExpr` string, then denote that into a `Strata.SmtStr`.
-/
def denoteString {T : LExprParams} (e : LExpr T.mono L) : Option Strata.SmtStr :=
  match e with
  | .strConst _ s => some s
  | _ => none

/--
If `e` is an `LExpr` string of carrier `c`, then denote that into a `Strata.Str.StrOf c`.
-/
def denoteStrOf {T : LExprParams} {L : Type} (c : Strata.Str.Carrier) (e : LExpr T.mono L) :
    Option (Strata.Str.StrOf c) :=
  match e with
  | .const _ (.strConst d s) => if h : d = c then some (h ▸ s) else none
  | _ => none

def mkApp {T : LExprParamsT} (m : T.base.Metadata) (fn : LExpr T L) (args : List (LExpr T L)) : LExpr T L :=
  match args with
  | [] => fn
  | a :: rest =>
    mkApp m (.app m fn a) rest

/--
Returns the metadata of `e`.
-/
def metadata {T : LExprParamsT} (e : LExpr T L) : T.base.Metadata :=
  match e with
  | .const m _ => m
  | .op m _ _ => m
  | .bvar m _ => m
  | .read m _ _ => m
  | .abs m _ _ _ => m
  | .quant m _ _ _ _ _ => m
  | .app m _ _ => m
  | .ite m _ _ _ => m
  | .eq m _ _ => m

def replaceMetadata1 {T : LExprParamsT} {L : Type} (r: T.base.Metadata) (e : LExpr T L) : LExpr T L :=
  match e with
  | .const _ c => .const r c
  | .op _ o ty => .op r o ty
  | .bvar _ i => .bvar r i
  | .read _ name ty => .read r name ty
  | .abs _ name ty e' => .abs r name ty e'
  | .quant _ qk name ty tr e' => .quant r qk name ty tr e'
  | .app _ e1 e2 => .app r e1 e2
  | .ite _ c t e' => .ite r c t e'
  | .eq _ e1 e2 => .eq r e1 e2


/--
Transform metadata in an expression using a callback function.
-/
def replaceMetadata {T : LExprParamsT} {L : Type} (e : LExpr T L) (f : T.base.Metadata → NewMetadata) : LExpr ⟨⟨NewMetadata, T.base.IDMeta⟩, T.TypeType⟩ L :=
  match e with
  | .const m c =>
    .const (f m) c
  | .op m o uty =>
    .op (f m) o uty
  | .bvar m b =>
    .bvar (f m) b
  | .read m x uty =>
    .read (f m) x uty
  | .app m e1 e2 =>
    let e1 := replaceMetadata e1 f
    let e2 := replaceMetadata e2 f
    .app (f m) e1 e2
  | .abs m name uty e =>
    let e := replaceMetadata e f
    .abs (f m) name uty e
  | .quant m qk name argTy tr e =>
    let e := replaceMetadata e f
    let tr := replaceMetadata tr f
    .quant (f m) qk name argTy tr e
  | .ite m c t f_expr =>
    let c := replaceMetadata c f
    let t := replaceMetadata t f
    let f_expr := replaceMetadata f_expr f
    .ite (f m) c t f_expr
  | .eq m e1 e2 =>
    let e1 := replaceMetadata e1 f
    let e2 := replaceMetadata e2 f
    .eq (f m) e1 e2

-- Replace all metadata by a unit, suitable for comparison
def eraseMetadata {T : LExprParamsT} {L : Type} (e : LExpr T L) : LExpr ⟨⟨Unit, T.base.IDMeta⟩, T.TypeType⟩ L := LExpr.replaceMetadata e (λ_ =>())

/--
Compute the size of `e` as a tree.

Not optimized for execution efficiency, but can be used for termination
arguments.
-/
def size (T : LExprParamsT) {L I : Type} [LocShape T L I] [LawfulLocShape T L I]
    (e : LExpr T L) : Nat :=
  match e with
  | .const .. | .op .. | .bvar .. => 1
  | .read m l ty => 1 + ((LocShape.children (T := T) (I := I) l).attach.map
      (fun p => have := LExpr.rank_lt_read m l ty p; size T (I := I) p.1)).sum
  | .abs _ _ _ e' => 1 + size T (I := I) e'
  | .quant _ _ _ _ _ e' => 1 + size T (I := I) e'
  | .app _ e1 e2 => 1 + size T (I := I) e1 + size T (I := I) e2
  | .ite _ c t f => 1 + size T (I := I) c + size T (I := I) t + size T (I := I) f
  | .eq _ e1 e2 => 1 + size T (I := I) e1 + size T (I := I) e2
termination_by LExpr.rank (I := I) e
decreasing_by all_goals first | assumption | (simp only [LExpr.rank]; omega)

attribute [simp] Lambda.LExpr.size

theorem _root_.List.flatMap_attach_val' {α β : Type} (l : List α) (f : α → List β) :
    (l.attach.flatMap fun p => f p.1) = l.flatMap f := by
  rw [List.flatMap_def, List.flatMap_def, List.attach_map_val]

theorem _root_.List.any_attach_val' {α : Type} (l : List α) (f : α → Bool) :
    (l.attach.any fun p => f p.1) = l.any f := by
  calc (l.attach.any fun p => f p.1) = (l.attach.map Subtype.val).any f := by rw [List.any_map]; rfl
    _ = l.any f := by rw [List.attach_map_subtype_val]

theorem _root_.List.sum_attach_val' {α : Type} (l : List α) (f : α → Nat) :
    ((l.attach.map fun p => f p.1)).sum = (l.map f).sum := by
  rw [List.attach_map_val]

section equations
variable {T : LExprParamsT} {L I : Type} [LocShape T L I] [LawfulLocShape T L I]

@[simp] theorem getVars_const (m : T.base.Metadata) (c : LConst) :
    LExpr.LExpr.getVars (I := I) (.const m c : LExpr T L) = [] := by
  rw [LExpr.LExpr.getVars]

@[simp] theorem getVars_op (m : T.base.Metadata) (o : Identifier T.base.IDMeta) (ty : Option T.TypeType) :
    LExpr.LExpr.getVars (I := I) (.op m o ty : LExpr T L) = [] := by
  rw [LExpr.LExpr.getVars]

@[simp] theorem getVars_bvar (m : T.base.Metadata) (i : Nat) :
    LExpr.LExpr.getVars (I := I) (.bvar m i : LExpr T L) = [] := by
  rw [LExpr.LExpr.getVars]

@[simp] theorem getVars_read (m : T.base.Metadata) (l : L) (ty : Option T.TypeType) :
    LExpr.LExpr.getVars (I := I) (.read m l ty : LExpr T L) = LocShape.vars (T := T) l ++ (LocShape.children (T := T) (I := I) l).flatMap (fun c => LExpr.LExpr.getVars (I := I) c) := by
  rw [LExpr.LExpr.getVars, List.flatMap_attach_val']

@[simp] theorem getVars_abs (m : T.base.Metadata) (n : String) (ty : Option T.TypeType) (e : LExpr T L) :
    LExpr.LExpr.getVars (I := I) (.abs m n ty e : LExpr T L) = LExpr.LExpr.getVars (I := I) e := by
  rw [LExpr.LExpr.getVars]

@[simp] theorem getVars_quant (m : T.base.Metadata) (k : QuantifierKind) (n : String) (ty : Option T.TypeType) (tr e : LExpr T L) :
    LExpr.LExpr.getVars (I := I) (.quant m k n ty tr e : LExpr T L) = LExpr.LExpr.getVars (I := I) tr ++ LExpr.LExpr.getVars (I := I) e := by
  rw [LExpr.LExpr.getVars]

@[simp] theorem getVars_app (m : T.base.Metadata) (a b : LExpr T L) :
    LExpr.LExpr.getVars (I := I) (.app m a b : LExpr T L) = LExpr.LExpr.getVars (I := I) a ++ LExpr.LExpr.getVars (I := I) b := by
  rw [LExpr.LExpr.getVars]

@[simp] theorem getVars_ite (m : T.base.Metadata) (c t e : LExpr T L) :
    LExpr.LExpr.getVars (I := I) (.ite m c t e : LExpr T L) = LExpr.LExpr.getVars (I := I) c ++ LExpr.LExpr.getVars (I := I) t ++ LExpr.LExpr.getVars (I := I) e := by
  rw [LExpr.LExpr.getVars]

@[simp] theorem getVars_eq (m : T.base.Metadata) (a b : LExpr T L) :
    LExpr.LExpr.getVars (I := I) (.eq m a b : LExpr T L) = LExpr.LExpr.getVars (I := I) a ++ LExpr.LExpr.getVars (I := I) b := by
  rw [LExpr.LExpr.getVars]

@[simp] theorem getOps_const (m : T.base.Metadata) (c : LConst) :
    LExpr.getOps (I := I) (.const m c : LExpr T L) = [] := by
  rw [LExpr.getOps]

@[simp] theorem getOps_op (m : T.base.Metadata) (o : Identifier T.base.IDMeta) (ty : Option T.TypeType) :
    LExpr.getOps (I := I) (.op m o ty : LExpr T L) = [o] := by
  rw [LExpr.getOps]

@[simp] theorem getOps_bvar (m : T.base.Metadata) (i : Nat) :
    LExpr.getOps (I := I) (.bvar m i : LExpr T L) = [] := by
  rw [LExpr.getOps]

@[simp] theorem getOps_read (m : T.base.Metadata) (l : L) (ty : Option T.TypeType) :
    LExpr.getOps (I := I) (.read m l ty : LExpr T L) = (LocShape.children (T := T) (I := I) l).flatMap (fun c => LExpr.getOps (I := I) c) := by
  rw [LExpr.getOps, List.flatMap_attach_val']

@[simp] theorem getOps_abs (m : T.base.Metadata) (n : String) (ty : Option T.TypeType) (e : LExpr T L) :
    LExpr.getOps (I := I) (.abs m n ty e : LExpr T L) = LExpr.getOps (I := I) e := by
  rw [LExpr.getOps]

@[simp] theorem getOps_quant (m : T.base.Metadata) (k : QuantifierKind) (n : String) (ty : Option T.TypeType) (tr e : LExpr T L) :
    LExpr.getOps (I := I) (.quant m k n ty tr e : LExpr T L) = LExpr.getOps (I := I) tr ++ LExpr.getOps (I := I) e := by
  rw [LExpr.getOps]

@[simp] theorem getOps_app (m : T.base.Metadata) (a b : LExpr T L) :
    LExpr.getOps (I := I) (.app m a b : LExpr T L) = LExpr.getOps (I := I) a ++ LExpr.getOps (I := I) b := by
  rw [LExpr.getOps]

@[simp] theorem getOps_ite (m : T.base.Metadata) (c t e : LExpr T L) :
    LExpr.getOps (I := I) (.ite m c t e : LExpr T L) = LExpr.getOps (I := I) c ++ LExpr.getOps (I := I) t ++ LExpr.getOps (I := I) e := by
  rw [LExpr.getOps]

@[simp] theorem getOps_eq (m : T.base.Metadata) (a b : LExpr T L) :
    LExpr.getOps (I := I) (.eq m a b : LExpr T L) = LExpr.getOps (I := I) a ++ LExpr.getOps (I := I) b := by
  rw [LExpr.getOps]

@[simp] theorem getConsts_const (m : T.base.Metadata) (c : LConst) :
    LExpr.getConsts (I := I) (.const m c : LExpr T L) = [c] := by
  rw [LExpr.getConsts]

@[simp] theorem getConsts_op (m : T.base.Metadata) (o : Identifier T.base.IDMeta) (ty : Option T.TypeType) :
    LExpr.getConsts (I := I) (.op m o ty : LExpr T L) = [] := by
  rw [LExpr.getConsts]

@[simp] theorem getConsts_bvar (m : T.base.Metadata) (i : Nat) :
    LExpr.getConsts (I := I) (.bvar m i : LExpr T L) = [] := by
  rw [LExpr.getConsts]

@[simp] theorem getConsts_read (m : T.base.Metadata) (l : L) (ty : Option T.TypeType) :
    LExpr.getConsts (I := I) (.read m l ty : LExpr T L) = (LocShape.children (T := T) (I := I) l).flatMap (fun c => LExpr.getConsts (I := I) c) := by
  rw [LExpr.getConsts, List.flatMap_attach_val']

@[simp] theorem getConsts_abs (m : T.base.Metadata) (n : String) (ty : Option T.TypeType) (e : LExpr T L) :
    LExpr.getConsts (I := I) (.abs m n ty e : LExpr T L) = LExpr.getConsts (I := I) e := by
  rw [LExpr.getConsts]

@[simp] theorem getConsts_quant (m : T.base.Metadata) (k : QuantifierKind) (n : String) (ty : Option T.TypeType) (tr e : LExpr T L) :
    LExpr.getConsts (I := I) (.quant m k n ty tr e : LExpr T L) = LExpr.getConsts (I := I) tr ++ LExpr.getConsts (I := I) e := by
  rw [LExpr.getConsts]

@[simp] theorem getConsts_app (m : T.base.Metadata) (a b : LExpr T L) :
    LExpr.getConsts (I := I) (.app m a b : LExpr T L) = LExpr.getConsts (I := I) a ++ LExpr.getConsts (I := I) b := by
  rw [LExpr.getConsts]

@[simp] theorem getConsts_ite (m : T.base.Metadata) (c t e : LExpr T L) :
    LExpr.getConsts (I := I) (.ite m c t e : LExpr T L) = LExpr.getConsts (I := I) c ++ LExpr.getConsts (I := I) t ++ LExpr.getConsts (I := I) e := by
  rw [LExpr.getConsts]

@[simp] theorem getConsts_eq (m : T.base.Metadata) (a b : LExpr T L) :
    LExpr.getConsts (I := I) (.eq m a b : LExpr T L) = LExpr.getConsts (I := I) a ++ LExpr.getConsts (I := I) b := by
  rw [LExpr.getConsts]

@[simp] theorem collectFvarNames_const (m : T.base.Metadata) (c : LConst) :
    LExpr.collectFvarNames (I := I) (.const m c : LExpr T L) = [] := by
  simp [LExpr.collectFvarNames]

@[simp] theorem collectFvarNames_op (m : T.base.Metadata) (o : Identifier T.base.IDMeta) (ty : Option T.TypeType) :
    LExpr.collectFvarNames (I := I) (.op m o ty : LExpr T L) = [] := by
  simp [LExpr.collectFvarNames]

@[simp] theorem collectFvarNames_bvar (m : T.base.Metadata) (i : Nat) :
    LExpr.collectFvarNames (I := I) (.bvar m i : LExpr T L) = [] := by
  simp [LExpr.collectFvarNames]

@[simp] theorem collectFvarNames_read (m : T.base.Metadata) (l : L) (ty : Option T.TypeType) :
    LExpr.collectFvarNames (I := I) (.read m l ty : LExpr T L) = LocShape.vars (T := T) l ++ (LocShape.children (T := T) (I := I) l).flatMap (fun c => LExpr.collectFvarNames (I := I) c) := by
  rw [LExpr.collectFvarNames, List.flatMap_attach_val']

@[simp] theorem collectFvarNames_abs (m : T.base.Metadata) (n : String) (ty : Option T.TypeType) (e : LExpr T L) :
    LExpr.collectFvarNames (I := I) (.abs m n ty e : LExpr T L) = LExpr.collectFvarNames (I := I) e := by
  rw [LExpr.collectFvarNames]

@[simp] theorem collectFvarNames_quant (m : T.base.Metadata) (k : QuantifierKind) (n : String) (ty : Option T.TypeType) (tr e : LExpr T L) :
    LExpr.collectFvarNames (I := I) (.quant m k n ty tr e : LExpr T L) = LExpr.collectFvarNames (I := I) tr ++ LExpr.collectFvarNames (I := I) e := by
  rw [LExpr.collectFvarNames]

@[simp] theorem collectFvarNames_app (m : T.base.Metadata) (a b : LExpr T L) :
    LExpr.collectFvarNames (I := I) (.app m a b : LExpr T L) = LExpr.collectFvarNames (I := I) a ++ LExpr.collectFvarNames (I := I) b := by
  rw [LExpr.collectFvarNames]

@[simp] theorem collectFvarNames_ite (m : T.base.Metadata) (c t e : LExpr T L) :
    LExpr.collectFvarNames (I := I) (.ite m c t e : LExpr T L) = LExpr.collectFvarNames (I := I) c ++ LExpr.collectFvarNames (I := I) t ++ LExpr.collectFvarNames (I := I) e := by
  rw [LExpr.collectFvarNames]

@[simp] theorem collectFvarNames_eq (m : T.base.Metadata) (a b : LExpr T L) :
    LExpr.collectFvarNames (I := I) (.eq m a b : LExpr T L) = LExpr.collectFvarNames (I := I) a ++ LExpr.collectFvarNames (I := I) b := by
  rw [LExpr.collectFvarNames]

@[simp] theorem hasAbs_const (m : T.base.Metadata) (c : LConst) :
    LExpr.hasAbs (I := I) (.const m c : LExpr T L) = false := by
  rw [LExpr.hasAbs]

@[simp] theorem hasAbs_op (m : T.base.Metadata) (o : Identifier T.base.IDMeta) (ty : Option T.TypeType) :
    LExpr.hasAbs (I := I) (.op m o ty : LExpr T L) = false := by
  rw [LExpr.hasAbs]

@[simp] theorem hasAbs_bvar (m : T.base.Metadata) (i : Nat) :
    LExpr.hasAbs (I := I) (.bvar m i : LExpr T L) = false := by
  rw [LExpr.hasAbs]

@[simp] theorem hasAbs_read (m : T.base.Metadata) (l : L) (ty : Option T.TypeType) :
    LExpr.hasAbs (I := I) (.read m l ty : LExpr T L) = (LocShape.children (T := T) (I := I) l).any (fun c => LExpr.hasAbs (I := I) c) := by
  rw [LExpr.hasAbs, List.any_attach_val']

@[simp] theorem hasAbs_abs (m : T.base.Metadata) (n : String) (ty : Option T.TypeType) (e : LExpr T L) :
    LExpr.hasAbs (I := I) (.abs m n ty e : LExpr T L) = true := by
  rw [LExpr.hasAbs]

@[simp] theorem hasAbs_quant (m : T.base.Metadata) (k : QuantifierKind) (n : String) (ty : Option T.TypeType) (tr e : LExpr T L) :
    LExpr.hasAbs (I := I) (.quant m k n ty tr e : LExpr T L) = (LExpr.hasAbs (I := I) tr || LExpr.hasAbs (I := I) e) := by
  rw [LExpr.hasAbs]

@[simp] theorem hasAbs_app (m : T.base.Metadata) (a b : LExpr T L) :
    LExpr.hasAbs (I := I) (.app m a b : LExpr T L) = (LExpr.hasAbs (I := I) a || LExpr.hasAbs (I := I) b) := by
  rw [LExpr.hasAbs]

@[simp] theorem hasAbs_ite (m : T.base.Metadata) (c t e : LExpr T L) :
    LExpr.hasAbs (I := I) (.ite m c t e : LExpr T L) = (LExpr.hasAbs (I := I) c || LExpr.hasAbs (I := I) t || LExpr.hasAbs (I := I) e) := by
  rw [LExpr.hasAbs]

@[simp] theorem hasAbs_eq (m : T.base.Metadata) (a b : LExpr T L) :
    LExpr.hasAbs (I := I) (.eq m a b : LExpr T L) = (LExpr.hasAbs (I := I) a || LExpr.hasAbs (I := I) b) := by
  rw [LExpr.hasAbs]

@[simp] theorem hasBVar_const (m : T.base.Metadata) (c : LConst) :
    LExpr.hasBVar (I := I) (.const m c : LExpr T L) = false := by
  rw [LExpr.hasBVar]

@[simp] theorem hasBVar_op (m : T.base.Metadata) (o : Identifier T.base.IDMeta) (ty : Option T.TypeType) :
    LExpr.hasBVar (I := I) (.op m o ty : LExpr T L) = false := by
  rw [LExpr.hasBVar]

@[simp] theorem hasBVar_bvar (m : T.base.Metadata) (i : Nat) :
    LExpr.hasBVar (I := I) (.bvar m i : LExpr T L) = true := by
  rw [LExpr.hasBVar]

@[simp] theorem hasBVar_read (m : T.base.Metadata) (l : L) (ty : Option T.TypeType) :
    LExpr.hasBVar (I := I) (.read m l ty : LExpr T L) = (LocShape.children (T := T) (I := I) l).any (fun c => LExpr.hasBVar (I := I) c) := by
  rw [LExpr.hasBVar, List.any_attach_val']

@[simp] theorem hasBVar_abs (m : T.base.Metadata) (n : String) (ty : Option T.TypeType) (e : LExpr T L) :
    LExpr.hasBVar (I := I) (.abs m n ty e : LExpr T L) = LExpr.hasBVar (I := I) e := by
  rw [LExpr.hasBVar]

@[simp] theorem hasBVar_quant (m : T.base.Metadata) (k : QuantifierKind) (n : String) (ty : Option T.TypeType) (tr e : LExpr T L) :
    LExpr.hasBVar (I := I) (.quant m k n ty tr e : LExpr T L) = (LExpr.hasBVar (I := I) tr || LExpr.hasBVar (I := I) e) := by
  rw [LExpr.hasBVar]

@[simp] theorem hasBVar_app (m : T.base.Metadata) (a b : LExpr T L) :
    LExpr.hasBVar (I := I) (.app m a b : LExpr T L) = (LExpr.hasBVar (I := I) a || LExpr.hasBVar (I := I) b) := by
  rw [LExpr.hasBVar]

@[simp] theorem hasBVar_ite (m : T.base.Metadata) (c t e : LExpr T L) :
    LExpr.hasBVar (I := I) (.ite m c t e : LExpr T L) = (LExpr.hasBVar (I := I) c || LExpr.hasBVar (I := I) t || LExpr.hasBVar (I := I) e) := by
  rw [LExpr.hasBVar]

@[simp] theorem hasBVar_eq (m : T.base.Metadata) (a b : LExpr T L) :
    LExpr.hasBVar (I := I) (.eq m a b : LExpr T L) = (LExpr.hasBVar (I := I) a || LExpr.hasBVar (I := I) b) := by
  rw [LExpr.hasBVar]

@[simp] theorem size_const (m : T.base.Metadata) (c : LConst) :
    LExpr.size T (I := I) (.const m c : LExpr T L) = 1 := by
  rw [LExpr.size]

@[simp] theorem size_op (m : T.base.Metadata) (o : Identifier T.base.IDMeta) (ty : Option T.TypeType) :
    LExpr.size T (I := I) (.op m o ty : LExpr T L) = 1 := by
  rw [LExpr.size]

@[simp] theorem size_bvar (m : T.base.Metadata) (i : Nat) :
    LExpr.size T (I := I) (.bvar m i : LExpr T L) = 1 := by
  rw [LExpr.size]

@[simp] theorem size_read (m : T.base.Metadata) (l : L) (ty : Option T.TypeType) :
    LExpr.size T (I := I) (.read m l ty : LExpr T L) = 1 + ((LocShape.children (T := T) (I := I) l).map (fun c => LExpr.size T (I := I) c)).sum := by
  rw [LExpr.size, List.sum_attach_val']

@[simp] theorem size_abs (m : T.base.Metadata) (n : String) (ty : Option T.TypeType) (e : LExpr T L) :
    LExpr.size T (I := I) (.abs m n ty e : LExpr T L) = 1 + LExpr.size T (I := I) e := by
  rw [LExpr.size]

@[simp] theorem size_quant (m : T.base.Metadata) (k : QuantifierKind) (n : String) (ty : Option T.TypeType) (tr e : LExpr T L) :
    LExpr.size T (I := I) (.quant m k n ty tr e : LExpr T L) = 1 + LExpr.size T (I := I) e := by
  rw [LExpr.size]

@[simp] theorem size_app (m : T.base.Metadata) (a b : LExpr T L) :
    LExpr.size T (I := I) (.app m a b : LExpr T L) = 1 + LExpr.size T (I := I) a + LExpr.size T (I := I) b := by
  rw [LExpr.size]

@[simp] theorem size_ite (m : T.base.Metadata) (c t e : LExpr T L) :
    LExpr.size T (I := I) (.ite m c t e : LExpr T L) = 1 + LExpr.size T (I := I) c + LExpr.size T (I := I) t + LExpr.size T (I := I) e := by
  rw [LExpr.size]

@[simp] theorem size_eq (m : T.base.Metadata) (a b : LExpr T L) :
    LExpr.size T (I := I) (.eq m a b : LExpr T L) = 1 + LExpr.size T (I := I) a + LExpr.size T (I := I) b := by
  rw [LExpr.size]

end equations

section
open Strata.PtrCache

/-- Pointer-address-memoized `size`: the tree size of `e`, computed visiting each physically
    distinct subterm once (`PtrCache`), so in time proportional to the number of distinct DAG
    nodes. The returned `Result (size T) e` carries a proof that the value equals `size T e`. -/
def sizePtrCache {T : LExprParamsT} {L I : Type} [LocShape T L I] [LawfulLocShape T L I] :
    (e : LExpr T L) → PtrCacheM (size T (I := I)) e
  | .const _ _ => pure ⟨1, by simp only [size]⟩
  | .op _ _ _ => pure ⟨1, by simp only [size]⟩
  | .bvar _ _ => pure ⟨1, by simp only [size]⟩
  | .read m l ty => pure ⟨size T (I := I) (.read m l ty), rfl⟩
  | .abs _ _ _ body => do
    let rb ← evalPtrCache body (sizePtrCache body)
    pure ⟨1 + rb.output, by simp only [size, rb.h]⟩
  | .quant _ _ _ _ _ body => do
    let rb ← evalPtrCache body (sizePtrCache body)
    pure ⟨1 + rb.output, by simp only [size, rb.h]⟩
  | .app _ e1 e2 => do
    let r1 ← evalPtrCache e1 (sizePtrCache e1)
    let r2 ← evalPtrCache e2 (sizePtrCache e2)
    pure ⟨1 + r1.output + r2.output, by simp only [size, r1.h, r2.h]⟩
  | .ite _ c t f => do
    let rc ← evalPtrCache c (sizePtrCache c)
    let rt ← evalPtrCache t (sizePtrCache t)
    let rf ← evalPtrCache f (sizePtrCache f)
    pure ⟨1 + rc.output + rt.output + rf.output, by simp only [size, rc.h, rt.h, rf.h]⟩
  | .eq _ e1 e2 => do
    let r1 ← evalPtrCache e1 (sizePtrCache e1)
    let r2 ← evalPtrCache e2 (sizePtrCache e2)
    pure ⟨1 + r1.output + r2.output, by simp only [size, r1.h, r2.h]⟩

/-- Run the pointer-address-memoized `size` on `e`; the result equals `size T e`
    (`sizeCached_eq`). -/
def sizeCached {T : LExprParamsT} {L I : Type} [LocShape T L I] [LawfulLocShape T L I]
    (e : LExpr T L) : Nat :=
  ((sizePtrCache e).run' PtrCache.empty).output

end

/--
Erase all type annotations from `e`: the types of operators, free variables,
and the binders of abstractions and quantified expressions.
-/
@[expose]
def eraseTypes {T : LExprParamsT} {L I : Type} [LocShape T L I] [LawfulLocShape T L I]
    (e : LExpr T L) : LExpr T L :=
  match e with
  | .const m c => .const m c
  | .op m o _ => .op m o none
  | .read m x ty => .read m (LocShape.mapChildren (T := T) (I := I) x
      (fun c hc => have := LExpr.rank_lt_read m x ty ⟨c, hc⟩; eraseTypes (I := I) c)) none
  | .bvar _ _ => e
  | .abs m name _ e => .abs m name .none (eraseTypes (I := I) e)
  | .quant m qk name _ tr e => .quant m qk name .none (eraseTypes (I := I) tr) (eraseTypes (I := I) e)
  | .app m e1 e2 => .app m (eraseTypes (I := I) e1) (eraseTypes (I := I) e2)
  | .ite m c t f => .ite m (eraseTypes (I := I) c) (eraseTypes (I := I) t) (eraseTypes (I := I) f)
  | .eq m e1 e2 => .eq m (eraseTypes (I := I) e1) (eraseTypes (I := I) e2)
termination_by LExpr.rank (I := I) e
decreasing_by all_goals first | assumption | (simp only [LExpr.rank]; omega)

---------------------------------------------------------------------

/- Formatting and Parsing of Lambda Expressions -/
mutual
/-- Render a constant. A map literal is shown as its entries and default value,
`{k₁ ↦ v₁, …, _ ↦ d}`, a sequence literal as `[e₁, …]`, and a datatype value as its operator
applied to its arguments, `f(a₁, …)`, or `f` without arguments. -/
def LConst.toStr : LConst → String
  | .intConst i => toString i
  | .strConst .smt s => (Strata.SmtStr.toString? s).getD (Strata.SmtStr.toLiteral s)
  | .strConst c s => strTyName c ++ toString s.val
  | .rationalConst r => toString r
  | .bitvecConst _ b => toString (b.toNat)
  | .boolConst b => toString b
  | .mapConst _ _ d ⟨es⟩ => "{" ++ LConst.entriesToStr es ++ "_ ↦ " ++ LConst.toStr d ++ "}"
  | .sequenceConst _ ⟨es⟩ => "[" ++ LConst.elemsToStr es ++ "]"
  | .dataConst n _ _ ⟨[]⟩ => n
  | .dataConst n _ _ ⟨es⟩ => n ++ "(" ++ LConst.elemsToStr es ++ ")"
/-- Render map entries, each followed by `, `. -/
def LConst.entriesToStr : List (LConst × LConst) → String
  | [] => ""
  | (a, b) :: rest =>
    LConst.toStr a ++ " ↦ " ++ LConst.toStr b ++ ", " ++ LConst.entriesToStr rest
/-- Render sequence elements separated by `, `. -/
def LConst.elemsToStr : List LConst → String
  | [] => ""
  | [a] => LConst.toStr a
  | a :: rest => LConst.toStr a ++ ", " ++ LConst.elemsToStr rest
end

instance : ToString LConst where
  toString := LConst.toStr

instance (T : LExprParamsT) (L : Type) [Repr T.base.IDMeta] [Repr L] [Repr T.TypeType] [Repr T.base.Metadata] : ToString (LExpr T L) where
   toString a := toString (repr a)

private def collectAppSpine {T : LExprParamsT} {L : Type} : LExpr T L → List (LExpr T L)
  | .app _ fn arg => collectAppSpine fn ++ [arg]
  | other => [other]

/-
Theorem: For any application expression e, every element of collectAppSpine e
is strictly smaller than e.

Proof: By obtaining m, fn, arg from hApp, then by induction on fn.

  Base case (fn is not .app):
    1. collectAppSpine e = [fn, arg]
       by definition (subst e = app m fn arg, fn not .app)
    2. ec = fn or ec = arg
    3. sizeOf e = 3 + sizeOf fn + sizeOf arg > sizeOf ec
       by arithmetic

  Inductive case (fn = app m' fn' arg'):
    Assume: ∀ ec ∈ collectAppSpine (app m' fn' arg'),
            ec.sizeOf < (app m' fn' arg').sizeOf  [IH]
    1. collectAppSpine e = collectAppSpine (app m' fn' arg') ++ [arg]
       by definition
    2. Case ec ∈ collectAppSpine (app m' fn' arg'):
       ec.sizeOf < sizeOf fn < sizeOf e by IH and arithmetic
    3. Case ec = arg:
       ec.sizeOf < sizeOf e by arithmetic
-/
private theorem collectAppSpine_lt {T : LExprParamsT} {L : Type} (e : LExpr T L) (ec : LExpr T L)
    (hec : ec ∈ collectAppSpine e) (hApp : ∃ m fn arg, e = .app m fn arg) :
    ec.sizeOf < e.sizeOf := by
  obtain ⟨m, fn, arg, rfl⟩ := hApp
  induction fn generalizing arg m ec with
  | app m' fn' arg' ih =>
    simp only [collectAppSpine, List.append_assoc, List.cons_append, List.nil_append, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false] at hec
    cases hec with
    | inl h =>
      have := ih ec m' arg' (by simp only [collectAppSpine, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; exact Or.inl h)
      simp [LExpr.sizeOf] at this ⊢; omega
    | inr h =>
      rcases h with rfl | rfl <;> simp [LExpr.sizeOf] <;> omega
  | _ =>
    simp only [collectAppSpine, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at hec
    rcases hec with rfl | rfl <;> simp [LExpr.sizeOf] <;> omega

private def formatLExpr (T : LExprParamsT) {L : Type} [ToFormat L] [ToFormat T.TypeType] (e : LExpr T L) :
    Format :=
  match _: e with
  | .const _ c => f!"#{c}"
  | .op _ c ty =>
    match ty with
    | none => f!"~{c}"
    | some ty => f!"(~{c} : {ty})"
  | .bvar _ i => f!"%{i}"
  | .read _ x ty =>
    match ty with
    | none => f!"{x}"
    | some ty => f!"({x} : {ty})"
  | .abs _ _ ty e1 =>
    match ty with
    | none => Format.paren (f!"λ {formatLExpr T e1}")
    | some ty => Format.paren (f!"λ (bvar:{ty}) {formatLExpr T e1}")
  | .quant _ .all _ ty _ e1 =>
      match ty with
      | none => Format.paren (f!"∀ {formatLExpr T e1}")
      | some ty => Format.paren (f!"∀ (bvar:{ty}) {formatLExpr T e1}")
  | .quant _ .exist _ ty _ e1 =>
      match ty with
      | none => Format.paren (f!"∃ {formatLExpr T e1}")
      | some ty => Format.paren (f!"∃ (bvar:{ty}) {formatLExpr T e1}")
  | .app m fn arg =>
    let fmts := (collectAppSpine e).attach.map (fun ⟨ec, hec⟩ =>
      have : sizeOf ec < sizeOf e := collectAppSpine_lt e ec hec ⟨m, fn, arg, by subst_vars; rfl⟩
      formatLExpr T ec)
    Format.paren (Format.group (Format.joinSep fmts Format.line))
  | .ite _ c t el => Format.paren
                      ("if " ++ formatLExpr T c ++
                       " then " ++ formatLExpr T t ++ " else "
                       ++ formatLExpr T el)
  | .eq _ e1 e2 => Format.paren (formatLExpr T e1 ++ " == " ++ formatLExpr T e2)
  termination_by sizeOf e

instance instToFormatLExpr (T : LExprParamsT) (L : Type) [ToFormat L] [ToFormat T.TypeType] :
    ToFormat (LExpr T L) where
  format := private formatLExpr T

/-- The type of locations `Identifier T.base.IDMeta` that the elaborators instantiate `LExpr`'s
location parameter with. -/
meta def mkLocTy (tParams : Lean.Expr) : Lean.Meta.MetaM Lean.Expr := do
  let base ← Lean.Meta.mkAppM ``LExprParamsT.base #[tParams]
  let idMeta ← Lean.Meta.mkAppM ``LExprParams.IDMeta #[base]
  Lean.Meta.mkAppM ``Identifier #[idMeta]

/-
Syntax for conveniently building `LExpr` terms with `LMonoTy`, scoped under the namespace
`LExpr.SyntaxMono`.
-/
namespace SyntaxMono
open Lean Elab Meta

-- Although T is not used in the class, it makes it possible to create instances
-- so that toExpr is meant to be typed
meta class MkLExprParams (T: LExprParams) where
  elabIdent : Lean.Syntax → MetaM Expr
  toExpr : Expr
  /-- Metadata attached to every node built by the `lexprmono` elaborator. -/
  defaultMetadata : MetaM Expr := mkAppM ``Unit.unit #[]

declare_syntax_cat lidentmono

declare_syntax_cat lexprmono

-- We expect that `LExpr` will support at least Boolean constants because
-- it includes an if-then-else construct. Here we define a syntactic category
-- for booleans, and also -- for practical reasons -- integers as well.
declare_syntax_cat lconstmono
declare_syntax_cat lnummono
scoped syntax "#" noWs num : lnummono
scoped syntax "#" noWs "-" noWs num : lnummono
scoped syntax lnummono : lconstmono
declare_syntax_cat lboolmono
scoped syntax "#true" : lboolmono
scoped syntax "#false" : lboolmono
scoped syntax lboolmono : lconstmono
scoped syntax "#" noWs ident : lconstmono
scoped syntax "(" lconstmono ":" lmonoty ")" : lconstmono
scoped syntax lconstmono : lexprmono

meta def mkIntLit (n: NumLit) : Expr := Expr.app (.const ``Int.ofNat []) (mkNatLit n.getNat)
meta def mkNegLit (n: NumLit) := Expr.app (.const ``Int.neg []) (mkIntLit n)

meta def elabLConstMono [MkLExprParams T] : Lean.Syntax → MetaM Expr
  | `(lconstmono| #$n:num)  => do
    let metadata ← MkLExprParams.defaultMetadata T
    let tMono ← mkAppM ``LExprParams.mono #[MkLExprParams.toExpr T]
    let intVal := mkIntLit n
    let lconstVal ← mkAppM ``LConst.intConst #[intVal]
    return mkAppN (.const ``LExpr.const []) #[tMono, ← mkLocTy tMono, metadata, lconstVal]
  | `(lconstmono| #-$n:num)  => do
    let metadata ← MkLExprParams.defaultMetadata T
    let tMono ← mkAppM ``LExprParams.mono #[MkLExprParams.toExpr T]
    let intVal := mkNegLit n
    let lconstVal ← mkAppM ``LConst.intConst #[intVal]
    return mkAppN (.const ``LExpr.const []) #[tMono, ← mkLocTy tMono, metadata, lconstVal]
  | `(lconstmono| #true)    => do
    let metadata ← MkLExprParams.defaultMetadata T
    let tMono ← mkAppM ``LExprParams.mono #[MkLExprParams.toExpr T]
    let lconstVal ← mkAppM ``LConst.boolConst #[toExpr true]
    return mkAppN (.const ``LExpr.const []) #[tMono, ← mkLocTy tMono, metadata, lconstVal]
  | `(lconstmono| #false)   =>  do
    let metadata ← MkLExprParams.defaultMetadata T
    let tMono ← mkAppM ``LExprParams.mono #[MkLExprParams.toExpr T]
    let lconstVal ← mkAppM ``LConst.boolConst #[toExpr false]
    return mkAppN (.const ``LExpr.const []) #[tMono, ← mkLocTy tMono, metadata, lconstVal]
  | `(lconstmono| #$s:ident) => do
    let s := toString s.getId
    -- `0x30000` is `SmtStr.bound`, as in `smtstr!`.
    unless s.toList.all (·.toNat < 0x30000) do
      throwError "the string literal {repr s} has a code point at or above 0x30000, outside \
        SMT-LIB's string alphabet"
    let metadata ← MkLExprParams.defaultMetadata T
    let tMono ← mkAppM ``LExprParams.mono #[MkLExprParams.toExpr T]
    let lconstVal ← mkAppM ``LConst.strConst #[Lean.mkConst ``Strata.Str.Carrier.smt,
      Lean.mkApp (Lean.mkConst ``Strata.SmtStr.ofString!) (Lean.mkStrLit s)]
    return mkAppN (.const ``LExpr.const []) #[tMono, ← mkLocTy tMono, metadata, lconstVal]
  | _ => throwUnsupportedSyntax

declare_syntax_cat lopmono
scoped syntax "~" noWs lidentmono : lopmono
scoped syntax "(" lopmono ":" lmonoty ")" : lopmono
scoped syntax lopmono : lexprmono

meta def elabLOpMono [MkLExprParams T] : Lean.Syntax → MetaM Expr
  | `(lopmono| ~$s:lidentmono)  => do
    let none ← mkNone (mkConst ``LMonoTy)
    let metadata ← MkLExprParams.defaultMetadata T
    let tMono ← mkAppM ``LExprParams.mono #[MkLExprParams.toExpr T]
    return mkAppN (.const ``LExpr.op []) #[tMono, ← mkLocTy tMono, metadata, ← MkLExprParams.elabIdent T s, none]
  | `(lopmono| (~$s:lidentmono : $ty:lmonoty)) => do
    let lmonoty ← Lambda.LTy.Syntax.elabLMonoTy ty
    let lmonoty ← mkSome (mkConst ``LMonoTy) lmonoty
    let metadata ← MkLExprParams.defaultMetadata T
    let tMono ← mkAppM ``LExprParams.mono #[MkLExprParams.toExpr T]
    return mkAppN (.const ``LExpr.op []) #[tMono, ← mkLocTy tMono, metadata, ← MkLExprParams.elabIdent T s, lmonoty]
  | _ => throwUnsupportedSyntax

declare_syntax_cat lbvarmono
scoped syntax "%" noWs num : lbvarmono
meta def elabLBVarMono [MkLExprParams T] : Lean.Syntax → MetaM Expr
  | `(lbvarmono| %$n:num) => do
    let metadata ← MkLExprParams.defaultMetadata T
    let tMono ← mkAppM ``LExprParams.mono #[MkLExprParams.toExpr T]
    return mkAppN (.const ``LExpr.bvar []) #[tMono, ← mkLocTy tMono, metadata, mkNatLit n.getNat]
  | _ => throwUnsupportedSyntax
scoped syntax lbvarmono : lexprmono

declare_syntax_cat lfvarmono
scoped syntax lidentmono : lfvarmono
scoped syntax "(" lidentmono ":" lmonoty ")" : lfvarmono

meta def elabLFVarMono [MkLExprParams T] : Lean.Syntax → MetaM Expr
  | `(lfvarmono| $i:lidentmono) => do
    let none ← mkNone (mkConst ``LMonoTy)
    let metadata ← MkLExprParams.defaultMetadata T
    let tMono ← mkAppM ``LExprParams.mono #[MkLExprParams.toExpr T]
    return mkAppN (.const ``LExpr.read []) #[tMono, ← mkLocTy tMono, metadata, ← MkLExprParams.elabIdent T i, none]
  | `(lfvarmono| ($i:lidentmono : $ty:lmonoty)) => do
    let lmonoty ← Lambda.LTy.Syntax.elabLMonoTy ty
    let lmonoty ← mkSome (mkConst ``LMonoTy) lmonoty
    let metadata ← MkLExprParams.defaultMetadata T
    let tMono ← mkAppM ``LExprParams.mono #[MkLExprParams.toExpr T]
    return mkAppN (.const ``LExpr.read []) #[tMono, ← mkLocTy tMono, metadata, ← MkLExprParams.elabIdent T i, lmonoty]
  | _ => throwUnsupportedSyntax
scoped syntax lfvarmono : lexprmono

declare_syntax_cat mabsmono
declare_syntax_cat mallmono
declare_syntax_cat mexistmono
scoped syntax "λ" lexprmono : mabsmono
scoped syntax "λ" "(" lmonoty ")" ":" lexprmono : mabsmono
scoped syntax "∀" lexprmono : mallmono
scoped syntax "∀" "{" lexprmono "}" lexprmono : mallmono
scoped syntax "∀" "(" lmonoty ")" ":" lexprmono : mallmono
scoped syntax "∀" "(" lmonoty ")" ":" "{" lexprmono "}" lexprmono : mallmono
scoped syntax "∃" lexprmono : mexistmono
scoped syntax "∃" "{" lexprmono "}" lexprmono : mexistmono
scoped syntax "∃" "(" lmonoty ")" ":" lexprmono : mexistmono
scoped syntax "∃" "(" lmonoty ")" ":" "{" lexprmono "}" lexprmono : mexistmono
scoped syntax mabsmono : lexprmono
scoped syntax mallmono : lexprmono
scoped syntax mexistmono : lexprmono
declare_syntax_cat mappmono
scoped syntax "(" lexprmono lexprmono ")" : mappmono
scoped syntax mappmono : lexprmono
declare_syntax_cat meqmono
scoped syntax "==" : meqmono
scoped syntax lexprmono meqmono lexprmono : lexprmono
declare_syntax_cat mifmono
scoped syntax "if" : mifmono
scoped syntax "then" : mifmono
scoped syntax "else" : mifmono
scoped syntax mifmono lexprmono mifmono lexprmono mifmono lexprmono : lexprmono

scoped syntax "(" lexprmono ")" : lexprmono

open LTy.Syntax in
/-- Elaborator for Lambda expressions.

All type annotations in `LExpr` are for monotypes, not polytypes. It's the
user's responsibility to ensure correct usage of type variables (i.e., they're
unique).
-/
meta partial def elabLExprMono [MkLExprParams T] : Lean.Syntax → MetaM Expr
  | `(lexprmono| $c:lconstmono) => elabLConstMono (T:=T) c
  | `(lexprmono| $o:lopmono) => elabLOpMono (T:=T) o
  | `(lexprmono| $b:lbvarmono) => elabLBVarMono (T:=T) b
  | `(lexprmono| $f:lfvarmono) => elabLFVarMono (T:=T) f
  | `(lexprmono| λ $e:lexprmono) => do
     let e' ← elabLExprMono (T:=T) e
     let tMono ← mkAppM ``LExprParams.mono #[MkLExprParams.toExpr T]
     let metadata ← MkLExprParams.defaultMetadata T
     return mkAppN (.const ``LExpr.absUntyped []) #[tMono, ← mkLocTy tMono, metadata, e']
  | `(lexprmono| λ ($mty:lmonoty): $e:lexprmono) => do
     let lmonoty ← Lambda.LTy.Syntax.elabLMonoTy mty
     let lmonoty ← mkSome (mkConst ``LMonoTy) lmonoty
     let e' ← elabLExprMono (T:=T) e
     let tMono ← mkAppM ``LExprParams.mono #[MkLExprParams.toExpr T]
     let metadata ← MkLExprParams.defaultMetadata T
     return mkAppN (.const ``LExpr.abs []) #[tMono, ← mkLocTy tMono, metadata, mkStrLit "", lmonoty, e']
  | `(lexprmono| ∀ $e:lexprmono) => do
     let e' ← elabLExprMono (T:=T) e
     let tMono ← mkAppM ``LExprParams.mono #[MkLExprParams.toExpr T]
     let metadata ← MkLExprParams.defaultMetadata T
     return mkAppN (.const ``LExpr.allUntyped []) #[tMono, ← mkLocTy tMono, metadata, e']
  | `(lexprmono| ∀ {$tr}$e:lexprmono) => do
     let e' ← elabLExprMono (T:=T) e
     let tr' ← elabLExprMono (T:=T) tr
     let tMono ← mkAppM ``LExprParams.mono #[MkLExprParams.toExpr T]
     let metadata ← MkLExprParams.defaultMetadata T
     return mkAppN (.const ``LExpr.allUntypedTr []) #[tMono, ← mkLocTy tMono, metadata, tr', e']
  | `(lexprmono| ∀ ($mty:lmonoty): $e:lexprmono) => do
     let lmonoty ← Lambda.LTy.Syntax.elabLMonoTy mty
     let lmonoty ← mkSome (mkConst ``LMonoTy) lmonoty
     let e' ← elabLExprMono (T:=T) e
     let tMono ← mkAppM ``LExprParams.mono #[MkLExprParams.toExpr T]
     let metadata ← MkLExprParams.defaultMetadata T
     let emptyName := mkStrLit ""
     return mkAppN (.const ``LExpr.all []) #[tMono, ← mkLocTy tMono, metadata, emptyName, lmonoty, e']
  | `(lexprmono| ∀ ($mty:lmonoty):{$tr} $e:lexprmono) => do
     let lmonoty ← Lambda.LTy.Syntax.elabLMonoTy mty
     let lmonoty ← mkSome (mkConst ``LMonoTy) lmonoty
     let e' ← elabLExprMono (T:=T) e
     let tr' ← elabLExprMono (T:=T) tr
     let tMono ← mkAppM ``LExprParams.mono #[MkLExprParams.toExpr T]
     let metadata ← MkLExprParams.defaultMetadata T
     let emptyName := mkStrLit ""
     return mkAppN (.const ``LExpr.allTr []) #[tMono, ← mkLocTy tMono, metadata, emptyName, lmonoty, tr', e']
  | `(lexprmono| ∃ ($mty:lmonoty): $e:lexprmono) => do
     let lmonoty ← Lambda.LTy.Syntax.elabLMonoTy mty
     let lmonoty ← mkSome (mkConst ``LMonoTy) lmonoty
     let e' ← elabLExprMono (T:=T) e
     let tMono ← mkAppM ``LExprParams.mono #[MkLExprParams.toExpr T]
     let metadata ← MkLExprParams.defaultMetadata T
     let emptyName := mkStrLit ""
     return mkAppN (.const ``LExpr.exist []) #[tMono, ← mkLocTy tMono, metadata, emptyName, lmonoty, e']
  | `(lexprmono| ∃ ($mty:lmonoty):{$tr} $e:lexprmono) => do
     let lmonoty ← Lambda.LTy.Syntax.elabLMonoTy mty
     let lmonoty ← mkSome (mkConst ``LMonoTy) lmonoty
     let e' ← elabLExprMono (T:=T) e
     let tr' ← elabLExprMono (T:=T) tr
     let tMono ← mkAppM ``LExprParams.mono #[MkLExprParams.toExpr T]
     let metadata ← MkLExprParams.defaultMetadata T
     let emptyName := mkStrLit ""
     return mkAppN (.const ``LExpr.existTr []) #[tMono, ← mkLocTy tMono, metadata, emptyName, lmonoty, tr', e']
  | `(lexprmono| ∃ $e:lexprmono) => do
     let e' ← elabLExprMono (T:=T) e
     let metadata ← MkLExprParams.defaultMetadata T
     let tMono ← mkAppM ``LExprParams.mono #[MkLExprParams.toExpr T]
     return mkAppN (.const ``LExpr.existUntyped []) #[tMono, ← mkLocTy tMono, metadata, e']
  | `(lexprmono| ∃{$tr} $e:lexprmono) => do
     let e' ← elabLExprMono (T:=T) e
     let tr' ← elabLExprMono (T:=T) tr
     let metadata ← MkLExprParams.defaultMetadata T
     let tMono ← mkAppM ``LExprParams.mono #[MkLExprParams.toExpr T]
     return mkAppN (.const ``LExpr.existUntypedTr []) #[tMono, ← mkLocTy tMono, metadata, tr', e']
  | `(lexprmono| ($e1:lexprmono $e2:lexprmono)) => do
     let e1' ← elabLExprMono (T:=T) e1
     let e2' ← elabLExprMono (T:=T) e2
     let metadata ← MkLExprParams.defaultMetadata T
     let tMono ← mkAppM ``LExprParams.mono #[MkLExprParams.toExpr T]
     return mkAppN (.const ``LExpr.app []) #[tMono, ← mkLocTy tMono, metadata, e1', e2']
  | `(lexprmono| $e1:lexprmono == $e2:lexprmono) => do
     let e1' ← elabLExprMono (T:=T) e1
     let e2' ← elabLExprMono (T:=T) e2
     let metadata ← MkLExprParams.defaultMetadata T
     let tMono ← mkAppM ``LExprParams.mono #[MkLExprParams.toExpr T]
     return mkAppN (.const ``LExpr.eq []) #[tMono, ← mkLocTy tMono, metadata, e1', e2']
  | `(lexprmono| if $e1:lexprmono then $e2:lexprmono else $e3:lexprmono) => do
     let e1' ← elabLExprMono (T:=T) e1
     let e2' ← elabLExprMono (T:=T) e2
     let e3' ← elabLExprMono (T:=T) e3
     let metadata ← MkLExprParams.defaultMetadata T
     let tMono ← mkAppM ``LExprParams.mono #[MkLExprParams.toExpr T]
     return mkAppN (.const ``LExpr.ite []) #[tMono, ← mkLocTy tMono, metadata, e1', e2', e3']
  | `(lexprmono| ($e:lexprmono)) => elabLExprMono (T:=T) e
  | _ => throwUnsupportedSyntax

scoped syntax ident : lidentmono
/-- Elaborator for String identifiers, construct a String instance -/
meta def elabStrIdent : Lean.Syntax → MetaM Expr
  | `(lidentmono| $s:ident) => do
    let s := s.getId
    return mkAppN (.const `Lambda.Identifier.mk []) #[.const ``Unit [], mkStrLit s.toString, .const ``Unit.unit []]
  | _ => throwUnsupportedSyntax

-- Unit metadata, Unit IDMeta
meta instance : MkLExprParams ⟨Unit, Unit⟩ where
  elabIdent := elabStrIdent
  toExpr := mkApp2 (mkConst ``LExprParams.mk) (mkConst ``Unit) (mkConst ``Unit)

elab "esM[" e:lexprmono "]" : term => elabLExprMono (T:=⟨Unit, Unit⟩) e

-- Syntax tests moved to StrataTest/DL/Lambda/LExprSyntaxTests.lean

end SyntaxMono



/-
Syntax for conveniently building `LExpr` terms with `LTy`, scoped under the namespace
`LExpr.Syntax`.
-/
namespace Syntax
open Lean Elab Meta

-- Although T is not used in the class, it makes it possible to create instances
-- so that toExpr is meant to be typed
meta class MkLExprParams (T: LExprParams) where
  elabIdent : Lean.Syntax → MetaM Expr
  toExpr : Expr
  /-- Metadata attached to every node built by the `lexprmono` elaborator. -/
  defaultMetadata : MetaM Expr := mkAppM ``Unit.unit #[]

declare_syntax_cat lident

declare_syntax_cat lexpr

-- We expect that `LExpr` will support at least Boolean constants because
-- it includes an if-then-else construct. Here we define a syntactic category
-- for booleans, and also -- for practical reasons -- integers as well.
declare_syntax_cat lconst
declare_syntax_cat lnum
scoped syntax "#" noWs num : lnum
scoped syntax "#" noWs "-" noWs num : lnum
scoped syntax lnum : lconst
declare_syntax_cat lbool
scoped syntax "#true" : lbool
scoped syntax "#false" : lbool
scoped syntax lbool : lconst
scoped syntax "#" noWs ident : lconst
scoped syntax "(" lconst ":" lty ")" : lconst
scoped syntax lconst : lexpr

meta def mkIntLit (n: NumLit) : Expr := Expr.app (.const ``Int.ofNat []) (mkNatLit n.getNat)
meta def mkNegLit (n: NumLit) := Expr.app (.const ``Int.neg []) (mkIntLit n)

meta def elabLConst [MkLExprParams T] : Lean.Syntax → MetaM Expr
  | `(lconst| #$n:num)  => do
    let metadata ← MkLExprParams.defaultMetadata T
    let baseParams := MkLExprParams.toExpr T
    let tParams := mkApp2 (mkConst ``LExprParamsT.mk) baseParams (mkConst ``LTy)
    let lconstVal ← mkAppM ``LConst.intConst #[mkIntLit n]
    return mkAppN (.const ``LExpr.const []) #[tParams, ← mkLocTy tParams, metadata, lconstVal]
  | `(lconst| #-$n:num) => do
    let metadata ← MkLExprParams.defaultMetadata T
    let baseParams := MkLExprParams.toExpr T
    let tParams := mkApp2 (mkConst ``LExprParamsT.mk) baseParams (mkConst ``LTy)
    let lconstVal ← mkAppM ``LConst.intConst #[mkNegLit n]
    return mkAppN (.const ``LExpr.const []) #[tParams, ← mkLocTy tParams, metadata, lconstVal]
  | `(lconst| #true)    => do
    let metadata ← MkLExprParams.defaultMetadata T
    let baseParams := MkLExprParams.toExpr T
    let tParams := mkApp2 (mkConst ``LExprParamsT.mk) baseParams (mkConst ``LTy)
    return mkAppN (.const ``LExpr.boolConst []) #[tParams, ← mkLocTy tParams, metadata, toExpr true]
  | `(lconst| #false)   =>  do
    let metadata ← MkLExprParams.defaultMetadata T
    let baseParams := MkLExprParams.toExpr T
    let tParams := mkApp2 (mkConst ``LExprParamsT.mk) baseParams (mkConst ``LTy)
    return mkAppN (.const ``LExpr.boolConst []) #[tParams, ← mkLocTy tParams, metadata, toExpr false]
  | `(lconst| #$s:ident) => do
    let s := toString s.getId
    let metadata ← MkLExprParams.defaultMetadata T
    let baseParams := MkLExprParams.toExpr T
    let tParams := mkApp2 (mkConst ``LExprParamsT.mk) baseParams (mkConst ``LTy)
    return mkAppN (.const ``LExpr.const []) #[tParams, ← mkLocTy tParams, metadata, mkStrLit s]
  | _ => throwUnsupportedSyntax

declare_syntax_cat lop
scoped syntax "~" noWs lident : lop
scoped syntax "(" lop ":" lty ")" : lop
scoped syntax lop : lexpr

meta def elabLOp [MkLExprParams T] : Lean.Syntax → MetaM Expr
  | `(lop| ~$s:lident)  => do
    let none ← mkNone (mkConst ``LTy)
    let ident ← MkLExprParams.elabIdent T s
    let metadata ← MkLExprParams.defaultMetadata T
    let baseParams := MkLExprParams.toExpr T
    let tParams := mkApp2 (mkConst ``LExprParamsT.mk) baseParams (mkConst ``LTy)
    return mkAppN (.const ``LExpr.op []) #[tParams, ← mkLocTy tParams, metadata, ident, none]
  | `(lop| (~$s:lident : $ty:lty)) => do
    let lty ← Lambda.LTy.Syntax.elabLTy ty
    let lty ← mkSome (mkConst ``LTy) lty
    let metadata ← MkLExprParams.defaultMetadata T
    let baseParams := MkLExprParams.toExpr T
    let tParams := mkApp2 (mkConst ``LExprParamsT.mk) baseParams (mkConst ``LTy)
    return mkAppN (.const ``LExpr.op []) #[tParams, ← mkLocTy tParams, metadata, ← MkLExprParams.elabIdent T s, lty]
  | _ => throwUnsupportedSyntax

declare_syntax_cat lbvar
scoped syntax "%" noWs num : lbvar

meta def elabLBVar [MkLExprParams T] : Lean.Syntax → MetaM Expr
  | `(lbvar| %$n:num) => do
    let metadata ← MkLExprParams.defaultMetadata T
    let baseParams := MkLExprParams.toExpr T
    let tParams := mkApp2 (mkConst ``LExprParamsT.mk) baseParams (mkConst ``LTy)
    return mkAppN (.const ``LExpr.bvar []) #[tParams, ← mkLocTy tParams, metadata, mkNatLit n.getNat]
  | _ => throwUnsupportedSyntax
scoped syntax lbvar : lexpr

declare_syntax_cat lfvar
scoped syntax lident : lfvar
scoped syntax "(" lident ":" lty ")" : lfvar

meta def elabLFVar [MkLExprParams T] : Lean.Syntax → MetaM Expr
  | `(lfvar| $i:lident) => do
    let none ← mkNone (mkConst ``LTy)
    let metadata ← MkLExprParams.defaultMetadata T
    let baseParams := MkLExprParams.toExpr T
    let tParams := mkApp2 (mkConst ``LExprParamsT.mk) baseParams (mkConst ``LTy)
    return mkAppN (.const ``LExpr.read []) #[tParams, ← mkLocTy tParams, metadata, ← MkLExprParams.elabIdent T i, none]
  | `(lfvar| ($i:lident : $ty:lty)) => do
    let lty ← Lambda.LTy.Syntax.elabLTy ty
    let lty ← mkSome (mkConst ``LTy) lty
    let metadata ← MkLExprParams.defaultMetadata T
    let baseParams := MkLExprParams.toExpr T
    let tParams := mkApp2 (mkConst ``LExprParamsT.mk) baseParams (mkConst ``LTy)
    return mkAppN (.const ``LExpr.read []) #[tParams, ← mkLocTy tParams, metadata, ← MkLExprParams.elabIdent T i, lty]
  | _ => throwUnsupportedSyntax
scoped syntax lfvar : lexpr

declare_syntax_cat mabs
declare_syntax_cat mall
declare_syntax_cat mexist
scoped syntax "λ" lexpr : mabs
scoped syntax "λ" "(" lty ")" ":" lexpr : mabs
scoped syntax "∀" lexpr : mall
scoped syntax "∀" "{" lexpr "}" lexpr : mall
scoped syntax "∀" "(" lty ")" ":" lexpr : mall
scoped syntax "∀" "(" lty ")" ":" "{" lexpr "}" lexpr : mall
scoped syntax "∃" lexpr : mexist
scoped syntax "∃" "{" lexpr "}" lexpr : mexist
scoped syntax "∃" "(" lty ")" ":" lexpr : mexist
scoped syntax "∃" "(" lty ")" ":" "{" lexpr "}" lexpr : mexist
scoped syntax mabs : lexpr
scoped syntax mall : lexpr
scoped syntax mexist : lexpr
declare_syntax_cat mapp
scoped syntax "(" lexpr lexpr ")" : mapp
scoped syntax mapp : lexpr
declare_syntax_cat meq
scoped syntax "==" : meq
scoped syntax lexpr meq lexpr : lexpr
declare_syntax_cat mif
scoped syntax "if" : mif
scoped syntax "then" : mif
scoped syntax "else" : mif
scoped syntax mif lexpr mif lexpr mif lexpr : lexpr

scoped syntax "(" lexpr ")" : lexpr

open LTy.Syntax in
/-- Elaborator for Lambda expressions.

It's the user's responsibility to ensure correct usage of type variables (i.e., they're
unique).
-/
meta partial def elabLExpr [MkLExprParams T] : Lean.Syntax → MetaM Expr
  | `(lexpr| $c:lconst) => elabLConst (T:=T) c
  | `(lexpr| $o:lop) => elabLOp (T:=T) o
  | `(lexpr| $b:lbvar) => elabLBVar (T:=T) b
  | `(lexpr| $f:lfvar) => elabLFVar (T:=T) f
  | `(lexpr| λ $e:lexpr) => do
     let e' ← elabLExpr (T:=T) e
     let metadata ← MkLExprParams.defaultMetadata T
     let baseParams := MkLExprParams.toExpr T
     let tParams := mkApp2 (mkConst ``LExprParamsT.mk) baseParams (mkConst ``LTy)
     return mkAppN (.const ``LExpr.absUntyped []) #[tParams, ← mkLocTy tParams, metadata, e']
  | `(lexpr| λ ($mty:lty): $e:lexpr) => do
     let lty ← Lambda.LTy.Syntax.elabLTy mty
     let lty ← mkSome (mkConst ``LTy) lty
     let e' ← elabLExpr (T:=T) e
     let metadata ← MkLExprParams.defaultMetadata T
     let baseParams := MkLExprParams.toExpr T
     let tParams := mkApp2 (mkConst ``LExprParamsT.mk) baseParams (mkConst ``LTy)
     return mkAppN (.const ``LExpr.abs []) #[tParams, ← mkLocTy tParams, metadata, mkStrLit "", lty, e']
  | `(lexpr| ∀ $e:lexpr) => do
     let e' ← elabLExpr (T:=T) e
     let metadata ← MkLExprParams.defaultMetadata T
     let baseParams := MkLExprParams.toExpr T
     let tParams := mkApp2 (mkConst ``LExprParamsT.mk) baseParams (mkConst ``LTy)
     return mkAppN (.const ``LExpr.allUntyped []) #[tParams, ← mkLocTy tParams, metadata, e']
  | `(lexpr| ∀{$tr}$e:lexpr) => do
     let e' ← elabLExpr (T:=T) e
     let tr' ← elabLExpr (T:=T) tr
     let metadata ← MkLExprParams.defaultMetadata T
     let baseParams := MkLExprParams.toExpr T
     let tParams := mkApp2 (mkConst ``LExprParamsT.mk) baseParams (mkConst ``LTy)
     return mkAppN (.const ``LExpr.allUntypedTr []) #[tParams, ← mkLocTy tParams, metadata, tr', e']
  | `(lexpr| ∀ ($mty:lty): $e:lexpr) => do
     let lty ← Lambda.LTy.Syntax.elabLTy mty
     let lty ← mkSome (mkConst ``LTy) lty
     let e' ← elabLExpr (T:=T) e
     let metadata ← MkLExprParams.defaultMetadata T
     let baseParams := MkLExprParams.toExpr T
     let tParams := mkApp2 (mkConst ``LExprParamsT.mk) baseParams (mkConst ``LTy)
     let emptyName := mkStrLit ""
     return mkAppN (.const ``LExpr.all []) #[tParams, ← mkLocTy tParams, metadata, emptyName, lty, e']
  | `(lexpr| ∀ ($mty:lty): {$tr}$e:lexpr) => do
     let lty ← Lambda.LTy.Syntax.elabLTy mty
     let lty ← mkSome (mkConst ``LTy) lty
     let e' ← elabLExpr (T:=T) e
     let tr' ← elabLExpr (T:=T) tr
     let metadata ← MkLExprParams.defaultMetadata T
     let baseParams := MkLExprParams.toExpr T
     let tParams := mkApp2 (mkConst ``LExprParamsT.mk) baseParams (mkConst ``LTy)
     let emptyName := mkStrLit ""
     return mkAppN (.const ``LExpr.allTr []) #[tParams, ← mkLocTy tParams, metadata, emptyName, lty, tr', e']
  | `(lexpr| ∃ ($mty:lty): $e:lexpr) => do
     let lty ← Lambda.LTy.Syntax.elabLTy mty
     let lty ← mkSome (mkConst ``LTy) lty
     let e' ← elabLExpr (T:=T) e
     let metadata ← MkLExprParams.defaultMetadata T
     let baseParams := MkLExprParams.toExpr T
     let tParams := mkApp2 (mkConst ``LExprParamsT.mk) baseParams (mkConst ``LTy)
     let emptyName := mkStrLit ""
     return mkAppN (.const ``LExpr.exist []) #[tParams, ← mkLocTy tParams, metadata, emptyName, lty, e']
  | `(lexpr| ∃ ($mty:lty): {$tr}$e:lexpr) => do
     let lty ← Lambda.LTy.Syntax.elabLTy mty
     let lty ← mkSome (mkConst ``LTy) lty
     let e' ← elabLExpr (T:=T) e
     let tr' ← elabLExpr (T:=T) tr
     let metadata ← MkLExprParams.defaultMetadata T
     let baseParams := MkLExprParams.toExpr T
     let tParams := mkApp2 (mkConst ``LExprParamsT.mk) baseParams (mkConst ``LTy)
     let emptyName := mkStrLit ""
     return mkAppN (.const ``LExpr.existTr []) #[tParams, ← mkLocTy tParams, metadata, emptyName, lty, tr', e']
  | `(lexpr| ∃ $e:lexpr) => do
     let e' ← elabLExpr (T:=T) e
     let metadata ← MkLExprParams.defaultMetadata T
     let baseParams := MkLExprParams.toExpr T
     let tParams := mkApp2 (mkConst ``LExprParamsT.mk) baseParams (mkConst ``LTy)
     return mkAppN (.const ``LExpr.existUntyped []) #[tParams, ← mkLocTy tParams, metadata, e']
  | `(lexpr| ∃ {$tr} $e:lexpr) => do
     let e' ← elabLExpr (T:=T) e
     let tr' ← elabLExpr (T:=T) tr
     let metadata ← MkLExprParams.defaultMetadata T
     let baseParams := MkLExprParams.toExpr T
     let tParams := mkApp2 (mkConst ``LExprParamsT.mk) baseParams (mkConst ``LTy)
     return mkAppN (.const ``LExpr.existUntypedTr []) #[tParams, ← mkLocTy tParams, metadata, tr', e']
  | `(lexpr| ($e1:lexpr $e2:lexpr)) => do
     let e1' ← elabLExpr (T:=T) e1
     let e2' ← elabLExpr (T:=T) e2
     let metadata ← MkLExprParams.defaultMetadata T
     let baseParams := MkLExprParams.toExpr T
     let tParams := mkApp2 (mkConst ``LExprParamsT.mk) baseParams (mkConst ``LTy)
     return mkAppN (.const ``LExpr.app []) #[tParams, ← mkLocTy tParams, metadata, e1', e2']
  | `(lexpr| $e1:lexpr == $e2:lexpr) => do
     let e1' ← elabLExpr (T:=T) e1
     let e2' ← elabLExpr (T:=T) e2
     let metadata ← MkLExprParams.defaultMetadata T
     let baseParams := MkLExprParams.toExpr T
     let tParams := mkApp2 (mkConst ``LExprParamsT.mk) baseParams (mkConst ``LTy)
     return mkAppN (.const ``LExpr.eq []) #[tParams, ← mkLocTy tParams, metadata, e1', e2']
  | `(lexpr| if $e1:lexpr then $e2:lexpr else $e3:lexpr) => do
     let e1' ← elabLExpr (T:=T) e1
     let e2' ← elabLExpr (T:=T) e2
     let e3' ← elabLExpr (T:=T) e3
     let metadata ← MkLExprParams.defaultMetadata T
     let baseParams := MkLExprParams.toExpr T
     let tParams := mkApp2 (mkConst ``LExprParamsT.mk) baseParams (mkConst ``LTy)
     return mkAppN (.const ``LExpr.ite []) #[tParams, ← mkLocTy tParams, metadata, e1', e2', e3']
  | `(lexpr| ($e:lexpr)) => elabLExpr (T:=T) e
  | _ => throwUnsupportedSyntax

scoped syntax ident : lident
/-- Elaborator for String identifiers, construct a String instance -/
meta def elabStrIdent : Lean.Syntax → MetaM Expr
  | `(lident| $s:ident) => do
    let s := s.getId
    return mkAppN (.const `Lambda.Identifier.mk []) #[.const ``Unit [], mkStrLit s.toString, .const ``Unit.unit []]
  | _ => throwUnsupportedSyntax

meta instance : MkLExprParams ⟨Unit, Unit⟩ where
  elabIdent := elabStrIdent
  toExpr := mkApp2 (mkConst ``LExprParams.mk) (mkConst ``Unit) (mkConst ``Unit)

elab "es[" e:lexpr "]" : term => elabLExpr (T:=⟨Unit, Unit⟩) e

-- Syntax tests moved to StrataTest/DL/Lambda/LExprSyntaxTests.lean

end Syntax

---------------------------------------------------------------------

/-- `mkApp` distributes over list append. -/
theorem mkApp_append {T : LExprParamsT}
    (m : T.base.Metadata) (fn : LExpr T L)
    (xs ys : List (LExpr T L)) :
    LExpr.mkApp m fn (xs ++ ys) = LExpr.mkApp m (LExpr.mkApp m fn xs) ys := by
  induction xs generalizing fn with
  | nil => simp [LExpr.mkApp]
  | cons x rest ih => simp [LExpr.mkApp, ih]

/-- `eraseMetadata` commutes with `mkApp`. -/
theorem eraseMetadata_mkApp {T : LExprParamsT}
    (m : T.base.Metadata) (op : LExpr T L) (args : List (LExpr T L)) :
    (LExpr.mkApp m op args).eraseMetadata =
      LExpr.mkApp () op.eraseMetadata (args.map LExpr.eraseMetadata) := by
  induction args generalizing op with
  | nil => simp [LExpr.mkApp]
  | cons a rest ih =>
    simp only [LExpr.mkApp, List.map]
    exact ih (.app m op a)

---------------------------------------------------------------------

end LExpr

/-! ### Substituting sorts for opaque types

`LConst.substOpaque σ` and `LExpr.substOpaque σ` replace every nullary type constructor that `σ`
maps by its sort, in the sorts of a constant and in the type annotations of an expression
(`LSort.substOpaque`, `LMonoTy.substOpaque`). -/

mutual
/-- Replace, in the sorts of a constant and of the constants in it, every nullary type
    constructor that `σ` maps by its sort. -/
@[expose] def LConst.substOpaque (σ : OpaqueTypeSubst) : LConst → LConst
  | .intConst i => .intConst i
  | .strConst c x => .strConst c x
  | .rationalConst r => .rationalConst r
  | .bitvecConst n b => .bitvecConst n b
  | .boolConst b => .boolConst b
  | .mapConst k v d ⟨es⟩ =>
    .mapConst (k.substOpaque σ) (v.substOpaque σ) (d.substOpaque σ)
      ⟨LConst.substOpaqueEntries σ es⟩
  | .sequenceConst a ⟨es⟩ => .sequenceConst (a.substOpaque σ) ⟨LConst.substOpaqueElems σ es⟩
  | .dataConst n as s ⟨es⟩ =>
    .dataConst n (LSort.substOpaque.map σ as) (s.substOpaque σ) ⟨LConst.substOpaqueElems σ es⟩
/-- `LConst.substOpaque` on the keys and values of map entries. -/
@[expose] def LConst.substOpaqueEntries (σ : OpaqueTypeSubst) :
    List (LConst × LConst) → List (LConst × LConst)
  | [] => []
  | (a, b) :: rest => (a.substOpaque σ, b.substOpaque σ) :: LConst.substOpaqueEntries σ rest
/-- `LConst.substOpaque` on a list of constants. -/
@[expose] def LConst.substOpaqueElems (σ : OpaqueTypeSubst) : List LConst → List LConst
  | [] => []
  | a :: rest => a.substOpaque σ :: LConst.substOpaqueElems σ rest
end

mutual
/-- Every datatype value in the literal keeps a datatype sort (`LSort.isDataSort`) under `σ`.
    A datatype value whose own sort is an opaque type that `σ` replaces by a built-in sort would
    stop being well typed; no constructor builds one. -/
@[expose] def LConst.dataSortsKept (σ : OpaqueTypeSubst) : LConst → Bool
  | .intConst _ | .strConst _ _ | .rationalConst _ | .bitvecConst _ _ | .boolConst _ => true
  | .mapConst _ _ d ⟨es⟩ => d.dataSortsKept σ && LConst.dataSortsKeptEntries σ es
  | .sequenceConst _ ⟨es⟩ => LConst.dataSortsKeptElems σ es
  | .dataConst _ _ s ⟨es⟩ => (s.substOpaque σ).isDataSort && LConst.dataSortsKeptElems σ es
/-- `LConst.dataSortsKept` for every key and value of map entries. -/
@[expose] def LConst.dataSortsKeptEntries (σ : OpaqueTypeSubst) : List (LConst × LConst) → Bool
  | [] => true
  | (a, b) :: rest =>
    a.dataSortsKept σ && b.dataSortsKept σ && LConst.dataSortsKeptEntries σ rest
/-- `LConst.dataSortsKept` for every element of a list. -/
@[expose] def LConst.dataSortsKeptElems (σ : OpaqueTypeSubst) : List LConst → Bool
  | [] => true
  | a :: rest => a.dataSortsKept σ && LConst.dataSortsKeptElems σ rest
end

/-- Replace, in the type annotations of an expression and the sorts of its constants, every
    nullary type constructor that `σ` maps by its sort. -/
@[expose] def LExpr.substOpaque {T : LExprParams} (σ : OpaqueTypeSubst) :
    LExprM T → LExprM T
  | .const m c => .const m (c.substOpaque σ)
  | .op m o ty => .op m o (ty.map (LMonoTy.substOpaque σ))
  | .bvar m i => .bvar m i
  | .read m x ty => .read m x (ty.map (LMonoTy.substOpaque σ))
  | .abs m n ty e => .abs m n (ty.map (LMonoTy.substOpaque σ)) (e.substOpaque σ)
  | .quant m k n ty tr e =>
    .quant m k n (ty.map (LMonoTy.substOpaque σ)) (tr.substOpaque σ) (e.substOpaque σ)
  | .app m f a => .app m (f.substOpaque σ) (a.substOpaque σ)
  | .ite m c t e => .ite m (c.substOpaque σ) (t.substOpaque σ) (e.substOpaque σ)
  | .eq m a b => .eq m (a.substOpaque σ) (b.substOpaque σ)

/-! ### Renaming free variables by name and annotation

`LExpr.relabelFvars ρ` renames each free-variable occurrence by its name and annotation. Renaming
the occurrences of one name at two annotations apart gives two variables, so a valuation can give
them different values. It differs from Core's `Expression.renameFvars`, which renames by a list
of pairs of names. -/

/-- Rename each free-variable occurrence `x : ty` to `ρ x ty`. -/
@[expose] def LExpr.relabelFvars {T : LExprParams}
    (ρ : Identifier T.IDMeta → Option LMonoTy → Identifier T.IDMeta) :
    LExprM T → LExprM T
  | .const m c => .const m c
  | .op m o ty => .op m o ty
  | .bvar m i => .bvar m i
  | .read m x ty => .read m (ρ x ty) ty
  | .abs m n ty e => .abs m n ty (e.relabelFvars ρ)
  | .quant m k n ty tr e => .quant m k n ty (tr.relabelFvars ρ) (e.relabelFvars ρ)
  | .app m f a => .app m (f.relabelFvars ρ) (a.relabelFvars ρ)
  | .ite m c t e => .ite m (c.relabelFvars ρ) (t.relabelFvars ρ) (e.relabelFvars ρ)
  | .eq m a b => .eq m (a.relabelFvars ρ) (b.relabelFvars ρ)

/-! ### Renaming operators

`LExpr.renameOps g` renames each operator by its name and annotation, and the operator of each
datatype value inside a constant (`LConst.renameData`). -/

mutual
/-- Rename the operator of every datatype value in a constant, of sort `srt`
    (`LSort.mkArrow sort argSorts`), from `n` to `f n srt`. -/
@[expose] def LConst.renameData (f : String → LSort → String) : LConst → LConst
  | .intConst i => .intConst i
  | .strConst c x => .strConst c x
  | .rationalConst r => .rationalConst r
  | .bitvecConst n b => .bitvecConst n b
  | .boolConst b => .boolConst b
  | .mapConst k v d ⟨es⟩ => .mapConst k v (d.renameData f) ⟨LConst.renameDataEntries f es⟩
  | .sequenceConst a ⟨es⟩ => .sequenceConst a ⟨LConst.renameDataElems f es⟩
  | .dataConst n as s ⟨es⟩ =>
    .dataConst (f n (LSort.mkArrow s as)) as s ⟨LConst.renameDataElems f es⟩
/-- `LConst.renameData` on the keys and values of map entries. -/
@[expose] def LConst.renameDataEntries (f : String → LSort → String) :
    List (LConst × LConst) → List (LConst × LConst)
  | [] => []
  | (a, b) :: rest => (a.renameData f, b.renameData f) :: LConst.renameDataEntries f rest
/-- `LConst.renameData` on a list of constants. -/
@[expose] def LConst.renameDataElems (f : String → LSort → String) : List LConst → List LConst
  | [] => []
  | a :: rest => a.renameData f :: LConst.renameDataElems f rest
end

/-- The name `g` renames the operator `n` of a datatype value of sort `srt` to: the name of `g`
    applied to `n` at the type naming `srt`. -/
@[expose] def dataRen {T : LExprParams} [Inhabited T.IDMeta]
    (g : Identifier T.IDMeta → Option LMonoTy → Identifier T.IDMeta) (n : String) (srt : LSort) :
    String :=
  (g ⟨n, default⟩ (some srt.toMonoTy)).name

/-- Rename every operator `o` annotated `ty` to `g o ty`, keeping metadata and
    annotations, and the operator of every datatype value inside a constant by `dataRen g`. -/
@[expose] def LExpr.renameOps {T : LExprParams} [Inhabited T.IDMeta]
    (g : Identifier T.IDMeta → Option LMonoTy → Identifier T.IDMeta) :
    LExprM T → LExprM T
  | .const m c => .const m (c.renameData (dataRen g))
  | .op m o ty => .op m (g o ty) ty
  | .bvar m i => .bvar m i
  | .read m x ty => .read m x ty
  | .abs m n ty e => .abs m n ty (renameOps g e)
  | .quant m k n ty tr e => .quant m k n ty (renameOps g tr) (renameOps g e)
  | .app m f a => .app m (renameOps g f) (renameOps g a)
  | .ite m c t e => .ite m (renameOps g c) (renameOps g t) (renameOps g e)
  | .eq m a b => .eq m (renameOps g a) (renameOps g b)

/-! ### Type names -/

mutual
/-- Every type constructor name the sorts of a constant and of the constants in it mention
    satisfies `p`. -/
@[expose] def LConst.allTyNames (p : String → Bool) : LConst → Bool
  | .intConst _ | .strConst _ _ | .rationalConst _ | .bitvecConst _ _ | .boolConst _ => true
  | .mapConst k v d ⟨es⟩ =>
    k.allTyNames p && v.allTyNames p && d.allTyNames p && LConst.allTyNamesEntries p es
  | .sequenceConst a ⟨es⟩ => a.allTyNames p && LConst.allTyNamesElems p es
  | .dataConst _ as s ⟨es⟩ =>
    LSort.allTyNames.map p as && s.allTyNames p && LConst.allTyNamesElems p es
/-- `LConst.allTyNames` for every key and value of map entries. -/
@[expose] def LConst.allTyNamesEntries (p : String → Bool) : List (LConst × LConst) → Bool
  | [] => true
  | (a, b) :: rest => a.allTyNames p && b.allTyNames p && LConst.allTyNamesEntries p rest
/-- `LConst.allTyNames` for every element of a list. -/
@[expose] def LConst.allTyNamesElems (p : String → Bool) : List LConst → Bool
  | [] => true
  | a :: rest => a.allTyNames p && LConst.allTyNamesElems p rest
end

/-- Every type constructor name the type annotations of an expression and the sorts of its
    constants mention satisfies `p`. -/
@[expose] def LExpr.allTyNames {T : LExprParams} (p : String → Bool) : LExprM T → Bool
  | .const _ c => c.allTyNames p
  | .op _ _ ty => ty.all (·.allTyNames p)
  | .bvar _ _ => true
  | .read _ _ ty => ty.all (·.allTyNames p)
  | .abs _ _ ty e => ty.all (·.allTyNames p) && e.allTyNames p
  | .quant _ _ _ ty tr e => ty.all (·.allTyNames p) && tr.allTyNames p && e.allTyNames p
  | .app _ f a => f.allTyNames p && a.allTyNames p
  | .ite _ c t e => c.allTyNames p && t.allTyNames p && e.allTyNames p
  | .eq _ a b => a.allTyNames p && b.allTyNames p

end -- public section
end Lambda
