/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Expressions
public import Strata.DL.Lambda.LExprLocProps

namespace Cortex

public section

open Imperative

abbrev TypeName := String
abbrev FieldName := String

structure FieldRef where
  owner : TypeName
  field : FieldName
  deriving DecidableEq, Repr, Inhabited, Hashable

/-- The variable that stands for the heap in a location that is not a variable. -/
@[expose] def heapIdent : Core.CoreIdent := ⟨"$heap", ()⟩

set_option genSizeOfSpec false in
/-- The locations an expression of Cortex can read, and a command can write: a variable, a field
    of an object, or an element of an array. The receiver, the array and the index are
    expressions, so a location can be `elem (read (field this items)) i`, and a receiver can be
    a bound variable under a quantifier. That is why `Location` mentions `LExpr` and `LExpr`
    mentions `Location`. The heap is implicit: a field or an element is a location of the single
    heap variable `heapIdent`. -/
inductive Location where
  | var (x : Core.CoreIdent)
  | field (receiver : Lambda.LExpr Core.CoreLParams.mono Location) (f : FieldRef)
  | elem (array index : Lambda.LExpr Core.CoreLParams.mono Location)

/-- Cortex expressions, which read locations. -/
abbrev LocExpr : Type := Lambda.LExpr Core.CoreLParams.mono Location

/-- A readable form of a location, for printing. -/
partial def Location.repr : Location → Nat → Std.Format
  | .var x, _ => "var " ++ Std.format x.name
  | .field r f, _ =>
    let _ : Repr Location := ⟨Location.repr⟩
    "field (" ++ Std.format (_root_.repr r) ++ ") " ++ Std.format (_root_.repr f)
  | .elem a i, _ =>
    let _ : Repr Location := ⟨Location.repr⟩
    "elem (" ++ Std.format (_root_.repr a) ++ ") (" ++ Std.format (_root_.repr i) ++ ")"

instance : Repr Location := ⟨Location.repr⟩

instance : Std.ToFormat Location := ⟨fun l => Location.repr l 0⟩

namespace Sem

/-- The name `C.f` of the field constant of the field `r`. -/
@[expose] def fieldConstName (r : FieldRef) : String := s!"{r.owner}.{r.field}"

end Sem

/-- The metadata of Cortex expressions built by the compiler. -/
@[expose] def LocExpr.loc : Core.ExpressionMetadata := Core.coreLoc

/-- The receiver, the array and the index of a location. -/
@[expose] def Location.exprs : Location → List LocExpr
  | .var _ => []
  | .field r _ => [r]
  | .elem a i => [a, i]

mutual
/-- The variables the erasure of a Cortex expression reads: those it reads, and the heap for a read
    of a field or of an element. -/
@[expose] def LocExpr.hfvs : LocExpr → List Core.CoreIdent
  | .const _ _ => []
  | .op _ _ _ => []
  | .bvar _ _ => []
  | .read _ l _ => Location.hfvs l
  | .abs _ _ _ e => LocExpr.hfvs e
  | .quant _ _ _ _ tr e => LocExpr.hfvs tr ++ LocExpr.hfvs e
  | .app _ f e => LocExpr.hfvs f ++ LocExpr.hfvs e
  | .ite _ c t e => LocExpr.hfvs c ++ LocExpr.hfvs t ++ LocExpr.hfvs e
  | .eq _ a b => LocExpr.hfvs a ++ LocExpr.hfvs b
/-- The variables the erasure of the read of a location reads. -/
@[expose] def Location.hfvs : Location → List Core.CoreIdent
  | .var x => [x]
  | .field r _ => heapIdent :: LocExpr.hfvs r
  | .elem a i => heapIdent :: (LocExpr.hfvs a ++ LocExpr.hfvs i)
end

/-- Whether a Cortex expression reads a location that is not a variable. -/
@[expose] def LocExpr.hasRead : LocExpr → Bool
  | .const _ _ => false
  | .op _ _ _ => false
  | .bvar _ _ => false
  | .read _ (.var _) _ => false
  | .read _ _ _ => true
  | .abs _ _ _ e => LocExpr.hasRead e
  | .quant _ _ _ _ tr e => LocExpr.hasRead tr || LocExpr.hasRead e
  | .app _ f e => LocExpr.hasRead f || LocExpr.hasRead e
  | .ite _ c t e => LocExpr.hasRead c || LocExpr.hasRead t || LocExpr.hasRead e
  | .eq _ a b => LocExpr.hasRead a || LocExpr.hasRead b


/-- An expression that reads a location that is not a variable names the heap variable in the
erasure. -/
theorem LocExpr.heapIdent_mem_hfvs_of_hasRead : ∀ e : LocExpr, e.hasRead = true →
    heapIdent ∈ LocExpr.hfvs e
  | .const _ _, h => by simp [LocExpr.hasRead] at h
  | .op _ _ _, h => by simp [LocExpr.hasRead] at h
  | .bvar _ _, h => by simp [LocExpr.hasRead] at h
  | .read _ (.var _) _, h => by simp [LocExpr.hasRead] at h
  | .read _ (.field _ _) _, _ => by simp [LocExpr.hfvs, Location.hfvs]
  | .read _ (.elem _ _) _, _ => by simp [LocExpr.hfvs, Location.hfvs]
  | .abs _ _ _ e, h => LocExpr.heapIdent_mem_hfvs_of_hasRead e h
  | .quant _ _ _ _ tr e, h => by
    simp only [LocExpr.hasRead, Bool.or_eq_true] at h
    rcases h with h | h
    · simp [LocExpr.hfvs, LocExpr.heapIdent_mem_hfvs_of_hasRead tr h]
    · simp [LocExpr.hfvs, LocExpr.heapIdent_mem_hfvs_of_hasRead e h]
  | .app _ f e, h => by
    simp only [LocExpr.hasRead, Bool.or_eq_true] at h
    rcases h with h | h
    · simp [LocExpr.hfvs, LocExpr.heapIdent_mem_hfvs_of_hasRead f h]
    · simp [LocExpr.hfvs, LocExpr.heapIdent_mem_hfvs_of_hasRead e h]
  | .ite _ c t e, h => by
    simp only [LocExpr.hasRead, Bool.or_eq_true] at h
    rcases h with (h | h) | h
    · simp [LocExpr.hfvs, LocExpr.heapIdent_mem_hfvs_of_hasRead c h]
    · simp [LocExpr.hfvs, LocExpr.heapIdent_mem_hfvs_of_hasRead t h]
    · simp [LocExpr.hfvs, LocExpr.heapIdent_mem_hfvs_of_hasRead e h]
  | .eq _ a b, h => by
    simp only [LocExpr.hasRead, Bool.or_eq_true] at h
    rcases h with h | h
    · simp [LocExpr.hfvs, LocExpr.heapIdent_mem_hfvs_of_hasRead a h]
    · simp [LocExpr.hfvs, LocExpr.heapIdent_mem_hfvs_of_hasRead b h]






mutual
/-- The expression with each read of a field replaced by `g` of the field and of the receiver,
    itself lowered; a read that `g` does not lower, and a read of an element, is kept, with its
    receiver, array and index lowered; the body of a quantifier whose binder type `gq` wraps is
    the wrapped, lowered body. -/
@[expose] def LocExpr.lowerReads (g : FieldRef → LocExpr → Option LocExpr)
    (gq : Option Lambda.LMonoTy →
      Option (Lambda.QuantifierKind → Core.ExpressionMetadata → LocExpr → LocExpr)) : LocExpr → LocExpr
  | .const m c => .const m c
  | .op m o ty => .op m o ty
  | .bvar m i => .bvar m i
  | .read m l ty => Location.lowerReads g gq m ty l
  | .abs m n ty e => .abs m n ty (LocExpr.lowerReads g gq e)
  | .quant m k n ty tr e =>
    .quant m k n ty (LocExpr.lowerReads g gq tr)
      ((gq ty).elim (LocExpr.lowerReads g gq e) fun w => w k m (LocExpr.lowerReads g gq e))
  | .app m f e => .app m (LocExpr.lowerReads g gq f) (LocExpr.lowerReads g gq e)
  | .ite m c t e => .ite m (LocExpr.lowerReads g gq c) (LocExpr.lowerReads g gq t) (LocExpr.lowerReads g gq e)
  | .eq m a b => .eq m (LocExpr.lowerReads g gq a) (LocExpr.lowerReads g gq b)
/-- The lowering of the read of a location, annotated `ty`, in an expression with metadata `m`. -/
@[expose] def Location.lowerReads (g : FieldRef → LocExpr → Option LocExpr)
    (gq : Option Lambda.LMonoTy →
      Option (Lambda.QuantifierKind → Core.ExpressionMetadata → LocExpr → LocExpr))
    (m : Core.ExpressionMetadata) (ty : Option Lambda.LMonoTy) : Location → LocExpr
  | .var x => .read m (.var x) ty
  | .field r f =>
    let r' := LocExpr.lowerReads g gq r
    (g f r').getD (.read m (.field r' f) ty)
  | .elem a i => .read m (.elem (LocExpr.lowerReads g gq a) (LocExpr.lowerReads g gq i)) ty
end

mutual
/-- The fields that an expression reads. -/
@[expose] def LocExpr.fieldRefs : LocExpr → List FieldRef
  | .const _ _ => []
  | .op _ _ _ => []
  | .bvar _ _ => []
  | .read _ l _ => Location.fieldRefs l
  | .abs _ _ _ e => LocExpr.fieldRefs e
  | .quant _ _ _ _ tr e => LocExpr.fieldRefs tr ++ LocExpr.fieldRefs e
  | .app _ f e => LocExpr.fieldRefs f ++ LocExpr.fieldRefs e
  | .ite _ c t e => LocExpr.fieldRefs c ++ LocExpr.fieldRefs t ++ LocExpr.fieldRefs e
  | .eq _ a b => LocExpr.fieldRefs a ++ LocExpr.fieldRefs b
/-- The fields that the read of a location reads. -/
@[expose] def Location.fieldRefs : Location → List FieldRef
  | .var _ => []
  | .field r f => f :: LocExpr.fieldRefs r
  | .elem a i => LocExpr.fieldRefs a ++ LocExpr.fieldRefs i
end

mutual
/-- The expression with `fr` applied to each field it reads. -/
@[expose] def LocExpr.mapFieldRefs (fr : FieldRef → FieldRef) : LocExpr → LocExpr
  | .const m c => .const m c
  | .op m o ty => .op m o ty
  | .bvar m i => .bvar m i
  | .read m l ty => .read m (Location.mapFieldRefs fr l) ty
  | .abs m n ty e => .abs m n ty (LocExpr.mapFieldRefs fr e)
  | .quant m k n ty tr e => .quant m k n ty (LocExpr.mapFieldRefs fr tr) (LocExpr.mapFieldRefs fr e)
  | .app m f e => .app m (LocExpr.mapFieldRefs fr f) (LocExpr.mapFieldRefs fr e)
  | .ite m c t e => .ite m (LocExpr.mapFieldRefs fr c) (LocExpr.mapFieldRefs fr t) (LocExpr.mapFieldRefs fr e)
  | .eq m a b => .eq m (LocExpr.mapFieldRefs fr a) (LocExpr.mapFieldRefs fr b)
/-- The location with `fr` applied to each field it reads, and to its own field. -/
@[expose] def Location.mapFieldRefs (fr : FieldRef → FieldRef) : Location → Location
  | .var x => .var x
  | .field r f => .field (LocExpr.mapFieldRefs fr r) (fr f)
  | .elem a i => .elem (LocExpr.mapFieldRefs fr a) (LocExpr.mapFieldRefs fr i)
end

mutual
/-- The expression with each read of a field replaced by the application of the operator
    `name f` to the receiver, which a type checker types as a function; a read of an element is
    refused. -/
@[expose] def LocExpr.encodeReads (name : FieldRef → String) : LocExpr → Except String LocExpr
  | .const m c => .ok (.const m c)
  | .op m o ty => .ok (.op m o ty)
  | .bvar m i => .ok (.bvar m i)
  | .read m l ty => Location.encodeReads name m ty l
  | .abs m n ty e => do return .abs m n ty (← LocExpr.encodeReads name e)
  | .quant m k n ty tr e => do
    return .quant m k n ty (← LocExpr.encodeReads name tr) (← LocExpr.encodeReads name e)
  | .app m f e => do return .app m (← LocExpr.encodeReads name f) (← LocExpr.encodeReads name e)
  | .ite m c t e => do
    return .ite m (← LocExpr.encodeReads name c) (← LocExpr.encodeReads name t)
      (← LocExpr.encodeReads name e)
  | .eq m a b => do return .eq m (← LocExpr.encodeReads name a) (← LocExpr.encodeReads name b)
/-- The encoding of the read of a location, annotated `ty`, in an expression with metadata `m`. -/
@[expose] def Location.encodeReads (name : FieldRef → String) (m : Core.ExpressionMetadata)
    (ty : Option Lambda.LMonoTy) : Location → Except String LocExpr
  | .var x => .ok (.read m (.var x) ty)
  | .field r f => do
    return .app m (.op m ⟨name f, ()⟩ none) (← LocExpr.encodeReads name r)
  | .elem _ _ => .error "the type of a read of an array element is not determined"
end

/-- The expression with each application of an operator that `tbl` names a field read decoded to
    the read of the field, annotated with its type. -/
@[expose] def LocExpr.decodeReads (tbl : String → Option (FieldRef × Lambda.LMonoTy)) :
    LocExpr → LocExpr
  | .app m (.op m' o ty) e =>
    match tbl o.name with
    | some (f, t) => .read m (.field (LocExpr.decodeReads tbl e) f) (some t)
    | none => .app m (.op m' o ty) (LocExpr.decodeReads tbl e)
  | .app m f e => .app m (LocExpr.decodeReads tbl f) (LocExpr.decodeReads tbl e)
  | .abs m n ty e => .abs m n ty (LocExpr.decodeReads tbl e)
  | .quant m k n ty tr e => .quant m k n ty (LocExpr.decodeReads tbl tr) (LocExpr.decodeReads tbl e)
  | .ite m c t e => .ite m (LocExpr.decodeReads tbl c) (LocExpr.decodeReads tbl t) (LocExpr.decodeReads tbl e)
  | .eq m a b => .eq m (LocExpr.decodeReads tbl a) (LocExpr.decodeReads tbl b)
  | e => e

/-- The Cortex expression of a Core expression: every variable read is a variable location. -/
@[expose] def LocExpr.ofCore : Core.CoreExpr → LocExpr
  | .const m c => .const m c
  | .op m o ty => .op m o ty
  | .bvar m i => .bvar m i
  | .read m x ty => .read m (.var x) ty
  | .abs m n ty e => .abs m n ty (LocExpr.ofCore e)
  | .quant m k n ty tr e => .quant m k n ty (LocExpr.ofCore tr) (LocExpr.ofCore e)
  | .app m f e => .app m (LocExpr.ofCore f) (LocExpr.ofCore e)
  | .ite m c t e => .ite m (LocExpr.ofCore c) (LocExpr.ofCore t) (LocExpr.ofCore e)
  | .eq m a b => .eq m (LocExpr.ofCore a) (LocExpr.ofCore b)

/-- The Core expression of a Cortex expression that reads only variables. -/
@[expose] def LocExpr.toCore? : LocExpr → Option Core.CoreExpr
  | .const m c => some (.const m c)
  | .op m o ty => some (.op m o ty)
  | .bvar m i => some (.bvar m i)
  | .read m (.var x) ty => some (.read m x ty)
  | .read _ _ _ => none
  | .abs m n ty e => (toCore? e).map (.abs m n ty)
  | .quant m k n ty tr e => do
    let tr' ← toCore? tr
    let e' ← toCore? e
    pure (.quant m k n ty tr' e')
  | .app m f e => do
    let f' ← toCore? f
    let e' ← toCore? e
    pure (.app m f' e')
  | .ite m c t e => do
    let c' ← toCore? c
    let t' ← toCore? t
    let e' ← toCore? e
    pure (.ite m c' t' e')
  | .eq m a b => do
    let a' ← toCore? a
    let b' ← toCore? b
    pure (.eq m a' b')

mutual
/-- Boolean equality of Cortex expressions. -/
@[expose] def LocExpr.beq : LocExpr → LocExpr → Bool
  | .const m c, .const m' c' => decide (m = m') && decide (c = c')
  | .op m o ty, .op m' o' ty' => decide (m = m') && decide (o = o') && decide (ty = ty')
  | .bvar m i, .bvar m' i' => decide (m = m') && decide (i = i')
  | .read m l ty, .read m' l' ty' => decide (m = m') && Location.beq l l' && decide (ty = ty')
  | .abs m n ty e, .abs m' n' ty' e' =>
    decide (m = m') && decide (n = n') && decide (ty = ty') && LocExpr.beq e e'
  | .quant m k n ty tr e, .quant m' k' n' ty' tr' e' =>
    decide (m = m') && decide (k = k') && decide (n = n') && decide (ty = ty') &&
      LocExpr.beq tr tr' && LocExpr.beq e e'
  | .app m f e, .app m' f' e' => decide (m = m') && LocExpr.beq f f' && LocExpr.beq e e'
  | .ite m c t e, .ite m' c' t' e' =>
    decide (m = m') && LocExpr.beq c c' && LocExpr.beq t t' && LocExpr.beq e e'
  | .eq m a b, .eq m' a' b' => decide (m = m') && LocExpr.beq a a' && LocExpr.beq b b'
  | _, _ => false
/-- Boolean equality of locations. -/
@[expose] def Location.beq : Location → Location → Bool
  | .var x, .var y => decide (x = y)
  | .field r f, .field r' f' => LocExpr.beq r r' && decide (f = f')
  | .elem a i, .elem a' i' => LocExpr.beq a a' && LocExpr.beq i i'
  | _, _ => false
end

mutual
/-- Boolean equality of Cortex expressions is equality. -/
theorem LocExpr.beq_iff : ∀ (a b : LocExpr), LocExpr.beq a b = true ↔ a = b
  | .const m c, b => by cases b <;> simp [LocExpr.beq]
  | .op m o ty, b => by cases b <;> simp [LocExpr.beq, and_assoc]
  | .bvar m i, b => by cases b <;> simp [LocExpr.beq]
  | .read m l ty, b => by
    cases b with
    | read m' l' ty' => simp [LocExpr.beq, Location.beq_iff l l', and_assoc]
    | _ => simp [LocExpr.beq]
  | .abs m n ty e, b => by
    cases b with
    | abs m' n' ty' e' => simp [LocExpr.beq, LocExpr.beq_iff e e', and_assoc]
    | _ => simp [LocExpr.beq]
  | .quant m k n ty tr e, b => by
    cases b with
    | quant m' k' n' ty' tr' e' =>
      simp [LocExpr.beq, LocExpr.beq_iff tr tr', LocExpr.beq_iff e e', and_assoc]
    | _ => simp [LocExpr.beq]
  | .app m f e, b => by
    cases b with
    | app m' f' e' => simp [LocExpr.beq, LocExpr.beq_iff f f', LocExpr.beq_iff e e', and_assoc]
    | _ => simp [LocExpr.beq]
  | .ite m c t e, b => by
    cases b with
    | ite m' c' t' e' =>
      simp [LocExpr.beq, LocExpr.beq_iff c c', LocExpr.beq_iff t t', LocExpr.beq_iff e e', and_assoc]
    | _ => simp [LocExpr.beq]
  | .eq m x y, b => by
    cases b with
    | eq m' x' y' => simp [LocExpr.beq, LocExpr.beq_iff x x', LocExpr.beq_iff y y', and_assoc]
    | _ => simp [LocExpr.beq]
/-- Boolean equality of locations is equality. -/
theorem Location.beq_iff : ∀ (a b : Location), Location.beq a b = true ↔ a = b
  | .var x, b => by cases b <;> simp [Location.beq]
  | .field r f, b => by
    cases b with
    | field r' f' => simp [Location.beq, LocExpr.beq_iff r r']
    | _ => simp [Location.beq]
  | .elem a i, b => by
    cases b with
    | elem a' i' =>
      simp [Location.beq, LocExpr.beq_iff a a', LocExpr.beq_iff i i']
    | _ => simp [Location.beq]
end

instance : DecidableEq Location := fun a b => decidable_of_iff _ (Location.beq_iff a b)

instance : DecidableEq LocExpr := fun a b => decidable_of_iff _ (LocExpr.beq_iff a b)

mutual
/-- The measure of a Cortex expression: larger than that of each subexpression and of the
    receiver, the array and the index of each location it reads. -/
@[expose] def LocExpr.rank0 : LocExpr → Nat
  | .const _ _ => 0
  | .op _ _ _ => 0
  | .bvar _ _ => 0
  | .read _ l _ => Location.rank0 l + 1
  | .abs _ _ _ e => LocExpr.rank0 e + 1
  | .quant _ _ _ _ tr e => LocExpr.rank0 tr + LocExpr.rank0 e + 1
  | .app _ f e => LocExpr.rank0 f + LocExpr.rank0 e + 1
  | .ite _ c t e => LocExpr.rank0 c + LocExpr.rank0 t + LocExpr.rank0 e + 1
  | .eq _ a b => LocExpr.rank0 a + LocExpr.rank0 b + 1
/-- The measure of a location. -/
@[expose] def Location.rank0 : Location → Nat
  | .var _ => 0
  | .field r _ => LocExpr.rank0 r + 1
  | .elem a i => LocExpr.rank0 a + LocExpr.rank0 i + 1
end

/-- Rebuild a location with each of its receiver, array and index replaced. -/
@[expose] def Location.mapExprs (l : Location) (f : (c : LocExpr) → c ∈ l.exprs → LocExpr) :
    Location :=
  match l with
  | .var x => .var x
  | .field r fr => .field (f r (by simp [Location.exprs])) fr
  | .elem a i => .elem (f a (by simp [Location.exprs])) (f i (by simp [Location.exprs]))

/-- The variable a location is, if it is one. -/
@[expose] def Location.toVar? : Location → Option Core.CoreIdent
  | .var x => some x
  | _ => none

/-- The variables a location names itself; a field or an element names the implicit heap, which
    is not a program variable. -/
@[expose] def Location.selfVars : Location → List Core.CoreIdent
  | .var x => [x]
  | _ => []

/-- Cortex locations have receivers, arrays and indexes as children. -/
instance : Lambda.LocShape Core.CoreLParams.mono Location Unit where
  children := Location.exprs
  mapChildren := Location.mapExprs
  locRank := Location.rank0
  vars := Location.selfVars
  toVar? := Location.toVar?
  ofVar := Location.var

/-- The generic measure of a Cortex expression is `LocExpr.rank0`. -/
theorem LocExpr.rank_eq (e : LocExpr) : Lambda.LExpr.rank (I := Unit) e = LocExpr.rank0 e := by
  induction e with
  | const => rfl
  | op => rfl
  | bvar => rfl
  | read => rfl
  | abs _ _ _ e ih => simp [Lambda.LExpr.rank, LocExpr.rank0, ih]
  | quant _ _ _ _ tr e ihtr ihe => simp [Lambda.LExpr.rank, LocExpr.rank0, ihtr, ihe]
  | app _ f e ihf ihe => simp [Lambda.LExpr.rank, LocExpr.rank0, ihf, ihe]
  | ite _ c t e ihc iht ihe => simp [Lambda.LExpr.rank, LocExpr.rank0, ihc, iht, ihe]
  | eq _ a b iha ihb => simp [Lambda.LExpr.rank, LocExpr.rank0, iha, ihb]

/-- The laws of the Cortex locations as an instance of `LocShape`. -/
instance : Lambda.LawfulLocShape Core.CoreLParams.mono Location Unit where
  rank_child l c h := by
    cases l with
    | var x => simp [Lambda.LocShape.children, Location.exprs] at h
    | field r f =>
      simp only [Lambda.LocShape.children, Location.exprs, List.mem_singleton] at h
      subst h
      simp [Lambda.LocShape.locRank, Location.rank0, LocExpr.rank_eq]
    | elem a i =>
      simp only [Lambda.LocShape.children, Location.exprs, List.mem_cons, List.not_mem_nil,
        or_false] at h
      rcases h with rfl | rfl <;> simp [Lambda.LocShape.locRank, Location.rank0, LocExpr.rank_eq] <;>
        omega
  children_mapChildren l f := by
    cases l <;> rfl
  toVar?_ofVar _ := rfl
  ofVar_toVar? l x h := by
    cases l with
    | var y =>
      simp only [Lambda.LocShape.toVar?, Location.toVar?, Option.some.injEq] at h
      subst h; rfl
    | field => simp [Lambda.LocShape.toVar?, Location.toVar?] at h
    | elem => simp [Lambda.LocShape.toVar?, Location.toVar?] at h
  children_ofVar _ := rfl
  vars_ofVar _ := rfl
  vars_of_toVar?_none l h x hx := by
    cases l with
    | var y => simp [Lambda.LocShape.toVar?, Location.toVar?] at h
    | field => simp [Lambda.LocShape.vars, Location.selfVars] at hx
    | elem => simp [Lambda.LocShape.vars, Location.selfVars] at hx

/-- The variables a Cortex expression reads, with repetitions, in order. -/
abbrev LocExpr.fvs (e : LocExpr) : List Core.CoreIdent :=
  Lambda.LExpr.LExpr.getVars (T := Core.CoreLParams.mono) (I := Unit) e

/-- The operators a Cortex expression applies. -/
abbrev LocExpr.ops (e : LocExpr) : List Core.CoreIdent :=
  Lambda.LExpr.getOps (T := Core.CoreLParams.mono) (I := Unit) e

/-- Rename the variables a Cortex expression reads. -/
abbrev LocExpr.mapVars (g : Core.CoreIdent → Core.CoreIdent) (e : LocExpr) : LocExpr :=
  Lambda.LExpr.mapFvarNames (T := Core.CoreLParams) (I := Unit) g e

/-- Applies `m` to every type annotation of a Cortex expression. -/
abbrev LocExpr.mapTys (m : Lambda.LMonoTy → Lambda.LMonoTy) (e : LocExpr) : LocExpr :=
  Lambda.LExpr.replaceUserProvidedType (T := Core.CoreLParams.mono) (I := Unit) e m

/-- Rename the variables a location reads; the implicit heap is not renamed. -/
@[expose] def Location.mapVars (g : Core.CoreIdent → Core.CoreIdent) : Location → Location
  | .var x => .var (g x)
  | .field r f => .field (LocExpr.mapVars g r) f
  | .elem a i => .elem (LocExpr.mapVars g a) (LocExpr.mapVars g i)

/-- Applies `m` to the type annotations of the receiver, the array and the index of a location. -/
@[expose] def Location.mapTys (m : Lambda.LMonoTy → Lambda.LMonoTy) : Location → Location
  | .var x => .var x
  | .field r f => .field (LocExpr.mapTys m r) f
  | .elem a i => .elem (LocExpr.mapTys m a) (LocExpr.mapTys m i)

@[simp] theorem Location.vars_var (x : Core.CoreIdent) :
    Lambda.LocShape.vars (T := Core.CoreLParams.mono) (I := Unit) (Location.var x) = [x] := rfl

@[simp] theorem Location.vars_field (r : LocExpr) (f : FieldRef) :
    Lambda.LocShape.vars (T := Core.CoreLParams.mono) (I := Unit) (Location.field r f) = [] := rfl

@[simp] theorem Location.vars_elem (a i : LocExpr) :
    Lambda.LocShape.vars (T := Core.CoreLParams.mono) (I := Unit) (Location.elem a i) = [] := rfl

@[simp] theorem Location.children_var (x : Core.CoreIdent) :
    Lambda.LocShape.children (T := Core.CoreLParams.mono) (I := Unit) (Location.var x) = [] := rfl

@[simp] theorem Location.children_field (r : LocExpr) (f : FieldRef) :
    Lambda.LocShape.children (T := Core.CoreLParams.mono) (I := Unit) (Location.field r f) = [r] := rfl

@[simp] theorem Location.children_elem (a i : LocExpr) :
    Lambda.LocShape.children (T := Core.CoreLParams.mono) (I := Unit) (Location.elem a i) = [a, i] := rfl

/-- Renaming the variables of an expression renames the variables it reads. -/
theorem LocExpr.fvs_mapVars (g : Core.CoreIdent → Core.CoreIdent) (e : LocExpr) :
    LocExpr.fvs (LocExpr.mapVars g e) = (LocExpr.fvs e).map g :=
  Lambda.LExpr.getVars_mapFvarNames (T := Core.CoreLParams) (I := Unit)
    (by
      intro l f hl
      cases l <;> simp_all [Lambda.LocShape.toVar?, Location.toVar?, Lambda.LocShape.mapChildren,
        Location.mapExprs, Lambda.LocShape.vars, Location.selfVars]) g e

mutual
/-- An expression that reads no location that is not a variable reads what it reads. -/
theorem LocExpr.hfvs_eq_fvs_of_not_hasRead : ∀ e : LocExpr, e.hasRead = false →
    LocExpr.hfvs e = LocExpr.fvs e
  | .const _ _, _ => by simp [LocExpr.hfvs, LocExpr.fvs]
  | .op _ _ _, _ => by simp [LocExpr.hfvs, LocExpr.fvs]
  | .bvar _ _, _ => by simp [LocExpr.hfvs, LocExpr.fvs]
  | .read _ (.var x) _, _ => by simp [LocExpr.hfvs, Location.hfvs]
  | .read _ (.field _ _) _, h => by simp [LocExpr.hasRead] at h
  | .read _ (.elem _ _) _, h => by simp [LocExpr.hasRead] at h
  | .abs _ _ _ e, h => by simp [LocExpr.hfvs, LocExpr.hfvs_eq_fvs_of_not_hasRead e h]
  | .quant _ _ _ _ tr e, h => by
    simp only [LocExpr.hasRead, Bool.or_eq_false_iff] at h
    simp [LocExpr.hfvs, LocExpr.fvs, LocExpr.hfvs_eq_fvs_of_not_hasRead tr h.1,
      LocExpr.hfvs_eq_fvs_of_not_hasRead e h.2]
  | .app _ f e, h => by
    simp only [LocExpr.hasRead, Bool.or_eq_false_iff] at h
    simp [LocExpr.hfvs, LocExpr.fvs, LocExpr.hfvs_eq_fvs_of_not_hasRead f h.1,
      LocExpr.hfvs_eq_fvs_of_not_hasRead e h.2]
  | .ite _ c t e, h => by
    simp only [LocExpr.hasRead, Bool.or_eq_false_iff] at h
    simp [LocExpr.hfvs, LocExpr.fvs, LocExpr.hfvs_eq_fvs_of_not_hasRead c h.1.1,
      LocExpr.hfvs_eq_fvs_of_not_hasRead t h.1.2, LocExpr.hfvs_eq_fvs_of_not_hasRead e h.2]
  | .eq _ a b, h => by
    simp only [LocExpr.hasRead, Bool.or_eq_false_iff] at h
    simp [LocExpr.hfvs, LocExpr.fvs, LocExpr.hfvs_eq_fvs_of_not_hasRead a h.1,
      LocExpr.hfvs_eq_fvs_of_not_hasRead b h.2]
end

@[simp] theorem LocExpr.fvs_read_field (m : Core.ExpressionMetadata) (r : LocExpr) (f : FieldRef)
    (ty : Option Lambda.LMonoTy) : LocExpr.fvs (.read m (.field r f) ty) = LocExpr.fvs r := by
  simp [LocExpr.fvs]

@[simp] theorem LocExpr.fvs_read_elem (m : Core.ExpressionMetadata) (a i : LocExpr)
    (ty : Option Lambda.LMonoTy) :
    LocExpr.fvs (.read m (.elem a i) ty) = LocExpr.fvs a ++ LocExpr.fvs i := by
  simp [LocExpr.fvs]

mutual
/-- What the erasure of an expression reads is what it reads or the heap variable. -/
theorem LocExpr.hfvs_sub : ∀ (e : LocExpr) (x : Core.CoreIdent), x ∈ LocExpr.hfvs e →
    x ∈ LocExpr.fvs e ∨ x = heapIdent
  | .const _ _, x, h => by simp [LocExpr.hfvs] at h
  | .op _ _ _, x, h => by simp [LocExpr.hfvs] at h
  | .bvar _ _, x, h => by simp [LocExpr.hfvs] at h
  | .read m l ty, x, h => Location.hfvs_sub m ty l x (by simpa [LocExpr.hfvs] using h)
  | .abs _ _ _ e, x, h => by
    simpa [LocExpr.fvs] using LocExpr.hfvs_sub e x (by simpa [LocExpr.hfvs] using h)
  | .quant _ _ _ _ tr e, x, h => by
    simp only [LocExpr.hfvs, List.mem_append] at h
    rcases h with h | h
    · rcases LocExpr.hfvs_sub tr x h with h' | h'
      · left; simp [LocExpr.fvs, h']
      · exact .inr h'
    · rcases LocExpr.hfvs_sub e x h with h' | h'
      · left; simp [LocExpr.fvs, h']
      · exact .inr h'
  | .app _ f e, x, h => by
    simp only [LocExpr.hfvs, List.mem_append] at h
    rcases h with h | h
    · rcases LocExpr.hfvs_sub f x h with h' | h'
      · left; simp [LocExpr.fvs, h']
      · exact .inr h'
    · rcases LocExpr.hfvs_sub e x h with h' | h'
      · left; simp [LocExpr.fvs, h']
      · exact .inr h'
  | .ite _ c t e, x, h => by
    simp only [LocExpr.hfvs, List.mem_append] at h
    rcases h with (h | h) | h
    · rcases LocExpr.hfvs_sub c x h with h' | h'
      · left; simp [LocExpr.fvs, h']
      · exact .inr h'
    · rcases LocExpr.hfvs_sub t x h with h' | h'
      · left; simp [LocExpr.fvs, h']
      · exact .inr h'
    · rcases LocExpr.hfvs_sub e x h with h' | h'
      · left; simp [LocExpr.fvs, h']
      · exact .inr h'
  | .eq _ a b, x, h => by
    simp only [LocExpr.hfvs, List.mem_append] at h
    rcases h with h | h
    · rcases LocExpr.hfvs_sub a x h with h' | h'
      · left; simp [LocExpr.fvs, h']
      · exact .inr h'
    · rcases LocExpr.hfvs_sub b x h with h' | h'
      · left; simp [LocExpr.fvs, h']
      · exact .inr h'
/-- What the erasure of the read of a location reads is what the read reads or the heap variable. -/
theorem Location.hfvs_sub (m : Core.ExpressionMetadata) (ty : Option Lambda.LMonoTy) :
    ∀ (l : Location) (x : Core.CoreIdent), x ∈ Location.hfvs l →
    x ∈ LocExpr.fvs (.read m l ty) ∨ x = heapIdent
  | .var y, x, h => by
    simp only [Location.hfvs, List.mem_singleton] at h
    subst h
    simp [LocExpr.fvs]
  | .field r f, x, h => by
    simp only [Location.hfvs, List.mem_cons] at h
    rcases h with h | h
    · exact .inr h
    · rcases LocExpr.hfvs_sub r x h with h' | h'
      · left; simpa using h'
      · exact .inr h'
  | .elem a i, x, h => by
    simp only [Location.hfvs, List.mem_cons, List.mem_append] at h
    rcases h with h | h | h
    · exact .inr h
    · rcases LocExpr.hfvs_sub a x h with h' | h'
      · left; simp [h']
      · exact .inr h'
    · rcases LocExpr.hfvs_sub i x h with h' | h'
      · left; simp [h']
      · exact .inr h'
end

mutual
/-- What an expression reads, its erasure reads. -/
theorem LocExpr.fvs_sub_hfvs : ∀ (e : LocExpr) (x : Core.CoreIdent), x ∈ LocExpr.fvs e →
    x ∈ LocExpr.hfvs e
  | .const _ _, x, h => by simp [LocExpr.fvs] at h
  | .op _ _ _, x, h => by simp [LocExpr.fvs] at h
  | .bvar _ _, x, h => by simp [LocExpr.fvs] at h
  | .read m l ty, x, h => by
    simpa [LocExpr.hfvs] using Location.fvs_sub_hfvs m ty l x h
  | .abs _ _ _ e, x, h => by
    simpa [LocExpr.hfvs] using LocExpr.fvs_sub_hfvs e x (by simpa [LocExpr.fvs] using h)
  | .quant _ _ _ _ tr e, x, h => by
    simp only [LocExpr.fvs, Lambda.LExpr.LExpr.getVars.eq_6, List.mem_append] at h
    simp only [LocExpr.hfvs, List.mem_append]
    rcases h with h | h
    · exact .inl (LocExpr.fvs_sub_hfvs tr x h)
    · exact .inr (LocExpr.fvs_sub_hfvs e x h)
  | .app _ f e, x, h => by
    simp only [LocExpr.fvs, Lambda.LExpr.LExpr.getVars.eq_7, List.mem_append] at h
    simp only [LocExpr.hfvs, List.mem_append]
    rcases h with h | h
    · exact .inl (LocExpr.fvs_sub_hfvs f x h)
    · exact .inr (LocExpr.fvs_sub_hfvs e x h)
  | .ite _ c t e, x, h => by
    simp only [LocExpr.fvs, Lambda.LExpr.LExpr.getVars.eq_8, List.append_assoc, List.mem_append] at h
    simp only [LocExpr.hfvs, List.mem_append]
    rcases h with h | h | h
    · exact .inl (.inl (LocExpr.fvs_sub_hfvs c x h))
    · exact .inl (.inr (LocExpr.fvs_sub_hfvs t x h))
    · exact .inr (LocExpr.fvs_sub_hfvs e x h)
  | .eq _ a b, x, h => by
    simp only [LocExpr.fvs, Lambda.LExpr.LExpr.getVars.eq_9, List.mem_append] at h
    simp only [LocExpr.hfvs, List.mem_append]
    rcases h with h | h
    · exact .inl (LocExpr.fvs_sub_hfvs a x h)
    · exact .inr (LocExpr.fvs_sub_hfvs b x h)
/-- What the read of a location reads, the erasure of the read reads. -/
theorem Location.fvs_sub_hfvs (m : Core.ExpressionMetadata) (ty : Option Lambda.LMonoTy) :
    ∀ (l : Location) (x : Core.CoreIdent), x ∈ LocExpr.fvs (.read m l ty) →
    x ∈ Location.hfvs l
  | .var y, x, h => by simpa [Location.hfvs, LocExpr.fvs] using h
  | .field r f, x, h => by
    simp only [Location.hfvs, List.mem_cons]
    exact .inr (LocExpr.fvs_sub_hfvs r x (by simpa using h))
  | .elem a i, x, h => by
    simp only [LocExpr.fvs_read_elem, List.mem_append] at h
    simp only [Location.hfvs, List.mem_cons, List.mem_append]
    rcases h with h | h
    · exact .inr (.inl (LocExpr.fvs_sub_hfvs a x h))
    · exact .inr (.inr (LocExpr.fvs_sub_hfvs i x h))
end

end

end Cortex
