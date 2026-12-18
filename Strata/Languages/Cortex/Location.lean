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

/-- The time stamps of a time binder `stateAt e t`: the state at the entry of the running
    procedure, the state in which the enclosing check is evaluated, and a labeled program point. -/
inductive StateLabel where
  | entry
  | current
  | custom (name : String)
  deriving DecidableEq, Repr, Inhabited, Hashable

set_option genSizeOfSpec false in
/-- The locations an expression of Cortex can read, and a command can write: a variable, a field
    of an object, an element of an array, or the value of an expression in the state of a time
    stamp (`stateAt e t`, a time binder, which is only read). The receiver, the array, the index
    and the expression of a time binder are expressions, so a location can be
    `elem (read (field this items)) i`, and a receiver can be a bound variable under a
    quantifier. That is why `Location` mentions `LExpr`
    and `LExpr` mentions `Location`. The heap is implicit: a field or an element is a location of
    the single heap variable `heapIdent`. -/
inductive Location where
  | var (x : Core.CoreIdent)
  | field (receiver : Lambda.LExpr Core.CoreLParams.mono Location) (f : FieldRef)
  | elem (array index : Lambda.LExpr Core.CoreLParams.mono Location)
  | stateAt (e : Lambda.LExpr Core.CoreLParams.mono Location) (t : StateLabel)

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
  | .stateAt e t, _ =>
    let _ : Repr Location := ⟨Location.repr⟩
    "stateAt (" ++ Std.format (_root_.repr e) ++ ") " ++ Std.format (_root_.repr t)

instance : Repr Location := ⟨Location.repr⟩

instance : Std.ToFormat Location := ⟨fun l => Location.repr l 0⟩

namespace Sem

/-- The name `C.f` of the field constant of the field `r`. -/
@[expose] def fieldConstName (r : FieldRef) : String := s!"{r.owner}.{r.field}"

end Sem

/-- The metadata of Cortex expressions built by the compiler. -/
@[expose] def LocExpr.loc : Core.ExpressionMetadata := Core.coreLoc

/-- The receiver, the array and the index of a location, and the expression of a time
binder. -/
@[expose] def Location.exprs : Location → List LocExpr
  | .var _ => []
  | .field r _ => [r]
  | .elem a i => [a, i]
  | .stateAt e _ => [e]

/-- The name under which the store of an expression's evaluation binds the entry value of `x`:
    `old x` (`Core.CoreIdent.mkOld`). -/
@[expose] def oldIdent (x : Core.CoreIdent) : Core.CoreIdent := Core.CoreIdent.mkOld x.name

/-- The name under which the store of an expression's evaluation binds the value of `x` in the
    snapshot `l` (`Cmd.snapshot`): `old @l$x`, the `old` name (`oldIdent`) of `@l$x`, which no
    variable is named. -/
@[expose] def labelIdent (l : String) (x : Core.CoreIdent) : Core.CoreIdent :=
  oldIdent ⟨"@" ++ l ++ "$" ++ x.name, ()⟩

/-- The two parts of `cs` around its first `$`, if it has one. -/
@[expose] def splitAtDollar : List Char → Option (List Char × List Char)
  | [] => none
  | '$' :: r => some ([], r)
  | c :: r => (splitAtDollar r).map fun (a, b) => (c :: a, b)

/-- The variable whose `old` name (`oldIdent`) is `y`, if `y` is one: the name past the prefix
`old `. -/
@[expose] def oldOf? (y : Core.CoreIdent) : Option Core.CoreIdent :=
  match y.name.toList with
  | 'o' :: 'l' :: 'd' :: ' ' :: r => some ⟨String.ofList r, ()⟩
  | _ => none

/-- The label and the variable of a name at a snapshot label (`labelIdent`), if `y` is one: the
name past the prefix `old @`, split at its first `$`. It inverts `labelIdent` on the labels
without `$`, which are the labels the type checker accepts. -/
@[expose] def labelOf? (y : Core.CoreIdent) : Option (String × Core.CoreIdent) :=
  match y.name.toList with
  | 'o' :: 'l' :: 'd' :: ' ' :: '@' :: r =>
    (splitAtDollar r).map fun (l, x) => (String.ofList l, ⟨String.ofList x, ()⟩)
  | _ => none

/-- The characters of an `old` name are those of the prefix `old ` and of the variable's name. -/
theorem oldIdent_toList (x : Core.CoreIdent) :
    (oldIdent x).name.toList = 'o' :: 'l' :: 'd' :: ' ' :: x.name.toList := by
  simp [oldIdent, Core.CoreIdent.mkOld, Core.CoreIdent.oldStr, String.toList_append]

/-- `splitAtDollar` splits a list at its first `$`. -/
theorem splitAtDollar_eq {cs a b : List Char} (h : splitAtDollar cs = some (a, b)) :
    cs = a ++ '$' :: b := by
  induction cs generalizing a b with
  | nil => cases h
  | cons c r ih =>
    by_cases hc : c = '$'
    · subst hc
      cases h
      rfl
    · simp only [splitAtDollar, Option.map_eq_some_iff] at h
      obtain ⟨⟨a', b'⟩, h', he⟩ := h
      cases he
      rw [ih h']
      rfl

/-- `splitAtDollar` of `a ++ '$' :: b`, for an `a` without `$`, is `(a, b)`. -/
theorem splitAtDollar_append {a : List Char} (ha : '$' ∉ a) (b : List Char) :
    splitAtDollar (a ++ '$' :: b) = some (a, b) := by
  induction a with
  | nil => rfl
  | cons c r ih =>
    simp only [List.mem_cons, not_or] at ha
    simp [splitAtDollar, Ne.symm ha.1, ih ha.2]

/-- Two identifiers with the same name are equal. -/
private theorem ident_ext {y z : Core.CoreIdent} (h : y.name.toList = z.name.toList) : y = z := by
  obtain ⟨n, ⟨⟩⟩ := y
  obtain ⟨n', ⟨⟩⟩ := z
  cases String.ext h
  rfl

/-- `oldOf?` of the `old` name of `x` is `x`. -/
theorem oldOf?_oldIdent (x : Core.CoreIdent) : oldOf? (oldIdent x) = some x := by
  cases x
  simp [oldOf?, oldIdent_toList]

/-- A name that `oldOf?` decodes to `x` is the `old` name of `x`. -/
theorem oldOf?_sound {y x : Core.CoreIdent} (h : oldOf? y = some x) : y = oldIdent x := by
  unfold oldOf? at h
  split at h
  · next r hr =>
    cases h
    exact ident_ext (by rw [hr, oldIdent_toList, String.toList_ofList])
  · cases h

/-- A name that `labelOf?` decodes to `(l, x)` is the name `labelIdent l x`. -/
theorem labelOf?_sound {y x : Core.CoreIdent} {l : String} (h : labelOf? y = some (l, x)) :
    y = labelIdent l x := by
  unfold labelOf? at h
  split at h
  · next r hr =>
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨⟨a, b⟩, hs, rfl, rfl⟩ := h
    refine ident_ext ?_
    simp [hr, splitAtDollar_eq hs, labelIdent, oldIdent, Core.CoreIdent.mkOld,
      Core.CoreIdent.oldStr, String.toList_append]
  · cases h

/-- **`labelOf?` inverts `labelIdent`** on the labels without `$`. -/
theorem labelOf?_labelIdent {l : String} (hl : '$' ∉ l.toList) (x : Core.CoreIdent) :
    labelOf? (labelIdent l x) = some (l, x) := by
  obtain ⟨n, ⟨⟩⟩ := x
  have hn : (labelIdent l ⟨n, ()⟩).name.toList = 'o' :: 'l' :: 'd' :: ' ' :: '@' ::
      (l.toList ++ '$' :: n.toList) := by
    simp [labelIdent, oldIdent_toList, String.toList_append]
  simp [labelOf?, hn, splitAtDollar_append hl]

/-- **`labelIdent` is injective** on the labels without `$`. -/
theorem labelIdent_inj {l l' : String} (hl : '$' ∉ l.toList) (hl' : '$' ∉ l'.toList)
    {x x' : Core.CoreIdent} (h : labelIdent l x = labelIdent l' x') : l = l' ∧ x = x' := by
  have h1 := labelOf?_labelIdent hl x
  rw [h, labelOf?_labelIdent hl'] at h1
  cases h1
  exact ⟨rfl, rfl⟩

/-- The name that the erasure of a read of `x` bound to the stamp `t` reads: `oldIdent x` for
    `entry`, `x` for `current`, and `labelIdent l x` for the snapshot `l`. -/
@[expose] def StateLabel.ident : StateLabel → Core.CoreIdent → Core.CoreIdent
  | .entry, x => oldIdent x
  | .current, x => x
  | .custom l, x => labelIdent l x

/-- The current stamp names a variable itself. -/
@[simp] theorem StateLabel.ident_current (x : Core.CoreIdent) : StateLabel.current.ident x = x :=
  rfl

/-- A name the erasure reads that is no variable of the program: the heap variable, or the name
    (`StateLabel.ident`) of a variable or of the heap at a stamp other than `current`. -/
abbrev StateName (x : Core.CoreIdent) : Prop :=
  x = heapIdent ∨ ∃ (t : StateLabel) (y : Core.CoreIdent), t ≠ .current ∧ x = t.ident y

/-- The name of a variable at a stamp other than `current` is an `old` name (`oldIdent`). -/
theorem StateLabel.ident_eq_oldIdent {t : StateLabel} (ht : t ≠ .current) (y : Core.CoreIdent) :
    ∃ z, t.ident y = oldIdent z := by
  cases t
  · exact ⟨y, rfl⟩
  · exact absurd rfl ht
  · exact ⟨_, rfl⟩

/-- The name of the heap variable at a stamp is a `StateName`. -/
theorem StateName.heap (t : StateLabel) : StateName (t.ident heapIdent) := by
  cases t
  · exact .inr ⟨.entry, heapIdent, nofun, rfl⟩
  · exact .inl rfl
  · exact .inr ⟨.custom _, heapIdent, nofun, rfl⟩

mutual
/-- The variables the erasure of a Cortex expression reads at the ambient stamp `s`: the names
    (`StateLabel.ident`) of the variables it reads and of the heap, for a read of a field or of an
    element, at the stamp each read is bound to. A time binder `e@t` sets the stamp of the
    time-free reads of `e` to `t`. -/
@[expose] def LocExpr.hfvs : LocExpr → (s : StateLabel := .current) → List Core.CoreIdent
  | .const _ _, _ => []
  | .op _ _ _, _ => []
  | .bvar _ _, _ => []
  | .read _ l _, s => Location.hfvs l s
  | .abs _ _ _ e, s => LocExpr.hfvs e s
  | .quant _ _ _ _ tr e, s => LocExpr.hfvs tr s ++ LocExpr.hfvs e s
  | .app _ f e, s => LocExpr.hfvs f s ++ LocExpr.hfvs e s
  | .ite _ c t e, s => LocExpr.hfvs c s ++ LocExpr.hfvs t s ++ LocExpr.hfvs e s
  | .eq _ a b, s => LocExpr.hfvs a s ++ LocExpr.hfvs b s
/-- The variables the erasure of the read of a location reads at the ambient stamp `s`. -/
@[expose] def Location.hfvs : Location → (s : StateLabel := .current) → List Core.CoreIdent
  | .var x, s => [s.ident x]
  | .field r _, s => s.ident heapIdent :: LocExpr.hfvs r s
  | .elem a i, s => s.ident heapIdent :: (LocExpr.hfvs a s ++ LocExpr.hfvs i s)
  | .stateAt e t, _ => LocExpr.hfvs e t
end

mutual
/-- Whether the erasure of a Cortex expression, at the ambient stamp `s`, reads a `StateName`:
    it reads a field, an element, or a variable bound to a stamp other than `current`. -/
@[expose] def LocExpr.hasRead : LocExpr → (s : StateLabel := .current) → Bool
  | .const _ _, _ => false
  | .op _ _ _, _ => false
  | .bvar _ _, _ => false
  | .read _ l _, s => Location.hasRead l s
  | .abs _ _ _ e, s => LocExpr.hasRead e s
  | .quant _ _ _ _ tr e, s => LocExpr.hasRead tr s || LocExpr.hasRead e s
  | .app _ f e, s => LocExpr.hasRead f s || LocExpr.hasRead e s
  | .ite _ c t e, s => LocExpr.hasRead c s || LocExpr.hasRead t s || LocExpr.hasRead e s
  | .eq _ a b, s => LocExpr.hasRead a s || LocExpr.hasRead b s
/-- Whether the erasure of the read of a location, at the ambient stamp `s`, reads a
    `StateName`. -/
@[expose] def Location.hasRead : Location → (s : StateLabel := .current) → Bool
  | .var _, .current => false
  | .var _, .entry => true
  | .var _, .custom _ => true
  | .field _ _, _ => true
  | .elem _ _, _ => true
  | .stateAt e t, _ => LocExpr.hasRead e t
end

mutual
/-- Whether a Cortex expression is time-pure: it has no time binder. -/
@[expose] def LocExpr.timePure : LocExpr → Bool
  | .const _ _ => true
  | .op _ _ _ => true
  | .bvar _ _ => true
  | .read _ l _ => Location.timePure l
  | .abs _ _ _ e => LocExpr.timePure e
  | .quant _ _ _ _ tr e => LocExpr.timePure tr && LocExpr.timePure e
  | .app _ f e => LocExpr.timePure f && LocExpr.timePure e
  | .ite _ c t e => LocExpr.timePure c && LocExpr.timePure t && LocExpr.timePure e
  | .eq _ a b => LocExpr.timePure a && LocExpr.timePure b
/-- Whether a location is no time binder and has none. -/
@[expose] def Location.timePure : Location → Bool
  | .var _ => true
  | .field r _ => LocExpr.timePure r
  | .elem a i => LocExpr.timePure a && LocExpr.timePure i
  | .stateAt _ _ => false
end


mutual
/-- Whether a Cortex expression reads no state at a snapshot label: each of its time binders is
`entry` or `current`. -/
@[expose] def LocExpr.noCustomStamp : LocExpr → Bool
  | .const _ _ => true
  | .op _ _ _ => true
  | .bvar _ _ => true
  | .read _ l _ => Location.noCustomStamp l
  | .abs _ _ _ e => LocExpr.noCustomStamp e
  | .quant _ _ _ _ tr e => LocExpr.noCustomStamp tr && LocExpr.noCustomStamp e
  | .app _ f e => LocExpr.noCustomStamp f && LocExpr.noCustomStamp e
  | .ite _ c t e => LocExpr.noCustomStamp c && LocExpr.noCustomStamp t && LocExpr.noCustomStamp e
  | .eq _ a b => LocExpr.noCustomStamp a && LocExpr.noCustomStamp b
/-- Whether a location reads no state at a snapshot label. -/
@[expose] def Location.noCustomStamp : Location → Bool
  | .var _ => true
  | .field r _ => LocExpr.noCustomStamp r
  | .elem a i => LocExpr.noCustomStamp a && LocExpr.noCustomStamp i
  | .stateAt _ (.custom _) => false
  | .stateAt e _ => LocExpr.noCustomStamp e
end

/-- A time-pure expression that reads a field or an element names the
heap variable in the erasure. -/
theorem LocExpr.heapIdent_mem_hfvs_of_hasRead : ∀ e : LocExpr, e.hasRead = true →
    e.timePure = true → heapIdent ∈ LocExpr.hfvs e
  | .const _ _, h, _ => by simp [LocExpr.hasRead] at h
  | .op _ _ _, h, _ => by simp [LocExpr.hasRead] at h
  | .bvar _ _, h, _ => by simp [LocExpr.hasRead] at h
  | .read _ (.var _) _, h, _ => by simp [LocExpr.hasRead, Location.hasRead] at h
  | .read _ (.field _ _) _, _, _ => by simp [LocExpr.hfvs, Location.hfvs]
  | .read _ (.elem _ _) _, _, _ => by simp [LocExpr.hfvs, Location.hfvs]
  | .read _ (.stateAt _ _) _, _, ho => by simp [LocExpr.timePure, Location.timePure] at ho
  | .abs _ _ _ e, h, ho => LocExpr.heapIdent_mem_hfvs_of_hasRead e h ho
  | .quant _ _ _ _ tr e, h, ho => by
    simp only [LocExpr.hasRead, Bool.or_eq_true] at h
    simp only [LocExpr.timePure, Bool.and_eq_true] at ho
    rcases h with h | h
    · simp [LocExpr.hfvs, LocExpr.heapIdent_mem_hfvs_of_hasRead tr h ho.1]
    · simp [LocExpr.hfvs, LocExpr.heapIdent_mem_hfvs_of_hasRead e h ho.2]
  | .app _ f e, h, ho => by
    simp only [LocExpr.hasRead, Bool.or_eq_true] at h
    simp only [LocExpr.timePure, Bool.and_eq_true] at ho
    rcases h with h | h
    · simp [LocExpr.hfvs, LocExpr.heapIdent_mem_hfvs_of_hasRead f h ho.1]
    · simp [LocExpr.hfvs, LocExpr.heapIdent_mem_hfvs_of_hasRead e h ho.2]
  | .ite _ c t e, h, ho => by
    simp only [LocExpr.hasRead, Bool.or_eq_true] at h
    simp only [LocExpr.timePure, Bool.and_eq_true] at ho
    rcases h with (h | h) | h
    · simp [LocExpr.hfvs, LocExpr.heapIdent_mem_hfvs_of_hasRead c h ho.1.1]
    · simp [LocExpr.hfvs, LocExpr.heapIdent_mem_hfvs_of_hasRead t h ho.1.2]
    · simp [LocExpr.hfvs, LocExpr.heapIdent_mem_hfvs_of_hasRead e h ho.2]
  | .eq _ a b, h, ho => by
    simp only [LocExpr.hasRead, Bool.or_eq_true] at h
    simp only [LocExpr.timePure, Bool.and_eq_true] at ho
    rcases h with h | h
    · simp [LocExpr.hfvs, LocExpr.heapIdent_mem_hfvs_of_hasRead a h ho.1]
    · simp [LocExpr.hfvs, LocExpr.heapIdent_mem_hfvs_of_hasRead b h ho.2]

mutual
/-- An expression that reads, at the ambient stamp `s`, a location that is no variable at the
current state names a `StateName` in its erasure. -/
theorem LocExpr.stateName_mem_hfvs_of_hasRead : ∀ (e : LocExpr) (s : StateLabel),
    e.hasRead s = true → ∃ x ∈ LocExpr.hfvs e s, StateName x
  | .const _ _, _, h | .op _ _ _, _, h | .bvar _ _, _, h => by simp [LocExpr.hasRead] at h
  | .read _ l _, s, h => Location.stateName_mem_hfvs_of_hasRead l s h
  | .abs _ _ _ e, s, h => LocExpr.stateName_mem_hfvs_of_hasRead e s h
  | .quant _ _ _ _ a b, s, h | .app _ a b, s, h | .eq _ a b, s, h => by
    simp only [LocExpr.hasRead, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨x, hx, hs⟩ := LocExpr.stateName_mem_hfvs_of_hasRead a s h
      exact ⟨x, by simp [LocExpr.hfvs, hx], hs⟩
    · obtain ⟨x, hx, hs⟩ := LocExpr.stateName_mem_hfvs_of_hasRead b s h
      exact ⟨x, by simp [LocExpr.hfvs, hx], hs⟩
  | .ite _ c a b, s, h => by
    simp only [LocExpr.hasRead, Bool.or_eq_true] at h
    rcases h with (h | h) | h
    · obtain ⟨x, hx, hs⟩ := LocExpr.stateName_mem_hfvs_of_hasRead c s h
      exact ⟨x, by simp [LocExpr.hfvs, hx], hs⟩
    · obtain ⟨x, hx, hs⟩ := LocExpr.stateName_mem_hfvs_of_hasRead a s h
      exact ⟨x, by simp [LocExpr.hfvs, hx], hs⟩
    · obtain ⟨x, hx, hs⟩ := LocExpr.stateName_mem_hfvs_of_hasRead b s h
      exact ⟨x, by simp [LocExpr.hfvs, hx], hs⟩
/-- The read of a location that is, at the ambient stamp `s`, no variable at the current state
names a `StateName` in its erasure. -/
theorem Location.stateName_mem_hfvs_of_hasRead : ∀ (l : Location) (s : StateLabel),
    l.hasRead s = true → ∃ x ∈ Location.hfvs l s, StateName x
  | .var _, .current, h => by simp [Location.hasRead] at h
  | .var y, .entry, _ => ⟨_, .head _, .inr ⟨.entry, y, nofun, rfl⟩⟩
  | .var y, .custom n, _ => ⟨_, .head _, .inr ⟨.custom n, y, nofun, rfl⟩⟩
  | .field _ _, s, _ | .elem _ _, s, _ => ⟨_, .head _, StateName.heap s⟩
  | .stateAt e t, _, h => LocExpr.stateName_mem_hfvs_of_hasRead e t h
end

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
  | .stateAt e l => .read m (.stateAt (LocExpr.lowerReads g gq e) l) ty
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
  | .stateAt e _ => LocExpr.fieldRefs e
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
  | .stateAt e l => .stateAt (LocExpr.mapFieldRefs fr e) l
end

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
  | .stateAt e l, .stateAt e' l' => LocExpr.beq e e' && decide (l = l')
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
  | .stateAt e l, b => by
    cases b with
    | stateAt e' l' => simp [Location.beq, LocExpr.beq_iff e e']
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
  | .stateAt e _ => LocExpr.rank0 e + 1
end

/-- Rebuild a location with each of its receiver, array and index replaced. -/
@[expose] def Location.mapExprs (l : Location) (f : (c : LocExpr) → c ∈ l.exprs → LocExpr) :
    Location :=
  match l with
  | .var x => .var x
  | .field r fr => .field (f r (by simp [Location.exprs])) fr
  | .elem a i => .elem (f a (by simp [Location.exprs])) (f i (by simp [Location.exprs]))
  | .stateAt e l => .stateAt (f e (by simp [Location.exprs])) l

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
    | stateAt e l =>
      simp only [Lambda.LocShape.children, Location.exprs, List.mem_singleton] at h
      subst h
      simp [Lambda.LocShape.locRank, Location.rank0, LocExpr.rank_eq]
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
    | stateAt => simp [Lambda.LocShape.toVar?, Location.toVar?] at h
  children_ofVar _ := rfl
  vars_ofVar _ := rfl
  vars_of_toVar?_none l h x hx := by
    cases l with
    | var y => simp [Lambda.LocShape.toVar?, Location.toVar?] at h
    | field => simp [Lambda.LocShape.vars, Location.selfVars] at hx
    | elem => simp [Lambda.LocShape.vars, Location.selfVars] at hx
    | stateAt => simp [Lambda.LocShape.vars, Location.selfVars] at hx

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
  | .stateAt e l => .stateAt (LocExpr.mapVars g e) l

/-- Applies `m` to the type annotations of the receiver, the array, the index and the expression
of a time binder of a location. -/
@[expose] def Location.mapTys (m : Lambda.LMonoTy → Lambda.LMonoTy) : Location → Location
  | .var x => .var x
  | .field r f => .field (LocExpr.mapTys m r) f
  | .elem a i => .elem (LocExpr.mapTys m a) (LocExpr.mapTys m i)
  | .stateAt e l => .stateAt (LocExpr.mapTys m e) l

@[simp] theorem Location.vars_var (x : Core.CoreIdent) :
    Lambda.LocShape.vars (T := Core.CoreLParams.mono) (I := Unit) (Location.var x) = [x] := rfl

@[simp] theorem Location.vars_field (r : LocExpr) (f : FieldRef) :
    Lambda.LocShape.vars (T := Core.CoreLParams.mono) (I := Unit) (Location.field r f) = [] := rfl

@[simp] theorem Location.vars_elem (a i : LocExpr) :
    Lambda.LocShape.vars (T := Core.CoreLParams.mono) (I := Unit) (Location.elem a i) = [] := rfl

/-- An time binder names no variable itself. -/
@[simp] theorem Location.vars_stateAt (e : LocExpr) (l : StateLabel) :
    Lambda.LocShape.vars (T := Core.CoreLParams.mono) (I := Unit) (Location.stateAt e l) = [] := rfl

@[simp] theorem Location.children_var (x : Core.CoreIdent) :
    Lambda.LocShape.children (T := Core.CoreLParams.mono) (I := Unit) (Location.var x) = [] := rfl

@[simp] theorem Location.children_field (r : LocExpr) (f : FieldRef) :
    Lambda.LocShape.children (T := Core.CoreLParams.mono) (I := Unit) (Location.field r f) = [r] := rfl

@[simp] theorem Location.children_elem (a i : LocExpr) :
    Lambda.LocShape.children (T := Core.CoreLParams.mono) (I := Unit) (Location.elem a i) = [a, i] := rfl

@[simp] theorem Location.children_stateAt (e : LocExpr) (l : StateLabel) :
    Lambda.LocShape.children (T := Core.CoreLParams.mono) (I := Unit) (Location.stateAt e l) =
      [e] :=
  rfl

/-- Renaming the variables of an expression renames the variables it reads. -/
theorem LocExpr.fvs_mapVars (g : Core.CoreIdent → Core.CoreIdent) (e : LocExpr) :
    LocExpr.fvs (LocExpr.mapVars g e) = (LocExpr.fvs e).map g :=
  Lambda.LExpr.getVars_mapFvarNames (T := Core.CoreLParams) (I := Unit)
    (by
      intro l f hl
      cases l <;> simp_all [Lambda.LocShape.toVar?, Location.toVar?, Lambda.LocShape.mapChildren,
        Location.mapExprs, Lambda.LocShape.vars, Location.selfVars]) g e

@[simp] theorem LocExpr.fvs_read_field (m : Core.ExpressionMetadata) (r : LocExpr) (f : FieldRef)
    (ty : Option Lambda.LMonoTy) : LocExpr.fvs (.read m (.field r f) ty) = LocExpr.fvs r := by
  simp [LocExpr.fvs]

@[simp] theorem LocExpr.fvs_read_elem (m : Core.ExpressionMetadata) (a i : LocExpr)
    (ty : Option Lambda.LMonoTy) :
    LocExpr.fvs (.read m (.elem a i) ty) = LocExpr.fvs a ++ LocExpr.fvs i := by
  simp [LocExpr.fvs]

@[simp] theorem LocExpr.fvs_read_stateAt (m : Core.ExpressionMetadata) (e : LocExpr)
    (l : StateLabel) (ty : Option Lambda.LMonoTy) :
    LocExpr.fvs (.read m (.stateAt e l) ty) = LocExpr.fvs e := by
  simp [LocExpr.fvs]

mutual
/-- An expression whose erasure, at the ambient stamp `s`, reads no `StateName`
(`LocExpr.hasRead`) reads what it reads. -/
theorem LocExpr.hfvs_eq_fvs_of_not_hasRead : ∀ (e : LocExpr) (s : StateLabel),
    e.hasRead s = false → LocExpr.hfvs e s = LocExpr.fvs e
  | .const _ _, _, _ | .op _ _ _, _, _ | .bvar _ _, _, _ => by simp [LocExpr.hfvs, LocExpr.fvs]
  | .read m l ty, s, h => by
    simpa [LocExpr.hfvs] using
      Location.hfvs_eq_fvs_of_not_hasRead m ty l s (by simpa [LocExpr.hasRead] using h)
  | .abs _ _ _ e, s, h => by simp [LocExpr.hfvs, LocExpr.hfvs_eq_fvs_of_not_hasRead e s h]
  | .quant _ _ _ _ a b, s, h | .app _ a b, s, h | .eq _ a b, s, h => by
    simp only [LocExpr.hasRead, Bool.or_eq_false_iff] at h
    simp [LocExpr.hfvs, LocExpr.fvs, LocExpr.hfvs_eq_fvs_of_not_hasRead a s h.1,
      LocExpr.hfvs_eq_fvs_of_not_hasRead b s h.2]
  | .ite _ c t e, s, h => by
    simp only [LocExpr.hasRead, Bool.or_eq_false_iff] at h
    simp [LocExpr.hfvs, LocExpr.fvs, LocExpr.hfvs_eq_fvs_of_not_hasRead c s h.1.1,
      LocExpr.hfvs_eq_fvs_of_not_hasRead t s h.1.2, LocExpr.hfvs_eq_fvs_of_not_hasRead e s h.2]
/-- `LocExpr.hfvs_eq_fvs_of_not_hasRead` for the read of a location. -/
theorem Location.hfvs_eq_fvs_of_not_hasRead (m : Core.ExpressionMetadata)
    (ty : Option Lambda.LMonoTy) : ∀ (l : Location) (s : StateLabel),
    l.hasRead s = false → Location.hfvs l s = LocExpr.fvs (.read m l ty)
  | .var x, .current, _ => by simp [Location.hfvs, LocExpr.fvs]
  | .var _, .entry, h | .var _, .custom _, h | .field _ _, _, h | .elem _ _, _, h => by
    simp [Location.hasRead] at h
  | .stateAt e t, _, h => by
    simpa [Location.hfvs] using
      LocExpr.hfvs_eq_fvs_of_not_hasRead e t (by simpa [Location.hasRead] using h)
end

mutual
/-- What the erasure of an expression that has no time binder reads is what it reads or the
heap variable. -/
theorem LocExpr.hfvs_sub : ∀ (e : LocExpr) (x : Core.CoreIdent), e.timePure = true →
    x ∈ LocExpr.hfvs e → x ∈ LocExpr.fvs e ∨ x = heapIdent
  | .const _ _, x, _, h => by simp [LocExpr.hfvs] at h
  | .op _ _ _, x, _, h => by simp [LocExpr.hfvs] at h
  | .bvar _ _, x, _, h => by simp [LocExpr.hfvs] at h
  | .read m l ty, x, ho, h => Location.hfvs_sub m ty l x ho (by simpa [LocExpr.hfvs] using h)
  | .abs _ _ _ e, x, ho, h => by
    simpa [LocExpr.fvs] using LocExpr.hfvs_sub e x ho (by simpa [LocExpr.hfvs] using h)
  | .quant _ _ _ _ tr e, x, ho, h => by
    simp only [LocExpr.timePure, Bool.and_eq_true] at ho
    simp only [LocExpr.hfvs, List.mem_append] at h
    rcases h with h | h
    · rcases LocExpr.hfvs_sub tr x ho.1 h with h' | h'
      · left; simp [LocExpr.fvs, h']
      · exact .inr h'
    · rcases LocExpr.hfvs_sub e x ho.2 h with h' | h'
      · left; simp [LocExpr.fvs, h']
      · exact .inr h'
  | .app _ f e, x, ho, h => by
    simp only [LocExpr.timePure, Bool.and_eq_true] at ho
    simp only [LocExpr.hfvs, List.mem_append] at h
    rcases h with h | h
    · rcases LocExpr.hfvs_sub f x ho.1 h with h' | h'
      · left; simp [LocExpr.fvs, h']
      · exact .inr h'
    · rcases LocExpr.hfvs_sub e x ho.2 h with h' | h'
      · left; simp [LocExpr.fvs, h']
      · exact .inr h'
  | .ite _ c t e, x, ho, h => by
    simp only [LocExpr.timePure, Bool.and_eq_true] at ho
    simp only [LocExpr.hfvs, List.mem_append] at h
    rcases h with (h | h) | h
    · rcases LocExpr.hfvs_sub c x ho.1.1 h with h' | h'
      · left; simp [LocExpr.fvs, h']
      · exact .inr h'
    · rcases LocExpr.hfvs_sub t x ho.1.2 h with h' | h'
      · left; simp [LocExpr.fvs, h']
      · exact .inr h'
    · rcases LocExpr.hfvs_sub e x ho.2 h with h' | h'
      · left; simp [LocExpr.fvs, h']
      · exact .inr h'
  | .eq _ a b, x, ho, h => by
    simp only [LocExpr.timePure, Bool.and_eq_true] at ho
    simp only [LocExpr.hfvs, List.mem_append] at h
    rcases h with h | h
    · rcases LocExpr.hfvs_sub a x ho.1 h with h' | h'
      · left; simp [LocExpr.fvs, h']
      · exact .inr h'
    · rcases LocExpr.hfvs_sub b x ho.2 h with h' | h'
      · left; simp [LocExpr.fvs, h']
      · exact .inr h'
/-- What the erasure of the read of a location that is no time binder and reads none reads is
what the read reads or the heap variable. -/
theorem Location.hfvs_sub (m : Core.ExpressionMetadata) (ty : Option Lambda.LMonoTy) :
    ∀ (l : Location) (x : Core.CoreIdent), l.timePure = true → x ∈ Location.hfvs l →
    x ∈ LocExpr.fvs (.read m l ty) ∨ x = heapIdent
  | .var y, x, _, h => by
    simp only [Location.hfvs, List.mem_singleton] at h
    subst h
    simp [LocExpr.fvs]
  | .field r f, x, ho, h => by
    simp only [Location.hfvs, List.mem_cons] at h
    rcases h with h | h
    · exact .inr h
    · rcases LocExpr.hfvs_sub r x ho h with h' | h'
      · left; simpa using h'
      · exact .inr h'
  | .elem a i, x, ho, h => by
    simp only [Location.timePure, Bool.and_eq_true] at ho
    simp only [Location.hfvs, List.mem_cons, List.mem_append] at h
    rcases h with h | h | h
    · exact .inr h
    · rcases LocExpr.hfvs_sub a x ho.1 h with h' | h'
      · left; simp [h']
      · exact .inr h'
    · rcases LocExpr.hfvs_sub i x ho.2 h with h' | h'
      · left; simp [h']
      · exact .inr h'
  | .stateAt _ _, _, ho, _ => by simp [Location.timePure] at ho
end

mutual
/-- What the erasure of an expression reads at the ambient stamp `s` is what the expression
reads or a `StateName`. -/
theorem LocExpr.hfvs_sub_or_old : ∀ (e : LocExpr) (s : StateLabel) (x : Core.CoreIdent),
    x ∈ LocExpr.hfvs e s → x ∈ LocExpr.fvs e ∨ StateName x
  | .const _ _, _, x, h | .op _ _ _, _, x, h | .bvar _ _, _, x, h => by simp [LocExpr.hfvs] at h
  | .read m l ty, s, x, h => Location.hfvs_sub_or_old m ty l s x (by simpa [LocExpr.hfvs] using h)
  | .abs _ _ _ e, s, x, h => by
    simpa [LocExpr.fvs] using LocExpr.hfvs_sub_or_old e s x (by simpa [LocExpr.hfvs] using h)
  | .quant _ _ _ _ a b, s, x, h | .app _ a b, s, x, h | .eq _ a b, s, x, h => by
    simp only [LocExpr.hfvs, List.mem_append] at h
    rcases h with h | h
    · exact (LocExpr.hfvs_sub_or_old a s x h).imp_left fun h' => by simp [LocExpr.fvs, h']
    · exact (LocExpr.hfvs_sub_or_old b s x h).imp_left fun h' => by simp [LocExpr.fvs, h']
  | .ite _ c t e, s, x, h => by
    simp only [LocExpr.hfvs, List.mem_append] at h
    rcases h with (h | h) | h
    · exact (LocExpr.hfvs_sub_or_old c s x h).imp_left fun h' => by simp [LocExpr.fvs, h']
    · exact (LocExpr.hfvs_sub_or_old t s x h).imp_left fun h' => by simp [LocExpr.fvs, h']
    · exact (LocExpr.hfvs_sub_or_old e s x h).imp_left fun h' => by simp [LocExpr.fvs, h']
/-- What the erasure of the read of a location reads at the ambient stamp `s` is what the read
reads or a `StateName`. -/
theorem Location.hfvs_sub_or_old (m : Core.ExpressionMetadata) (ty : Option Lambda.LMonoTy) :
    ∀ (l : Location) (s : StateLabel) (x : Core.CoreIdent), x ∈ Location.hfvs l s →
    x ∈ LocExpr.fvs (.read m l ty) ∨ StateName x
  | .var y, s, x, h => by
    simp only [Location.hfvs, List.mem_singleton] at h
    subst h
    cases s
    · exact .inr (.inr ⟨.entry, y, nofun, rfl⟩)
    · simp [LocExpr.fvs]
    · exact .inr (.inr ⟨.custom _, y, nofun, rfl⟩)
  | .field r f, s, x, h => by
    simp only [Location.hfvs, List.mem_cons] at h
    rcases h with rfl | h
    · exact .inr (StateName.heap s)
    · exact (LocExpr.hfvs_sub_or_old r s x h).imp_left fun h' => by simpa using h'
  | .elem a i, s, x, h => by
    simp only [Location.hfvs, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | h
    · exact .inr (StateName.heap s)
    · exact (LocExpr.hfvs_sub_or_old a s x h).imp_left fun h' => by simp [h']
    · exact (LocExpr.hfvs_sub_or_old i s x h).imp_left fun h' => by simp [h']
  | .stateAt e t, _, x, h => by
    simpa using LocExpr.hfvs_sub_or_old e t x (by simpa [Location.hfvs] using h)
end

mutual
/-- A name that the erasure of an expression without a snapshot label (`LocExpr.noCustomStamp`)
reads at the ambient stamp `s` is the name (`StateLabel.ident`) of a variable the expression
reads, or of the heap, at `s`, at `entry` or at `current`. -/
theorem LocExpr.hfvs_stamp : ∀ (e : LocExpr) (s : StateLabel) (x : Core.CoreIdent),
    x ∈ LocExpr.hfvs e s → e.noCustomStamp = true →
    ∃ t y, x = t.ident y ∧ (y ∈ LocExpr.fvs e ∨ y = heapIdent) ∧
      (t = s ∨ t = .entry ∨ t = .current)
  | .const _ _, _, x, h, _ | .op _ _ _, _, x, h, _ | .bvar _ _, _, x, h, _ => by
    simp [LocExpr.hfvs] at h
  | .read m l ty, s, x, h, hc =>
    Location.hfvs_stamp m ty l s x (by simpa [LocExpr.hfvs] using h)
      (by simpa [LocExpr.noCustomStamp] using hc)
  | .abs _ _ _ e, s, x, h, hc => by
    obtain ⟨t, y, h1, h2, h3⟩ := LocExpr.hfvs_stamp e s x (by simpa [LocExpr.hfvs] using h)
      (by simpa [LocExpr.noCustomStamp] using hc)
    exact ⟨t, y, h1, by simpa [LocExpr.fvs] using h2, h3⟩
  | .quant _ _ _ _ a b, s, x, h, hc | .app _ a b, s, x, h, hc | .eq _ a b, s, x, h, hc => by
    simp only [LocExpr.hfvs, List.mem_append] at h
    simp only [LocExpr.noCustomStamp, Bool.and_eq_true] at hc
    rcases h with h | h
    · obtain ⟨t, y, h1, h2, h3⟩ := LocExpr.hfvs_stamp a s x h hc.1
      exact ⟨t, y, h1, by rcases h2 with h2 | h2 <;> simp [LocExpr.fvs, h2], h3⟩
    · obtain ⟨t, y, h1, h2, h3⟩ := LocExpr.hfvs_stamp b s x h hc.2
      exact ⟨t, y, h1, by rcases h2 with h2 | h2 <;> simp [LocExpr.fvs, h2], h3⟩
  | .ite _ c a b, s, x, h, hc => by
    simp only [LocExpr.hfvs, List.mem_append] at h
    simp only [LocExpr.noCustomStamp, Bool.and_eq_true] at hc
    rcases h with (h | h) | h
    · obtain ⟨t, y, h1, h2, h3⟩ := LocExpr.hfvs_stamp c s x h hc.1.1
      exact ⟨t, y, h1, by rcases h2 with h2 | h2 <;> simp [LocExpr.fvs, h2], h3⟩
    · obtain ⟨t, y, h1, h2, h3⟩ := LocExpr.hfvs_stamp a s x h hc.1.2
      exact ⟨t, y, h1, by rcases h2 with h2 | h2 <;> simp [LocExpr.fvs, h2], h3⟩
    · obtain ⟨t, y, h1, h2, h3⟩ := LocExpr.hfvs_stamp b s x h hc.2
      exact ⟨t, y, h1, by rcases h2 with h2 | h2 <;> simp [LocExpr.fvs, h2], h3⟩
/-- A name that the erasure of the read of a location without a snapshot label reads at the
ambient stamp `s` is the name of a variable the read reads, or of the heap, at `s`, at `entry` or
at `current`. -/
theorem Location.hfvs_stamp (m : Core.ExpressionMetadata) (ty : Option Lambda.LMonoTy) :
    ∀ (l : Location) (s : StateLabel) (x : Core.CoreIdent), x ∈ Location.hfvs l s →
    l.noCustomStamp = true →
    ∃ t y, x = t.ident y ∧ (y ∈ LocExpr.fvs (.read m l ty) ∨ y = heapIdent) ∧
      (t = s ∨ t = .entry ∨ t = .current)
  | .var z, s, x, h, _ => by
    simp only [Location.hfvs, List.mem_singleton] at h
    exact ⟨s, z, h, .inl (by simp [LocExpr.fvs]), .inl rfl⟩
  | .field r f, s, x, h, hc => by
    simp only [Location.hfvs, List.mem_cons] at h
    simp only [Location.noCustomStamp] at hc
    rcases h with rfl | h
    · exact ⟨s, heapIdent, rfl, .inr rfl, .inl rfl⟩
    · obtain ⟨t, y, h1, h2, h3⟩ := LocExpr.hfvs_stamp r s x h hc
      exact ⟨t, y, h1, by rcases h2 with h2 | h2 <;> simp [LocExpr.fvs, h2], h3⟩
  | .elem a i, s, x, h, hc => by
    simp only [Location.hfvs, List.mem_cons, List.mem_append] at h
    simp only [Location.noCustomStamp, Bool.and_eq_true] at hc
    rcases h with rfl | h | h
    · exact ⟨s, heapIdent, rfl, .inr rfl, .inl rfl⟩
    · obtain ⟨t, y, h1, h2, h3⟩ := LocExpr.hfvs_stamp a s x h hc.1
      exact ⟨t, y, h1, by rcases h2 with h2 | h2 <;> simp [LocExpr.fvs, h2], h3⟩
    · obtain ⟨t, y, h1, h2, h3⟩ := LocExpr.hfvs_stamp i s x h hc.2
      exact ⟨t, y, h1, by rcases h2 with h2 | h2 <;> simp [LocExpr.fvs, h2], h3⟩
  | .stateAt e t, s, x, h, hc => by
    simp only [Location.hfvs] at h
    have ht : ∀ l, t ≠ .custom l := by rintro l rfl; simp [Location.noCustomStamp] at hc
    have he : LocExpr.noCustomStamp e = true := by cases t <;> simp_all [Location.noCustomStamp]
    obtain ⟨t', y, h1, h2, h3⟩ := LocExpr.hfvs_stamp e t x h he
    refine ⟨t', y, h1, by rcases h2 with h2 | h2 <;> simp [LocExpr.fvs, h2], ?_⟩
    rcases h3 with rfl | h3
    · cases t' with
      | custom l => exact absurd rfl (ht l)
      | entry => exact .inr (.inl rfl)
      | current => exact .inr (.inr rfl)
    · exact .inr h3
end

mutual
/-- What an expression without a time binder reads, its erasure reads. -/
theorem LocExpr.fvs_sub_hfvs : ∀ (e : LocExpr) (x : Core.CoreIdent), e.timePure = true →
    x ∈ LocExpr.fvs e → x ∈ LocExpr.hfvs e
  | .const _ _, x, _, h => by simp [LocExpr.fvs] at h
  | .op _ _ _, x, _, h => by simp [LocExpr.fvs] at h
  | .bvar _ _, x, _, h => by simp [LocExpr.fvs] at h
  | .read m l ty, x, ho, h => by
    simpa [LocExpr.hfvs] using Location.fvs_sub_hfvs m ty l x ho h
  | .abs _ _ _ e, x, ho, h => by
    simpa [LocExpr.hfvs] using LocExpr.fvs_sub_hfvs e x ho (by simpa [LocExpr.fvs] using h)
  | .quant _ _ _ _ tr e, x, ho, h => by
    simp only [LocExpr.timePure, Bool.and_eq_true] at ho
    simp only [LocExpr.fvs, Lambda.LExpr.LExpr.getVars.eq_6, List.mem_append] at h
    simp only [LocExpr.hfvs, List.mem_append]
    rcases h with h | h
    · exact .inl (LocExpr.fvs_sub_hfvs tr x ho.1 h)
    · exact .inr (LocExpr.fvs_sub_hfvs e x ho.2 h)
  | .app _ f e, x, ho, h => by
    simp only [LocExpr.timePure, Bool.and_eq_true] at ho
    simp only [LocExpr.fvs, Lambda.LExpr.LExpr.getVars.eq_7, List.mem_append] at h
    simp only [LocExpr.hfvs, List.mem_append]
    rcases h with h | h
    · exact .inl (LocExpr.fvs_sub_hfvs f x ho.1 h)
    · exact .inr (LocExpr.fvs_sub_hfvs e x ho.2 h)
  | .ite _ c t e, x, ho, h => by
    simp only [LocExpr.timePure, Bool.and_eq_true] at ho
    simp only [LocExpr.fvs, Lambda.LExpr.LExpr.getVars.eq_8, List.append_assoc, List.mem_append] at h
    simp only [LocExpr.hfvs, List.mem_append]
    rcases h with h | h | h
    · exact .inl (.inl (LocExpr.fvs_sub_hfvs c x ho.1.1 h))
    · exact .inl (.inr (LocExpr.fvs_sub_hfvs t x ho.1.2 h))
    · exact .inr (LocExpr.fvs_sub_hfvs e x ho.2 h)
  | .eq _ a b, x, ho, h => by
    simp only [LocExpr.timePure, Bool.and_eq_true] at ho
    simp only [LocExpr.fvs, Lambda.LExpr.LExpr.getVars.eq_9, List.mem_append] at h
    simp only [LocExpr.hfvs, List.mem_append]
    rcases h with h | h
    · exact .inl (LocExpr.fvs_sub_hfvs a x ho.1 h)
    · exact .inr (LocExpr.fvs_sub_hfvs b x ho.2 h)
/-- What the read of a location without a time binder reads, the erasure of the read reads. -/
theorem Location.fvs_sub_hfvs (m : Core.ExpressionMetadata) (ty : Option Lambda.LMonoTy) :
    ∀ (l : Location) (x : Core.CoreIdent), l.timePure = true → x ∈ LocExpr.fvs (.read m l ty) →
    x ∈ Location.hfvs l
  | .var y, x, _, h => by simpa [Location.hfvs, LocExpr.fvs] using h
  | .field r f, x, ho, h => by
    simp only [Location.hfvs, List.mem_cons]
    exact .inr (LocExpr.fvs_sub_hfvs r x ho (by simpa using h))
  | .elem a i, x, ho, h => by
    simp only [Location.timePure, Bool.and_eq_true] at ho
    simp only [LocExpr.fvs_read_elem, List.mem_append] at h
    simp only [Location.hfvs, List.mem_cons, List.mem_append]
    rcases h with h | h
    · exact .inr (.inl (LocExpr.fvs_sub_hfvs a x ho.1 h))
    · exact .inr (.inr (LocExpr.fvs_sub_hfvs i x ho.2 h))
  | .stateAt _ _, _, ho, _ => by simp [Location.timePure] at ho
end

end

end Cortex
