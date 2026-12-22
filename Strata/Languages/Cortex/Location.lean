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

/-- The name of the variable whose recorded value the store of a check reads at the name `n`
(`Stamps.bind`): the variable of a name at a snapshot label (`labelOf?`), else of an `old` name
(`oldOf?`), if `n` is one of them. A pass refuses the names whose variable is one it makes
fresh. -/
@[expose] def stampVar? (n : String) : Option String :=
  ((labelOf? ⟨n, ()⟩).map (·.2.name)).or ((oldOf? ⟨n, ()⟩).map (·.name))

/-- The variable of a name at a snapshot label is the variable `labelOf?` decodes. -/
theorem stampVar?_of_labelOf {y x : Core.CoreIdent} {l : String} (h : labelOf? y = some (l, x)) :
    stampVar? y.name = some x.name := by
  obtain ⟨n, ⟨⟩⟩ := y
  simp [stampVar?, h]

/-- The variable of an `old` name that is no name at a snapshot label is the variable `oldOf?`
decodes. -/
theorem stampVar?_of_oldOf {y x : Core.CoreIdent} (hl : labelOf? y = none)
    (h : oldOf? y = some x) : stampVar? y.name = some x.name := by
  obtain ⟨n, ⟨⟩⟩ := y
  simp [stampVar?, hl, h]

/-- A name with a variable (`stampVar?`) has the prefix `old @`, or it is the `old` name of its
variable. -/
theorem stampVar?_some {n m : String} (h : stampVar? n = some m) :
    "old @".toList <+: n.toList ∨ n = "old " ++ m := by
  unfold stampVar? at h
  cases hl : labelOf? ⟨n, ()⟩ with
  | some lx =>
    refine .inl ?_
    unfold labelOf? at hl
    split at hl
    · next r hr => exact ⟨r, by simp [hr]⟩
    · cases hl
  | none =>
    simp only [hl, Option.map_none, Option.none_or, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, rfl⟩ := h
    have := congrArg Lambda.Identifier.name (oldOf?_sound hx)
    exact .inr (by simpa [oldIdent, Core.CoreIdent.mkOld, Core.CoreIdent.oldStr] using this)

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

/-- What a read set gives the variables of: the call of the operator `n`, or a quantifier with
    the binder type `ty`. -/
inductive ReadKey where
  | op (n : String)
  | binder (ty : Option Lambda.LMonoTy)

/-- The variables that a call of each operator, and a quantifier over each binder type, read at
    the current stamp: for a function that reads state, the heap and the globals it reads; for a
    quantifier over objects, the heap, whose allocated objects it ranges over; for every other
    operator and binder type, none. -/
abbrev ReadsOf := ReadKey → List Core.CoreIdent

/-- No operator or binder reads a variable. -/
@[expose] def noReads : ReadsOf := fun _ => []

@[simp] theorem noReads_apply (n : ReadKey) : noReads n = [] := rfl

mutual
/-- The variables the erasure of a Cortex expression reads at the ambient stamp `s`: the names
    (`StateLabel.ident`) of the variables it reads and of the heap, for a read of a field or of an
    element, at the stamp each read is bound to, and the names at `s` of the variables `rd o`
    that a call of an operator `o` reads. A time binder `e@t` sets the stamp of the time-free
    reads of `e` to `t`. -/
@[expose] def LocExpr.hfvs : LocExpr → (s : StateLabel := .current) → (rd : ReadsOf := noReads) →
    List Core.CoreIdent
  | .const _ _, _, _ => []
  | .op _ o _, s, rd => (rd (.op o.name)).map s.ident
  | .bvar _ _, _, _ => []
  | .read _ l _, s, rd => Location.hfvs l s rd
  | .abs _ _ _ e, s, rd => LocExpr.hfvs e s rd
  | .quant _ _ _ ty tr e, s, rd =>
    LocExpr.hfvs tr s rd ++ (rd (.binder ty)).map s.ident ++ LocExpr.hfvs e s rd
  | .app _ f e, s, rd => LocExpr.hfvs f s rd ++ LocExpr.hfvs e s rd
  | .ite _ c t e, s, rd => LocExpr.hfvs c s rd ++ LocExpr.hfvs t s rd ++ LocExpr.hfvs e s rd
  | .eq _ a b, s, rd => LocExpr.hfvs a s rd ++ LocExpr.hfvs b s rd
/-- The variables the erasure of the read of a location reads at the ambient stamp `s`. -/
@[expose] def Location.hfvs : Location → (s : StateLabel := .current) → (rd : ReadsOf := noReads) →
    List Core.CoreIdent
  | .var x, s, _ => [s.ident x]
  | .field r _, s, rd => s.ident heapIdent :: LocExpr.hfvs r s rd
  | .elem a i, s, rd => s.ident heapIdent :: (LocExpr.hfvs a s rd ++ LocExpr.hfvs i s rd)
  | .stateAt e t, _, rd => LocExpr.hfvs e t rd
end

mutual
/-- The variables an expression reads without the calls' read sets are among those with them. -/
theorem LocExpr.hfvs_noReads_sub (rd : ReadsOf) : ∀ (e : LocExpr) (s : StateLabel)
    (x : Core.CoreIdent), x ∈ LocExpr.hfvs e s → x ∈ LocExpr.hfvs e s rd
  | .const _ _, _, _, h | .op _ _ _, _, _, h | .bvar _ _, _, _, h => by simp [LocExpr.hfvs] at h
  | .read _ l _, s, x, h => Location.hfvs_noReads_sub rd l s x h
  | .abs _ _ _ e, s, x, h => LocExpr.hfvs_noReads_sub rd e s x h
  | .quant _ _ _ _ a b, s, x, h => by
    simp only [LocExpr.hfvs, noReads_apply, List.map_nil, List.append_nil, List.mem_append] at h ⊢
    exact h.imp (fun h => .inl (LocExpr.hfvs_noReads_sub rd a s x h))
      (LocExpr.hfvs_noReads_sub rd b s x)
  | .app _ a b, s, x, h | .eq _ a b, s, x, h => by
    simp only [LocExpr.hfvs, List.mem_append] at h ⊢
    exact h.imp (LocExpr.hfvs_noReads_sub rd a s x) (LocExpr.hfvs_noReads_sub rd b s x)
  | .ite _ c a b, s, x, h => by
    simp only [LocExpr.hfvs, List.mem_append] at h ⊢
    exact h.imp (Or.imp (LocExpr.hfvs_noReads_sub rd c s x) (LocExpr.hfvs_noReads_sub rd a s x))
      (LocExpr.hfvs_noReads_sub rd b s x)
/-- `LocExpr.hfvs_noReads_sub` for the read of a location. -/
theorem Location.hfvs_noReads_sub (rd : ReadsOf) : ∀ (l : Location) (s : StateLabel)
    (x : Core.CoreIdent), x ∈ Location.hfvs l s → x ∈ Location.hfvs l s rd
  | .var _, _, _, h => h
  | .field r _, s, x, h => by
    simp only [Location.hfvs, List.mem_cons] at h ⊢
    exact h.imp_right (LocExpr.hfvs_noReads_sub rd r s x)
  | .elem a i, s, x, h => by
    simp only [Location.hfvs, List.mem_cons, List.mem_append] at h ⊢
    exact h.imp_right (Or.imp (LocExpr.hfvs_noReads_sub rd a s x)
      (LocExpr.hfvs_noReads_sub rd i s x))
  | .stateAt e t, _, x, h => LocExpr.hfvs_noReads_sub rd e t x h
end

mutual
/-- The variables an expression reads with a read set are among those with a larger one. -/
theorem LocExpr.hfvs_rd_mono {rd rd' : ReadsOf} (h : ∀ n, ∀ y ∈ rd n, y ∈ rd' n) :
    ∀ (e : LocExpr) (s : StateLabel) (x : Core.CoreIdent),
    x ∈ LocExpr.hfvs e s rd → x ∈ LocExpr.hfvs e s rd'
  | .const _ _, _, _, hx | .bvar _ _, _, _, hx => by simp [LocExpr.hfvs] at hx
  | .op _ _ _, _, _, hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact List.mem_map.2 ⟨y, h _ y hy, rfl⟩
  | .read _ l _, s, x, hx => Location.hfvs_rd_mono h l s x hx
  | .abs _ _ _ e, s, x, hx => LocExpr.hfvs_rd_mono h e s x hx
  | .quant _ _ _ _ a b, s, x, hx => by
    simp only [LocExpr.hfvs, List.mem_append] at hx ⊢
    refine hx.imp (Or.imp (LocExpr.hfvs_rd_mono h a s x) fun hx => ?_)
      (LocExpr.hfvs_rd_mono h b s x)
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact List.mem_map.2 ⟨y, h _ y hy, rfl⟩
  | .app _ a b, s, x, hx | .eq _ a b, s, x, hx => by
    simp only [LocExpr.hfvs, List.mem_append] at hx ⊢
    exact hx.imp (LocExpr.hfvs_rd_mono h a s x) (LocExpr.hfvs_rd_mono h b s x)
  | .ite _ c a b, s, x, hx => by
    simp only [LocExpr.hfvs, List.mem_append] at hx ⊢
    exact hx.imp (Or.imp (LocExpr.hfvs_rd_mono h c s x) (LocExpr.hfvs_rd_mono h a s x))
      (LocExpr.hfvs_rd_mono h b s x)
/-- `LocExpr.hfvs_rd_mono` for the read of a location. -/
theorem Location.hfvs_rd_mono {rd rd' : ReadsOf} (h : ∀ n, ∀ y ∈ rd n, y ∈ rd' n) :
    ∀ (l : Location) (s : StateLabel) (x : Core.CoreIdent),
    x ∈ Location.hfvs l s rd → x ∈ Location.hfvs l s rd'
  | .var _, _, _, hx => hx
  | .field r _, s, x, hx => by
    simp only [Location.hfvs, List.mem_cons] at hx ⊢
    exact hx.imp_right (LocExpr.hfvs_rd_mono h r s x)
  | .elem a i, s, x, hx => by
    simp only [Location.hfvs, List.mem_cons, List.mem_append] at hx ⊢
    exact hx.imp_right (Or.imp (LocExpr.hfvs_rd_mono h a s x) (LocExpr.hfvs_rd_mono h i s x))
  | .stateAt e t, _, x, hx => LocExpr.hfvs_rd_mono h e t x hx
end

mutual
/-- Whether the erasure of a Cortex expression, at the ambient stamp `s`, reads a `StateName`:
    it reads a field, an element, a variable bound to a stamp other than `current`, or calls an
    operator `o` with reads `rd o`. -/
@[expose] def LocExpr.hasRead : LocExpr → (s : StateLabel := .current) → (rd : ReadsOf := noReads) →
    Bool
  | .const _ _, _, _ => false
  | .op _ o _, _, rd => !(rd (.op o.name)).isEmpty
  | .bvar _ _, _, _ => false
  | .read _ l _, s, rd => Location.hasRead l s rd
  | .abs _ _ _ e, s, rd => LocExpr.hasRead e s rd
  | .quant _ _ _ ty tr e, s, rd =>
    LocExpr.hasRead tr s rd || !(rd (.binder ty)).isEmpty || LocExpr.hasRead e s rd
  | .app _ f e, s, rd => LocExpr.hasRead f s rd || LocExpr.hasRead e s rd
  | .ite _ c t e, s, rd =>
    LocExpr.hasRead c s rd || LocExpr.hasRead t s rd || LocExpr.hasRead e s rd
  | .eq _ a b, s, rd => LocExpr.hasRead a s rd || LocExpr.hasRead b s rd
/-- Whether the erasure of the read of a location, at the ambient stamp `s`, reads a
    `StateName`. -/
@[expose] def Location.hasRead : Location → (s : StateLabel := .current) → (rd : ReadsOf :=
    noReads) →
    Bool
  | .var _, .current, _ => false
  | .var _, .entry, _ => true
  | .var _, .custom _, _ => true
  | .field _ _, _, _ => true
  | .elem _ _, _, _ => true
  | .stateAt e t, _, rd => LocExpr.hasRead e t rd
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

/-- A read set lists the heap for each operator it lists variables for, as
`UnorderedProgram.sfReads` does: a call of a state-reading function reads the heap. -/
@[expose] def ReadsOf.ReadsHeap (rd : ReadsOf) : Prop := ∀ n, rd n ≠ [] → heapIdent ∈ rd n

/-- No operator reads a variable. -/
theorem ReadsOf.readsHeap_noReads : ReadsOf.ReadsHeap noReads := fun _ h => absurd rfl h

/-- A time-pure expression that reads a field or an element, or calls an operator with variables
in a read set `rd` that lists the heap, names the heap variable in the erasure. -/
theorem LocExpr.heapIdent_mem_hfvs_of_hasRead_rd {rd : ReadsOf} (hrd : rd.ReadsHeap) :
    ∀ e : LocExpr, e.hasRead .current rd = true → e.timePure = true →
      heapIdent ∈ LocExpr.hfvs e .current rd
  | .const _ _, h, _ | .bvar _ _, h, _ => by simp [LocExpr.hasRead] at h
  | .op _ o _, h, _ => List.mem_map_of_mem (f := StateLabel.current.ident)
      (hrd (.op o.name) (by simpa [LocExpr.hasRead] using h))
  | .read _ (.var _) _, h, _ => by simp [LocExpr.hasRead, Location.hasRead] at h
  | .read _ (.field _ _) _, _, _ | .read _ (.elem _ _) _, _, _ => by
    simp [LocExpr.hfvs, Location.hfvs]
  | .read _ (.stateAt _ _) _, _, ho => by simp [LocExpr.timePure, Location.timePure] at ho
  | .abs _ _ _ e, h, ho => LocExpr.heapIdent_mem_hfvs_of_hasRead_rd hrd e h ho
  | .quant _ _ _ ty a b, h, ho => by
    simp only [LocExpr.hasRead, Bool.or_eq_true] at h
    simp only [LocExpr.timePure, Bool.and_eq_true] at ho
    rcases h with (h | h) | h
    · simp [LocExpr.hfvs, LocExpr.heapIdent_mem_hfvs_of_hasRead_rd hrd a h ho.1]
    · simp only [LocExpr.hfvs, List.mem_append]
      exact .inl (.inr (List.mem_map_of_mem (hrd (.binder ty) (by simpa using h))))
    · simp [LocExpr.hfvs, LocExpr.heapIdent_mem_hfvs_of_hasRead_rd hrd b h ho.2]
  | .app _ a b, h, ho | .eq _ a b, h, ho => by
    simp only [LocExpr.hasRead, Bool.or_eq_true] at h
    simp only [LocExpr.timePure, Bool.and_eq_true] at ho
    rcases h with h | h
    · simp [LocExpr.hfvs, LocExpr.heapIdent_mem_hfvs_of_hasRead_rd hrd a h ho.1]
    · simp [LocExpr.hfvs, LocExpr.heapIdent_mem_hfvs_of_hasRead_rd hrd b h ho.2]
  | .ite _ c a b, h, ho => by
    simp only [LocExpr.hasRead, Bool.or_eq_true] at h
    simp only [LocExpr.timePure, Bool.and_eq_true] at ho
    rcases h with (h | h) | h
    · simp [LocExpr.hfvs, LocExpr.heapIdent_mem_hfvs_of_hasRead_rd hrd c h ho.1.1]
    · simp [LocExpr.hfvs, LocExpr.heapIdent_mem_hfvs_of_hasRead_rd hrd a h ho.1.2]
    · simp [LocExpr.hfvs, LocExpr.heapIdent_mem_hfvs_of_hasRead_rd hrd b h ho.2]

/-- A time-pure expression that reads a field or an element names the
heap variable in the erasure. -/
theorem LocExpr.heapIdent_mem_hfvs_of_hasRead (e : LocExpr) (h : e.hasRead = true)
    (ho : e.timePure = true) : heapIdent ∈ LocExpr.hfvs e :=
  LocExpr.heapIdent_mem_hfvs_of_hasRead_rd ReadsOf.readsHeap_noReads e h ho

/-- The name at the stamp `s` of a variable of a read set that lists the heap. -/
private theorem ReadsOf.stateName_mem {rd : ReadsOf} (hrd : rd.ReadsHeap) {n : ReadKey}
    (h : !(rd n).isEmpty = true) (s : StateLabel) : ∃ x ∈ (rd n).map s.ident, StateName x :=
  ⟨_, List.mem_map_of_mem (hrd n (by simpa using h)), StateName.heap s⟩

mutual
/-- An expression that reads, at the ambient stamp `s`, a location that is no variable at the
current state, or calls an operator with variables in `rd`, names a `StateName` in its erasure,
when `rd` lists the heap first. -/
theorem LocExpr.stateName_mem_hfvs_of_hasRead_rd {rd : ReadsOf} (hrd : rd.ReadsHeap) :
    ∀ (e : LocExpr) (s : StateLabel), e.hasRead s rd = true → ∃ x ∈ LocExpr.hfvs e s rd,
      StateName x
  | .const _ _, _, h | .bvar _ _, _, h => by simp [LocExpr.hasRead] at h
  | .op _ _ _, s, h => ReadsOf.stateName_mem hrd h s
  | .read _ l _, s, h => Location.stateName_mem_hfvs_of_hasRead_rd hrd l s h
  | .abs _ _ _ e, s, h => LocExpr.stateName_mem_hfvs_of_hasRead_rd hrd e s h
  | .quant _ _ _ _ a b, s, h => by
    simp only [LocExpr.hasRead, Bool.or_eq_true] at h
    rcases h with (h | h) | h
    · obtain ⟨x, hx, hs⟩ := LocExpr.stateName_mem_hfvs_of_hasRead_rd hrd a s h
      exact ⟨x, by simp [LocExpr.hfvs, hx], hs⟩
    · obtain ⟨x, hx, hs⟩ := ReadsOf.stateName_mem hrd h s
      exact ⟨x, by simp only [LocExpr.hfvs, List.mem_append]; exact .inl (.inr hx), hs⟩
    · obtain ⟨x, hx, hs⟩ := LocExpr.stateName_mem_hfvs_of_hasRead_rd hrd b s h
      exact ⟨x, by simp [LocExpr.hfvs, hx], hs⟩
  | .app _ a b, s, h | .eq _ a b, s, h => by
    simp only [LocExpr.hasRead, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨x, hx, hs⟩ := LocExpr.stateName_mem_hfvs_of_hasRead_rd hrd a s h
      exact ⟨x, by simp [LocExpr.hfvs, hx], hs⟩
    · obtain ⟨x, hx, hs⟩ := LocExpr.stateName_mem_hfvs_of_hasRead_rd hrd b s h
      exact ⟨x, by simp [LocExpr.hfvs, hx], hs⟩
  | .ite _ c a b, s, h => by
    simp only [LocExpr.hasRead, Bool.or_eq_true] at h
    rcases h with (h | h) | h
    · obtain ⟨x, hx, hs⟩ := LocExpr.stateName_mem_hfvs_of_hasRead_rd hrd c s h
      exact ⟨x, by simp [LocExpr.hfvs, hx], hs⟩
    · obtain ⟨x, hx, hs⟩ := LocExpr.stateName_mem_hfvs_of_hasRead_rd hrd a s h
      exact ⟨x, by simp [LocExpr.hfvs, hx], hs⟩
    · obtain ⟨x, hx, hs⟩ := LocExpr.stateName_mem_hfvs_of_hasRead_rd hrd b s h
      exact ⟨x, by simp [LocExpr.hfvs, hx], hs⟩
/-- `LocExpr.stateName_mem_hfvs_of_hasRead_rd` for the read of a location. -/
theorem Location.stateName_mem_hfvs_of_hasRead_rd {rd : ReadsOf} (hrd : rd.ReadsHeap) :
    ∀ (l : Location) (s : StateLabel), l.hasRead s rd = true → ∃ x ∈ Location.hfvs l s rd,
      StateName x
  | .var _, .current, h => by simp [Location.hasRead] at h
  | .var y, .entry, _ => ⟨_, .head _, .inr ⟨.entry, y, nofun, rfl⟩⟩
  | .var y, .custom n, _ => ⟨_, .head _, .inr ⟨.custom n, y, nofun, rfl⟩⟩
  | .field _ _, s, _ | .elem _ _, s, _ => ⟨_, .head _, StateName.heap s⟩
  | .stateAt e t, _, h => LocExpr.stateName_mem_hfvs_of_hasRead_rd hrd e t h
end

/-- An expression that reads, at the ambient stamp `s`, a location that is no variable at the
current state names a `StateName` in its erasure. -/
theorem LocExpr.stateName_mem_hfvs_of_hasRead (e : LocExpr) (s : StateLabel)
    (h : e.hasRead s = true) : ∃ x ∈ LocExpr.hfvs e s, StateName x :=
  LocExpr.stateName_mem_hfvs_of_hasRead_rd ReadsOf.readsHeap_noReads e s h

/-- The read of a location that is, at the ambient stamp `s`, no variable at the current state
names a `StateName` in its erasure. -/
theorem Location.stateName_mem_hfvs_of_hasRead (l : Location) (s : StateLabel)
    (h : l.hasRead s = true) : ∃ x ∈ Location.hfvs l s, StateName x :=
  Location.stateName_mem_hfvs_of_hasRead_rd ReadsOf.readsHeap_noReads l s h

mutual
/-- The expression with each read of a field replaced by `g` of the field and of the receiver,
    itself lowered; a read that `g` does not lower, and a read of an element, is kept, with its
    receiver, array and index lowered; a quantifier whose binder type `gq` maps to `(ty', w)` gets
    the binder type `ty'` and the body `w` of the lowered body. -/
@[expose] def LocExpr.lowerReads (g : FieldRef → LocExpr → Option LocExpr)
    (gq : Option Lambda.LMonoTy → Option (Option Lambda.LMonoTy ×
      (Lambda.QuantifierKind → Core.ExpressionMetadata → LocExpr → LocExpr))) :
    LocExpr → LocExpr
  | .const m c => .const m c
  | .op m o ty => .op m o ty
  | .bvar m i => .bvar m i
  | .read m l ty => Location.lowerReads g gq m ty l
  | .abs m n ty e => .abs m n ty (LocExpr.lowerReads g gq e)
  | .quant m k n ty tr e =>
    match gq ty with
    | some (ty', w) =>
      .quant m k n ty' (LocExpr.lowerReads g gq tr) (w k m (LocExpr.lowerReads g gq e))
    | none => .quant m k n ty (LocExpr.lowerReads g gq tr) (LocExpr.lowerReads g gq e)
  | .app m f e => .app m (LocExpr.lowerReads g gq f) (LocExpr.lowerReads g gq e)
  | .ite m c t e => .ite m (LocExpr.lowerReads g gq c) (LocExpr.lowerReads g gq t) (LocExpr.lowerReads g gq e)
  | .eq m a b => .eq m (LocExpr.lowerReads g gq a) (LocExpr.lowerReads g gq b)
/-- The lowering of the read of a location, annotated `ty`, in an expression with metadata `m`. -/
@[expose] def Location.lowerReads (g : FieldRef → LocExpr → Option LocExpr)
    (gq : Option Lambda.LMonoTy → Option (Option Lambda.LMonoTy ×
      (Lambda.QuantifierKind → Core.ExpressionMetadata → LocExpr → LocExpr)))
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
  mapChildren_id l := by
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
(`LocExpr.hasRead`), and calls no operator with variables in `rd`, reads what it reads. -/
theorem LocExpr.hfvs_eq_fvs_of_not_hasRead {rd : ReadsOf} : ∀ (e : LocExpr) (s : StateLabel),
    e.hasRead s rd = false → LocExpr.hfvs e s rd = LocExpr.fvs e
  | .const _ _, _, _ | .bvar _ _, _, _ => by simp [LocExpr.hfvs, LocExpr.fvs]
  | .op _ _ _, _, h => by simp_all [LocExpr.hfvs, LocExpr.hasRead, LocExpr.fvs]
  | .read m l ty, s, h => by
    simpa [LocExpr.hfvs] using
      Location.hfvs_eq_fvs_of_not_hasRead m ty l s (by simpa [LocExpr.hasRead] using h)
  | .abs _ _ _ e, s, h => by simp [LocExpr.hfvs, LocExpr.hfvs_eq_fvs_of_not_hasRead e s h]
  | .quant _ _ _ _ a b, s, h => by
    simp only [LocExpr.hasRead, Bool.or_eq_false_iff, Bool.not_eq_false', List.isEmpty_iff] at h
    simp [LocExpr.hfvs, LocExpr.fvs, h.1.2, LocExpr.hfvs_eq_fvs_of_not_hasRead a s h.1.1,
      LocExpr.hfvs_eq_fvs_of_not_hasRead b s h.2]
  | .app _ a b, s, h | .eq _ a b, s, h => by
    simp only [LocExpr.hasRead, Bool.or_eq_false_iff] at h
    simp [LocExpr.hfvs, LocExpr.fvs, LocExpr.hfvs_eq_fvs_of_not_hasRead a s h.1,
      LocExpr.hfvs_eq_fvs_of_not_hasRead b s h.2]
  | .ite _ c t e, s, h => by
    simp only [LocExpr.hasRead, Bool.or_eq_false_iff] at h
    simp [LocExpr.hfvs, LocExpr.fvs, LocExpr.hfvs_eq_fvs_of_not_hasRead c s h.1.1,
      LocExpr.hfvs_eq_fvs_of_not_hasRead t s h.1.2, LocExpr.hfvs_eq_fvs_of_not_hasRead e s h.2]
/-- `LocExpr.hfvs_eq_fvs_of_not_hasRead` for the read of a location. -/
theorem Location.hfvs_eq_fvs_of_not_hasRead {rd : ReadsOf} (m : Core.ExpressionMetadata)
    (ty : Option Lambda.LMonoTy) : ∀ (l : Location) (s : StateLabel),
    l.hasRead s rd = false → Location.hfvs l s rd = LocExpr.fvs (.read m l ty)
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
    simp only [LocExpr.hfvs, noReads_apply, List.map_nil, List.append_nil, List.mem_append] at h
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
/-- Whether an expression calls no operator that the read set `rd` lists variables for. -/
@[expose] def LocExpr.noCalls (rd : ReadsOf) : LocExpr → Bool
  | .const _ _ => true
  | .op _ o _ => (rd (.op o.name)).isEmpty
  | .bvar _ _ => true
  | .read _ l _ => Location.noCalls rd l
  | .abs _ _ _ e => LocExpr.noCalls rd e
  | .quant _ _ _ ty tr e =>
    LocExpr.noCalls rd tr && (rd (.binder ty)).isEmpty && LocExpr.noCalls rd e
  | .app _ f e => LocExpr.noCalls rd f && LocExpr.noCalls rd e
  | .ite _ c t e => LocExpr.noCalls rd c && LocExpr.noCalls rd t && LocExpr.noCalls rd e
  | .eq _ a b => LocExpr.noCalls rd a && LocExpr.noCalls rd b
/-- Whether the read of a location calls no operator that `rd` lists variables for. -/
@[expose] def Location.noCalls (rd : ReadsOf) : Location → Bool
  | .var _ => true
  | .field r _ => LocExpr.noCalls rd r
  | .elem a i => LocExpr.noCalls rd a && LocExpr.noCalls rd i
  | .stateAt e _ => LocExpr.noCalls rd e
end

mutual
/-- An expression that calls no operator of the read set `rd` reads what it reads without one. -/
theorem LocExpr.hfvs_of_noCalls {rd : ReadsOf} : ∀ (e : LocExpr) (s : StateLabel),
    e.noCalls rd = true → LocExpr.hfvs e s rd = LocExpr.hfvs e s
  | .const _ _, _, _ | .bvar _ _, _, _ => rfl
  | .op _ _ _, _, h => by simp_all [LocExpr.noCalls, LocExpr.hfvs]
  | .read _ l _, s, h => Location.hfvs_of_noCalls l s h
  | .abs _ _ _ e, s, h => LocExpr.hfvs_of_noCalls e s h
  | .quant _ _ _ _ a b, s, h => by
    simp only [LocExpr.noCalls, Bool.and_eq_true, List.isEmpty_iff] at h
    simp only [LocExpr.hfvs, LocExpr.hfvs_of_noCalls a s h.1.1, LocExpr.hfvs_of_noCalls b s h.2,
      h.1.2, noReads_apply]
  | .app _ a b, s, h | .eq _ a b, s, h => by
    simp only [LocExpr.noCalls, Bool.and_eq_true] at h
    simp only [LocExpr.hfvs, LocExpr.hfvs_of_noCalls a s h.1, LocExpr.hfvs_of_noCalls b s h.2]
  | .ite _ c a b, s, h => by
    simp only [LocExpr.noCalls, Bool.and_eq_true] at h
    simp only [LocExpr.hfvs, LocExpr.hfvs_of_noCalls c s h.1.1, LocExpr.hfvs_of_noCalls a s h.1.2,
      LocExpr.hfvs_of_noCalls b s h.2]
/-- `LocExpr.hfvs_of_noCalls` for the read of a location. -/
theorem Location.hfvs_of_noCalls {rd : ReadsOf} : ∀ (l : Location) (s : StateLabel),
    l.noCalls rd = true → Location.hfvs l s rd = Location.hfvs l s
  | .var _, _, _ => rfl
  | .field r _, s, h => by simp only [Location.hfvs, LocExpr.hfvs_of_noCalls r s h]
  | .elem a i, s, h => by
    simp only [Location.noCalls, Bool.and_eq_true] at h
    simp only [Location.hfvs, LocExpr.hfvs_of_noCalls a s h.1, LocExpr.hfvs_of_noCalls i s h.2]
  | .stateAt e t, _, h => LocExpr.hfvs_of_noCalls e t h
end

mutual
/-- An expression that calls no operator of the read set `rd` reads a `StateName` with `rd`
when it does without. -/
theorem LocExpr.hasRead_of_noCalls {rd : ReadsOf} : ∀ (e : LocExpr) (s : StateLabel),
    e.noCalls rd = true → e.hasRead s rd = e.hasRead s
  | .const _ _, _, _ | .bvar _ _, _, _ => rfl
  | .op _ _ _, _, h => by simp_all [LocExpr.noCalls, LocExpr.hasRead]
  | .read _ l _, s, h => Location.hasRead_of_noCalls l s h
  | .abs _ _ _ e, s, h => LocExpr.hasRead_of_noCalls e s h
  | .quant _ _ _ _ a b, s, h => by
    simp only [LocExpr.noCalls, Bool.and_eq_true, List.isEmpty_iff] at h
    simp only [LocExpr.hasRead, LocExpr.hasRead_of_noCalls a s h.1.1,
      LocExpr.hasRead_of_noCalls b s h.2, h.1.2, noReads_apply]
  | .app _ a b, s, h | .eq _ a b, s, h => by
    simp only [LocExpr.noCalls, Bool.and_eq_true] at h
    simp only [LocExpr.hasRead, LocExpr.hasRead_of_noCalls a s h.1,
      LocExpr.hasRead_of_noCalls b s h.2]
  | .ite _ c a b, s, h => by
    simp only [LocExpr.noCalls, Bool.and_eq_true] at h
    simp only [LocExpr.hasRead, LocExpr.hasRead_of_noCalls c s h.1.1,
      LocExpr.hasRead_of_noCalls a s h.1.2, LocExpr.hasRead_of_noCalls b s h.2]
/-- `LocExpr.hasRead_of_noCalls` for the read of a location. -/
theorem Location.hasRead_of_noCalls {rd : ReadsOf} : ∀ (l : Location) (s : StateLabel),
    l.noCalls rd = true → l.hasRead s rd = l.hasRead s
  | .var _, .current, _ | .var _, .entry, _ | .var _, .custom _, _ => rfl
  | .field _ _, _, _ | .elem _ _, _, _ => rfl
  | .stateAt e t, _, h => LocExpr.hasRead_of_noCalls e t h
end

mutual
/-- An expression that reads no `StateName` with the read set `rd` reads none without one. -/
theorem LocExpr.hasRead_noReads_of {rd : ReadsOf} : ∀ {e : LocExpr} {s : StateLabel},
    e.hasRead s rd = false → e.hasRead s = false
  | .const _ _, _, _ | .bvar _ _, _, _ | .op _ _ _, _, _ => by simp [LocExpr.hasRead]
  | .read _ l _, _, h => Location.hasRead_noReads_of (l := l) h
  | .abs _ _ _ e, _, h => LocExpr.hasRead_noReads_of (e := e) h
  | .quant _ _ _ _ a b, _, h => by
    simp only [LocExpr.hasRead, Bool.or_eq_false_iff, noReads_apply, List.isEmpty_nil,
      Bool.not_true, and_true] at h ⊢
    exact ⟨LocExpr.hasRead_noReads_of h.1.1, LocExpr.hasRead_noReads_of h.2⟩
  | .app _ a b, _, h | .eq _ a b, _, h => by
    simp only [LocExpr.hasRead, Bool.or_eq_false_iff] at h ⊢
    exact ⟨LocExpr.hasRead_noReads_of h.1, LocExpr.hasRead_noReads_of h.2⟩
  | .ite _ c a b, _, h => by
    simp only [LocExpr.hasRead, Bool.or_eq_false_iff] at h ⊢
    exact ⟨⟨LocExpr.hasRead_noReads_of h.1.1, LocExpr.hasRead_noReads_of h.1.2⟩,
      LocExpr.hasRead_noReads_of h.2⟩
/-- `LocExpr.hasRead_noReads_of` for the read of a location. -/
theorem Location.hasRead_noReads_of {rd : ReadsOf} : ∀ {l : Location} {s : StateLabel},
    l.hasRead s rd = false → l.hasRead s = false
  | .var _, .current, _ | .var _, .entry, h | .var _, .custom _, h => by simp_all [Location.hasRead]
  | .field _ _, _, h | .elem _ _, _, h => by simp_all [Location.hasRead]
  | .stateAt e t, _, h => LocExpr.hasRead_noReads_of (e := e) (s := t) h
end

mutual
/-- An expression that reads no `StateName` with the read set `rd` calls no operator of `rd`. -/
theorem LocExpr.noCalls_of_not_hasRead {rd : ReadsOf} : ∀ {e : LocExpr} {s : StateLabel},
    e.hasRead s rd = false → e.noCalls rd = true
  | .const _ _, _, _ | .bvar _ _, _, _ => rfl
  | .op _ _ _, _, h => by simpa [LocExpr.hasRead, LocExpr.noCalls] using h
  | .read _ l _, _, h => Location.noCalls_of_not_hasRead (l := l) h
  | .abs _ _ _ e, _, h => LocExpr.noCalls_of_not_hasRead (e := e) h
  | .quant _ _ _ _ a b, _, h => by
    simp only [LocExpr.hasRead, Bool.or_eq_false_iff, Bool.not_eq_false'] at h
    simp only [LocExpr.noCalls, LocExpr.noCalls_of_not_hasRead h.1.1, h.1.2,
      LocExpr.noCalls_of_not_hasRead h.2, Bool.and_self]
  | .app _ a b, _, h | .eq _ a b, _, h => by
    simp only [LocExpr.hasRead, Bool.or_eq_false_iff] at h
    simp only [LocExpr.noCalls, LocExpr.noCalls_of_not_hasRead h.1,
      LocExpr.noCalls_of_not_hasRead h.2, Bool.and_self]
  | .ite _ c a b, _, h => by
    simp only [LocExpr.hasRead, Bool.or_eq_false_iff] at h
    simp only [LocExpr.noCalls, LocExpr.noCalls_of_not_hasRead h.1.1,
      LocExpr.noCalls_of_not_hasRead h.1.2, LocExpr.noCalls_of_not_hasRead h.2, Bool.and_self]
/-- `LocExpr.noCalls_of_not_hasRead` for the read of a location. -/
theorem Location.noCalls_of_not_hasRead {rd : ReadsOf} : ∀ {l : Location} {s : StateLabel},
    l.hasRead s rd = false → l.noCalls rd = true
  | .var _, _, _ => rfl
  | .field _ _, _, h | .elem _ _, _, h => by simp [Location.hasRead] at h
  | .stateAt e t, _, h => LocExpr.noCalls_of_not_hasRead (e := e) (s := t) h
end

/-- A name that a call reads through the read set `rd`: a variable of `rd` at a stamp. -/
@[expose] def ReadsOf.CallRead (rd : ReadsOf) (x : Core.CoreIdent) : Prop :=
  ∃ (n : ReadKey) (t : StateLabel), ∃ y ∈ rd n, x = t.ident y

mutual
/-- What the erasure of an expression reads with the read set `rd` is what it reads without one,
or a name that a call reads through `rd`. -/
theorem LocExpr.hfvs_rd_sub (rd : ReadsOf) : ∀ (e : LocExpr) (s : StateLabel)
    (x : Core.CoreIdent), x ∈ LocExpr.hfvs e s rd → x ∈ LocExpr.hfvs e s ∨ rd.CallRead x
  | .const _ _, _, _, h | .bvar _ _, _, _, h => by simp [LocExpr.hfvs] at h
  | .op _ o _, s, x, h => by
    simp only [LocExpr.hfvs, List.mem_map] at h
    obtain ⟨y, hy, rfl⟩ := h
    exact .inr ⟨.op o.name, s, y, hy, rfl⟩
  | .read _ l _, s, x, h => Location.hfvs_rd_sub rd l s x h
  | .abs _ _ _ e, s, x, h => LocExpr.hfvs_rd_sub rd e s x h
  | .quant _ _ _ ty a b, s, x, h => by
    simp only [LocExpr.hfvs, noReads_apply, List.map_nil, List.append_nil, List.mem_append] at h ⊢
    rcases h with (h | h) | h
    · exact (LocExpr.hfvs_rd_sub rd a s x h).imp_left .inl
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
      exact .inr ⟨.binder ty, s, y, hy, rfl⟩
    · exact (LocExpr.hfvs_rd_sub rd b s x h).imp_left .inr
  | .app _ a b, s, x, h | .eq _ a b, s, x, h => by
    simp only [LocExpr.hfvs, List.mem_append] at h ⊢
    rcases h with h | h
    · exact (LocExpr.hfvs_rd_sub rd a s x h).imp_left .inl
    · exact (LocExpr.hfvs_rd_sub rd b s x h).imp_left .inr
  | .ite _ c a b, s, x, h => by
    simp only [LocExpr.hfvs, List.mem_append] at h ⊢
    rcases h with (h | h) | h
    · exact (LocExpr.hfvs_rd_sub rd c s x h).imp_left (.inl ∘ .inl)
    · exact (LocExpr.hfvs_rd_sub rd a s x h).imp_left (.inl ∘ .inr)
    · exact (LocExpr.hfvs_rd_sub rd b s x h).imp_left .inr
/-- `LocExpr.hfvs_rd_sub` for the read of a location. -/
theorem Location.hfvs_rd_sub (rd : ReadsOf) : ∀ (l : Location) (s : StateLabel)
    (x : Core.CoreIdent), x ∈ Location.hfvs l s rd → x ∈ Location.hfvs l s ∨ rd.CallRead x
  | .var _, _, _, h => .inl h
  | .field r _, s, x, h => by
    simp only [Location.hfvs, List.mem_cons] at h ⊢
    rcases h with h | h
    · exact .inl (.inl h)
    · exact (LocExpr.hfvs_rd_sub rd r s x h).imp_left .inr
  | .elem a i, s, x, h => by
    simp only [Location.hfvs, List.mem_cons, List.mem_append] at h ⊢
    rcases h with h | h | h
    · exact .inl (.inl h)
    · exact (LocExpr.hfvs_rd_sub rd a s x h).imp_left (.inr ∘ .inl)
    · exact (LocExpr.hfvs_rd_sub rd i s x h).imp_left (.inr ∘ .inr)
  | .stateAt e t, _, x, h => LocExpr.hfvs_rd_sub rd e t x h
end

mutual
/-- What the erasure of an expression without a time binder reads with the read set `rd` is what
it reads without one, or a variable of `rd`, at the current state. -/
theorem LocExpr.hfvs_rd_sub_pure (rd : ReadsOf) : ∀ (e : LocExpr) (x : Core.CoreIdent),
    e.timePure = true → x ∈ LocExpr.hfvs e .current rd → x ∈ LocExpr.hfvs e ∨ ∃ n, x ∈ rd n
  | .const _ _, _, _, h | .bvar _ _, _, _, h => by simp [LocExpr.hfvs] at h
  | .op _ o _, x, _, h => by
    simp only [LocExpr.hfvs, List.mem_map, StateLabel.ident_current] at h
    obtain ⟨y, hy, rfl⟩ := h
    exact .inr ⟨.op o.name, hy⟩
  | .read _ l _, x, ho, h => Location.hfvs_rd_sub_pure rd l x ho h
  | .abs _ _ _ e, x, ho, h => LocExpr.hfvs_rd_sub_pure rd e x ho h
  | .quant _ _ _ ty a b, x, ho, h => by
    simp only [LocExpr.timePure, Bool.and_eq_true] at ho
    simp only [LocExpr.hfvs, noReads_apply, List.map_nil, List.append_nil, List.mem_append] at h ⊢
    rcases h with (h | h) | h
    · exact (LocExpr.hfvs_rd_sub_pure rd a x ho.1 h).imp_left .inl
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
      exact .inr ⟨.binder ty, hy⟩
    · exact (LocExpr.hfvs_rd_sub_pure rd b x ho.2 h).imp_left .inr
  | .app _ a b, x, ho, h | .eq _ a b, x, ho, h => by
    simp only [LocExpr.timePure, Bool.and_eq_true] at ho
    simp only [LocExpr.hfvs, List.mem_append] at h ⊢
    rcases h with h | h
    · exact (LocExpr.hfvs_rd_sub_pure rd a x ho.1 h).imp_left .inl
    · exact (LocExpr.hfvs_rd_sub_pure rd b x ho.2 h).imp_left .inr
  | .ite _ c a b, x, ho, h => by
    simp only [LocExpr.timePure, Bool.and_eq_true] at ho
    simp only [LocExpr.hfvs, List.mem_append] at h ⊢
    rcases h with (h | h) | h
    · exact (LocExpr.hfvs_rd_sub_pure rd c x ho.1.1 h).imp_left (.inl ∘ .inl)
    · exact (LocExpr.hfvs_rd_sub_pure rd a x ho.1.2 h).imp_left (.inl ∘ .inr)
    · exact (LocExpr.hfvs_rd_sub_pure rd b x ho.2 h).imp_left .inr
/-- `LocExpr.hfvs_rd_sub_pure` for the read of a location. -/
theorem Location.hfvs_rd_sub_pure (rd : ReadsOf) : ∀ (l : Location) (x : Core.CoreIdent),
    l.timePure = true → x ∈ Location.hfvs l .current rd → x ∈ Location.hfvs l ∨ ∃ n, x ∈ rd n
  | .var _, _, _, h => .inl h
  | .field r _, x, ho, h => by
    simp only [Location.timePure] at ho
    simp only [Location.hfvs, List.mem_cons] at h ⊢
    rcases h with h | h
    · exact .inl (.inl h)
    · exact (LocExpr.hfvs_rd_sub_pure rd r x ho h).imp_left .inr
  | .elem a i, x, ho, h => by
    simp only [Location.timePure, Bool.and_eq_true] at ho
    simp only [Location.hfvs, List.mem_cons, List.mem_append] at h ⊢
    rcases h with h | h | h
    · exact .inl (.inl h)
    · exact (LocExpr.hfvs_rd_sub_pure rd a x ho.1 h).imp_left (.inr ∘ .inl)
    · exact (LocExpr.hfvs_rd_sub_pure rd i x ho.2 h).imp_left (.inr ∘ .inr)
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
  | .quant _ _ _ _ a b, s, x, h => by
    simp only [LocExpr.hfvs, noReads_apply, List.map_nil, List.append_nil, List.mem_append] at h
    rcases h with h | h
    · exact (LocExpr.hfvs_sub_or_old a s x h).imp_left fun h' => by simp [LocExpr.fvs, h']
    · exact (LocExpr.hfvs_sub_or_old b s x h).imp_left fun h' => by simp [LocExpr.fvs, h']
  | .app _ a b, s, x, h | .eq _ a b, s, x, h => by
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
theorem LocExpr.hfvs_stamp {rd : ReadsOf} (hrd : ∀ n, ∀ y ∈ rd n, y = heapIdent) :
    ∀ (e : LocExpr) (s : StateLabel) (x : Core.CoreIdent),
    x ∈ LocExpr.hfvs e s rd → e.noCustomStamp = true →
    ∃ t y, x = t.ident y ∧ (y ∈ LocExpr.fvs e ∨ y = heapIdent) ∧
      (t = s ∨ t = .entry ∨ t = .current)
  | .const _ _, _, x, h, _ | .bvar _ _, _, x, h, _ => by simp [LocExpr.hfvs] at h
  | .op _ _ _, s, x, h, _ => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (by simpa [LocExpr.hfvs] using h)
    exact ⟨s, y, rfl, .inr (hrd _ y hy), .inl rfl⟩
  | .read m l ty, s, x, h, hc =>
    Location.hfvs_stamp hrd m ty l s x (by simpa [LocExpr.hfvs] using h)
      (by simpa [LocExpr.noCustomStamp] using hc)
  | .abs _ _ _ e, s, x, h, hc => by
    obtain ⟨t, y, h1, h2, h3⟩ := LocExpr.hfvs_stamp hrd e s x (by simpa [LocExpr.hfvs] using h)
      (by simpa [LocExpr.noCustomStamp] using hc)
    exact ⟨t, y, h1, by simpa [LocExpr.fvs] using h2, h3⟩
  | .quant _ _ _ _ a b, s, x, h, hc => by
    simp only [LocExpr.hfvs, List.mem_append] at h
    simp only [LocExpr.noCustomStamp, Bool.and_eq_true] at hc
    rcases h with (h | h) | h
    · obtain ⟨t, y, h1, h2, h3⟩ := LocExpr.hfvs_stamp hrd a s x h hc.1
      exact ⟨t, y, h1, by rcases h2 with h2 | h2 <;> simp [LocExpr.fvs, h2], h3⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
      exact ⟨s, y, rfl, .inr (hrd _ y hy), .inl rfl⟩
    · obtain ⟨t, y, h1, h2, h3⟩ := LocExpr.hfvs_stamp hrd b s x h hc.2
      exact ⟨t, y, h1, by rcases h2 with h2 | h2 <;> simp [LocExpr.fvs, h2], h3⟩
  | .app _ a b, s, x, h, hc | .eq _ a b, s, x, h, hc => by
    simp only [LocExpr.hfvs, List.mem_append] at h
    simp only [LocExpr.noCustomStamp, Bool.and_eq_true] at hc
    rcases h with h | h
    · obtain ⟨t, y, h1, h2, h3⟩ := LocExpr.hfvs_stamp hrd a s x h hc.1
      exact ⟨t, y, h1, by rcases h2 with h2 | h2 <;> simp [LocExpr.fvs, h2], h3⟩
    · obtain ⟨t, y, h1, h2, h3⟩ := LocExpr.hfvs_stamp hrd b s x h hc.2
      exact ⟨t, y, h1, by rcases h2 with h2 | h2 <;> simp [LocExpr.fvs, h2], h3⟩
  | .ite _ c a b, s, x, h, hc => by
    simp only [LocExpr.hfvs, List.mem_append] at h
    simp only [LocExpr.noCustomStamp, Bool.and_eq_true] at hc
    rcases h with (h | h) | h
    · obtain ⟨t, y, h1, h2, h3⟩ := LocExpr.hfvs_stamp hrd c s x h hc.1.1
      exact ⟨t, y, h1, by rcases h2 with h2 | h2 <;> simp [LocExpr.fvs, h2], h3⟩
    · obtain ⟨t, y, h1, h2, h3⟩ := LocExpr.hfvs_stamp hrd a s x h hc.1.2
      exact ⟨t, y, h1, by rcases h2 with h2 | h2 <;> simp [LocExpr.fvs, h2], h3⟩
    · obtain ⟨t, y, h1, h2, h3⟩ := LocExpr.hfvs_stamp hrd b s x h hc.2
      exact ⟨t, y, h1, by rcases h2 with h2 | h2 <;> simp [LocExpr.fvs, h2], h3⟩
/-- A name that the erasure of the read of a location without a snapshot label reads at the
ambient stamp `s` is the name of a variable the read reads, or of the heap, at `s`, at `entry` or
at `current`. -/
theorem Location.hfvs_stamp {rd : ReadsOf} (hrd : ∀ n, ∀ y ∈ rd n, y = heapIdent)
    (m : Core.ExpressionMetadata) (ty : Option Lambda.LMonoTy) :
    ∀ (l : Location) (s : StateLabel) (x : Core.CoreIdent), x ∈ Location.hfvs l s rd →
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
    · obtain ⟨t, y, h1, h2, h3⟩ := LocExpr.hfvs_stamp hrd r s x h hc
      exact ⟨t, y, h1, by rcases h2 with h2 | h2 <;> simp [LocExpr.fvs, h2], h3⟩
  | .elem a i, s, x, h, hc => by
    simp only [Location.hfvs, List.mem_cons, List.mem_append] at h
    simp only [Location.noCustomStamp, Bool.and_eq_true] at hc
    rcases h with rfl | h | h
    · exact ⟨s, heapIdent, rfl, .inr rfl, .inl rfl⟩
    · obtain ⟨t, y, h1, h2, h3⟩ := LocExpr.hfvs_stamp hrd a s x h hc.1
      exact ⟨t, y, h1, by rcases h2 with h2 | h2 <;> simp [LocExpr.fvs, h2], h3⟩
    · obtain ⟨t, y, h1, h2, h3⟩ := LocExpr.hfvs_stamp hrd i s x h hc.2
      exact ⟨t, y, h1, by rcases h2 with h2 | h2 <;> simp [LocExpr.fvs, h2], h3⟩
  | .stateAt e t, s, x, h, hc => by
    simp only [Location.hfvs] at h
    have ht : ∀ l, t ≠ .custom l := by rintro l rfl; simp [Location.noCustomStamp] at hc
    have he : LocExpr.noCustomStamp e = true := by cases t <;> simp_all [Location.noCustomStamp]
    obtain ⟨t', y, h1, h2, h3⟩ := LocExpr.hfvs_stamp hrd e t x h he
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
    simp only [LocExpr.hfvs, noReads_apply, List.map_nil, List.append_nil, List.mem_append]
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
