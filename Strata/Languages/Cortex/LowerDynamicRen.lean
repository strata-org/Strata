/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.LowerDynamicProps
import all Strata.Languages.Cortex.Module
import all Strata.Languages.Cortex.Semantics
import all Strata.DL.Lambda.Denote.LExprDenoteTyRename
import all Strata.DL.Lambda.DenoteEval.LExprDenoteEval
import all Strata.DL.Lambda.LTy
import all Strata.DL.Lambda.Denote.LExprDenote
import all Strata.Util.HList
import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalCall
import all Strata.Languages.Cortex.LowerDynamic
import all Strata.Languages.Cortex.LowerDynamicProps
import all Init.Data.String.TakeDrop
import Init.Data.String.Lemmas.Pattern.TakeDrop.String
import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalProps
import Strata.Languages.Cortex.HeapExplicit.HeapExplicitProps

/-! # The Cortex relation under a signature renaming

`LowerDynamic`'s output reads the sort `$Box` where its input reads `$Dynamic`. The output runs
under a factory whose interpretation is the input's pulled back along the renaming (`FacRen`),
in stores that hold, value by value, the input's values with their sorts renamed back
(`StoreRen`). This file proves that the heap API's operations and the predicates the relation
reads of values agree across such factories and stores.

## Key definitions

- `CtorRen`, `FacRen`, `StoreRen`, `BindsRen`: constructors, factories, stores and bindings
  related by a signature renaming.

## Key theorems

- `eval_ren`: evaluation commutes with the renaming.
- `apiEval_ren`, `apiHolds_ren`, `apiFails_ren`: the heap API's terms agree.
- `isOfTy_ren`, `safeRef_ren`: the predicates on values agree.
- `constrOf_left`, `constrOf_right`: constructor applications correspond.
-/

namespace Cortex.LowerDynamic

open Imperative Lambda Cortex.Sem

public section

/-! ## Related factories, values and stores -/

/-- The constructor `c` is one that the renaming of `a` to `b` relates: the type variables of its
inputs occur in its output, and it is one of three kinds. A box constructor `$Box$t : t → a`, which
`on` reads as `$toDynamic` and whose input type `t` mentions neither `a` nor `b`; a constant of `a`
that `on` reads as itself, such as the `$NoBox` that `LowerDynamic` declares when it boxes no
type; or a constructor that `on` reads as itself, whose output is no type variable and whose types
mention neither `a` nor `b`. -/
@[expose] def CtorRen (a b : String) (on : String → String) (c : LFunc Core.CoreLParams) : Prop :=
  (∀ t ∈ c.inputs.values, ∀ x ∈ t.freeVars, x ∈ c.output.freeVars) ∧
    (("$Box$".isPrefixOf c.name.name = true ∧ on c.name.name = toDynamicOp ∧
        c.output = .tcons a [] ∧
        ∃ t, c.inputs.values = [t] ∧ t.hasCon a = false ∧ t.hasCon b = false) ∨
      (on c.name.name = c.name.name ∧ c.output = .tcons a [] ∧ c.inputs.values = []) ∨
      (on c.name.name = c.name.name ∧ (∀ x, c.output ≠ .ftvar x) ∧ c.output.hasCon a = false ∧
        c.output.hasCon b = false ∧ ∀ t ∈ c.inputs.values, t.hasCon a = false ∧ t.hasCon b = false))

/-- The factory `f'` is `f` pulled back along the signature renaming that reads `a` as `b` and
each operator `n` as `on n`: its interpretation is pulled back (`ModelRen`), it has the same
functions, every constructor is one the renaming relates (`CtorRen`), and every ground type has a
value safe in every heap (`SafeValues`). -/
structure FacRen (a b : String) (on : String → String) (f f' : Fac) : Prop where
  /-- The interpretation is pulled back. -/
  model : ModelRen a b on f f'
  /-- The functions are the same. -/
  funcs : f'.factory = f.factory
  /-- Every constructor of the factory is one the renaming relates. -/
  ctors : ∀ c ∈ f.factory.toArray, c.isConstr = true → CtorRen a b on c
  /-- Every ground type has a value safe in every heap. -/
  safe : SafeValues f

/-- The store `σ'` holds, at each name, a value related by the renaming to the one `σ` holds
(`ValRen`), and holds none where `σ` holds none. -/
@[expose] def StoreRen (a b : String) (f : Fac) (σ σ' : Store) : Prop :=
  ∀ x, Option.Rel (ValRen a b f.model.tcInterp) (σ x) (σ' x)

/-- The bindings `bs'` bind the names of `bs`, in order, to related values. -/
@[expose] def BindsRen (a b : String) (f : Fac) (bs bs' : List (String × SemValue)) : Prop :=
  List.Rel₂ (fun p q => q.1 = p.1 ∧ ValRen a b f.model.tcInterp p.2 q.2) bs bs'

variable {a b : String} {on : String → String}

/-- **Evaluation commutes with the renaming**: an expression of the output that mentions no `b`
evaluates under the pulled-back factory to a value related to the one its renaming has under the
original factory, or both have no value. -/
theorem eval_ren (hab : a ∉ reservedSortNames ∧ b ∉ reservedSortNames) {f f' : Fac}
    (hf : FacRen a b on f f') {σ σ' : Store} (hσ : StoreRen a b f σ σ') {e : CExpr}
    (he : e.hasCon b = false) :
    Option.Rel (ValRen a b f.model.tcInterp) (Core.Expression.eval f σ (e.renSig a b on))
      (Core.Expression.eval f' σ' e) :=
  denoteEval_renSig hab on hf.model hσ he

/-- Evaluation ignores metadata, so a signature map evaluates as the renaming. -/
theorem eval_sigExpr (f : Fac) (σ : Store) (e : CExpr) :
    Core.Expression.eval f σ (sigCExpr a b on e) = Core.Expression.eval f σ (e.renSig a b on) :=
  LExpr.denoteEval_replaceMetadata f σ _ _

/-- Related bindings give related stores. -/
theorem BindsRen.store {f : Fac} {bs bs' : List (String × SemValue)} (h : BindsRen a b f bs bs') :
    StoreRen a b f (bindStore bs) (bindStore bs') := by
  intro x
  show Option.Rel _ (bs.lookup x.name) (bs'.lookup x.name)
  induction h with
  | nil => exact .none
  | @cons p q _ _ hq _ ih =>
    obtain ⟨n, v⟩ := p
    obtain ⟨n', v'⟩ := q
    obtain ⟨rfl, hv⟩ := hq
    simp only [List.lookup_cons]
    split
    · exact .some hv
    · exact ih

/-- One binding of related values. -/
theorem BindsRen.one {f : Fac} (n : String) {v v' : SemValue}
    (hv : ValRen a b f.model.tcInterp v v') : BindsRen a b f [(n, v)] [(n, v')] :=
  .cons ⟨rfl, hv⟩ .nil

/-- Two bindings of related values. -/
theorem BindsRen.two {f : Fac} (n m : String) {v v' w w' : SemValue}
    (hv : ValRen a b f.model.tcInterp v v') (hw : ValRen a b f.model.tcInterp w w') :
    BindsRen a b f [(n, v), (m, w)] [(n, v'), (m, w')] :=
  .cons ⟨rfl, hv⟩ (.cons ⟨rfl, hw⟩ .nil)

/-- Three bindings of related values. -/
theorem BindsRen.three {f : Fac} (n m k : String) {v v' w w' u u' : SemValue}
    (hv : ValRen a b f.model.tcInterp v v') (hw : ValRen a b f.model.tcInterp w w')
    (hu : ValRen a b f.model.tcInterp u u') :
    BindsRen a b f [(n, v), (m, w), (k, u)] [(n, v'), (m, w'), (k, u')] :=
  .cons ⟨rfl, hv⟩ (.cons ⟨rfl, hw⟩ (.cons ⟨rfl, hu⟩ .nil))

/-- A value related to a Boolean is that Boolean. -/

theorem valRen_ofBool_iff (ha : a ∉ reservedSortNames) (hb : b ∉ reservedSortNames)
    {tc : TyConstrInterp} {v v' : SemValue} (h : ValRen a b tc v v') (x : Bool) :
    v = SemValue.ofBool tc x ↔ v' = SemValue.ofBool (pullTc a b tc) x := by
  obtain ⟨tc₁, s₁, x₁⟩ := v
  obtain ⟨tc₂, s₂, x₂⟩ := v'
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  simp only at h1 h2 h3 h4 h5
  subst h1 h2 h4
  have hs : s₂.renCon a b = .bool ↔ s₂ = .bool := by
    have hna : "bool" ≠ a := fun h => ha (h ▸ by decide)
    have hnb : "bool" ≠ b := fun h => hb (h ▸ by decide)
    refine ⟨fun h => ?_, fun h => ?_⟩
    · cases s₂ with
      | bitvec n => cases h
      | tcons n args =>
        simp only [LSort.renCon, LSort.tcons.injEq, LSort.renCon.map_eq, List.map_eq_nil_iff] at h
        obtain ⟨h1, rfl⟩ := h
        by_cases hn : n = a
        · simp only [hn, and_self, ↓reduceIte] at h1
          exact absurd h1.symm hnb
        · simp only [hn, and_false, ↓reduceIte] at h1
          exact congrArg (LSort.tcons · []) h1
    · subst h
      simp [LSort.renCon, LSort.renCon.map, hna]
  simp only [SemValue.ofBool]
  constructor
  · intro h
    obtain ⟨-, hs₁, hx⟩ := SemValue.mk.inj h
    obtain rfl := hs.1 hs₁
    congr 1
    exact eq_of_heq (h5.symm.trans hx)
  · intro h
    obtain ⟨-, rfl, hx⟩ := SemValue.mk.inj h
    revert x₁
    rw [hs.2 rfl]
    intro x₁ h5
    congr 1
    exact eq_of_heq (h5.trans hx)

/-- Two options of related values are both a Boolean `x`, or neither is. -/
theorem rel_ofBool_iff (ha : a ∉ reservedSortNames) (hb : b ∉ reservedSortNames)
    {tc : TyConstrInterp} {o o' : Option SemValue} (h : Option.Rel (ValRen a b tc) o o')
    (x : Bool) :
    o = some (SemValue.ofBool tc x) ↔ o' = some (SemValue.ofBool (pullTc a b tc) x) := by
  cases h with
  | none => simp
  | some hv => simp only [Option.some.injEq]; exact valRen_ofBool_iff ha hb hv x

/-! ## The heap API's terms -/

/-- The renaming of an operator applied to arguments. -/
theorem renSig_mkApp (f : CExpr) (es : List CExpr) :
    (LExpr.mkApp Core.coreLoc f es).renSig a b on =
      LExpr.mkApp Core.coreLoc (f.renSig a b on) (es.map (·.renSig a b on)) := by
  induction es generalizing f with
  | nil => rfl
  | cons x xs ih => simp only [LExpr.mkApp, List.map_cons, ih]; rfl

/-- The renaming of an API call renames its operator and its types and its arguments. -/
theorem renSig_apiCall (n : String) (args : List LMonoTy) (res : LMonoTy) (es : List CExpr) :
    (apiCall n args res es).renSig a b on =
      apiCall (on n) (args.map (·.renCon a b)) (res.renCon a b) (es.map (·.renSig a b on)) := by
  have h : (args.foldr LMonoTy.arrow res).renCon a b =
      (args.map (·.renCon a b)).foldr LMonoTy.arrow (res.renCon a b) := by
    induction args with
    | nil => rfl
    | cons t ts ih => simp [LMonoTy.renCon_arrow, ih]
  simp only [apiCall, renSig_mkApp]
  simp [LExpr.renSig, h]

/-- An API call mentions `b` only in its types or its arguments. -/
theorem hasCon_apiCall (n : String) (args : List LMonoTy) (res : LMonoTy) (es : List CExpr)
    (ht : (args.foldr LMonoTy.arrow res).hasCon b = false) (he : ∀ e ∈ es, e.hasCon b = false) :
    (apiCall n args res es).hasCon b = false := by
  simp only [apiCall]
  suffices hs : ∀ f : CExpr, f.hasCon b = false →
      (LExpr.mkApp Core.coreLoc f es).hasCon b = false by
    exact hs _ (by simp [LExpr.hasCon, ht])
  induction es with
  | nil => exact fun _ h => h
  | cons x xs ih =>
    intro f hf
    exact ih (fun e h => he e (.tail _ h)) _ (by simp [LExpr.hasCon, hf, he x (.head _)])

/-- **The heap API's terms evaluate to related values**, or both have no value, under related
factories and bindings. -/
theorem apiEval_ren (hab : a ∉ reservedSortNames ∧ b ∉ reservedSortNames) {f f' : Fac}
    (hf : FacRen a b on f f') {bs bs' : List (String × SemValue)} (hbs : BindsRen a b f bs bs')
    {e : CExpr} (he : e.hasCon b = false) :
    Option.Rel (ValRen a b f.model.tcInterp) (apiEval f bs (e.renSig a b on)) (apiEval f' bs' e) :=
  eval_ren hab hf hbs.store he

/-- The heap API's term holds under related factories and bindings exactly when its renaming
holds under the original ones. -/
theorem apiHolds_ren (hab : a ∉ reservedSortNames ∧ b ∉ reservedSortNames) {f f' : Fac}
    (hf : FacRen a b on f f') {bs bs' : List (String × SemValue)} (hbs : BindsRen a b f bs bs')
    {e : CExpr} (he : e.hasCon b = false) :
    apiHolds f bs (e.renSig a b on) ↔ apiHolds f' bs' e := by
  show _ = some (SemValue.ofBool _ true) ↔ _ = some (SemValue.ofBool _ true)
  rw [hf.model.tc]
  exact rel_ofBool_iff hab.1 hab.2 (apiEval_ren hab hf hbs he) true

/-- The heap API's term fails under related factories and bindings exactly when its renaming
fails under the original ones. -/
theorem apiFails_ren (hab : a ∉ reservedSortNames ∧ b ∉ reservedSortNames) {f f' : Fac}
    (hf : FacRen a b on f f') {bs bs' : List (String × SemValue)} (hbs : BindsRen a b f bs bs')
    {e : CExpr} (he : e.hasCon b = false) :
    apiFails f bs (e.renSig a b on) ↔ apiFails f' bs' e := by
  show _ = some (SemValue.ofBool _ false) ↔ _ = some (SemValue.ofBool _ false)
  rw [hf.model.tc]
  exact rel_ofBool_iff hab.1 hab.2 (apiEval_ren hab hf hbs he) false

/-- A value is of a type exactly when a related value is of the type renamed back. -/
theorem isOfTy_ren {f f' : Fac} (hf : FacRen a b on f f') {v v' : SemValue}
    (hv : ValRen a b f.model.tcInterp v v') {t : LMonoTy} (ht : t.hasCon b = false) :
    IsOfTy f v (t.renCon a b) ↔ IsOfTy f' v' t := by
  simp only [IsOfTy, HasVal.valueOfTy, LTy.toMonoType?, Option.some.injEq, hv.tc_eq, hv.tc_eq',
    hf.model.tc, true_and, hv.sort, LSort.toMonoTy_renCon]
  exact ⟨LMonoTy.renCon_inj ht hv.hasCon, fun h => h ▸ rfl⟩

/-- The renaming of a type constructor without arguments other than `a` keeps it. -/
theorem renCon_tcon {n : String} (h : n ≠ a) : (LMonoTy.tcons n []).renCon a b = .tcons n [] := by
  simp [LMonoTy.renCon_tcons, h]

/-! ## The renaming of `$Box` to `$Dynamic` -/

/-- Neither `$Box` nor `$Dynamic` is a reserved sort name. -/
theorem box_reserved : boxTy ∉ reservedSortNames ∧ dynamicTy ∉ reservedSortNames := by
  simp [reservedSortNames, boxTy, dynamicTy]

/-- A name that starts neither with `$Box`, nor with `Array$Tag$`, nor with `Array$elems$` reads
back as itself. -/
theorem boxOp_eq_self {n : String} (h : n.toList.take 4 ≠ "$Box".toList)
    (h' : n.toList.take 10 ≠ "Array$Tag$".toList)
    (h'' : n.toList.take 12 ≠ "Array$elems$".toList) : boxOp n = n := by
  have hp : ∀ p : String, (∀ t : List Char, (p.toList ++ t).take 4 = "$Box".toList) →
      p.isPrefixOf n = false := by
    intro p hp
    unfold String.isPrefixOf
    rw [Bool.eq_false_iff]
    intro hs
    rw [String.startsWith_string_iff] at hs
    obtain ⟨t, ht⟩ := hs
    apply h
    rw [← ht]
    exact hp t
  simp [boxOp, hp "$Box$" (fun t => by simp), hp "$Box.." (fun t => by simp), not_arrayTagName h',
    not_elemsName h'']

/-- Two lists that continue with `c` after prefixes without `c` have equal prefixes and equal
continuations. -/
private theorem append_cons_inj {c : Char} : ∀ {l₁ l₂ r₁ r₂ : List Char}, c ∉ l₁ → c ∉ l₂ →
    l₁ ++ c :: r₁ = l₂ ++ c :: r₂ → l₁ = l₂ ∧ r₁ = r₂
  | [], [], _, _, _, _, h => ⟨rfl, (List.cons.inj h).2⟩
  | [], _ :: _, _, _, _, h₂, h => by simp_all
  | _ :: _, [], _, _, h₁, _, h => by simp_all
  | _ :: _, _ :: _, _, _, h₁, h₂, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨h1, h2⟩ := append_cons_inj (List.not_mem_of_not_mem_cons h₁)
      (List.not_mem_of_not_mem_cons h₂) h
    exact ⟨congrArg _ h1, h2⟩

/-- A prefix of `n$heap`, for a name `n` without `$`, is no name `p$c…` with `p` without `$` and
`c` other than `h`. -/
private theorem take_heap_ne {n p q : List Char} {c : Char} (k : Nat) (hn : '$' ∉ n)
    (hp : '$' ∉ p) (hc : c ≠ 'h') : (n ++ "$heap".toList).take k ≠ p ++ '$' :: c :: q := by
  intro h
  have h2 := List.take_append_drop k (n ++ "$heap".toList)
  rw [h, show "$heap".toList = '$' :: "heap".toList from rfl, List.append_assoc,
    List.cons_append] at h2
  obtain ⟨-, h3⟩ := append_cons_inj hp hn h2
  exact hc (List.cons.inj (h3.trans rfl)).1

/-- The renaming keeps a name without `$`. -/
theorem boxOp_eq_self_of_not_mem {n : String} (hn : '$' ∉ n.toList) : boxOp n = n :=
  boxOp_eq_self (fun h => hn (List.mem_of_mem_take (i := 4) (a := '$') (by rw [h]; decide)))
    (fun h => hn (List.mem_of_mem_take (i := 10) (a := '$') (by rw [h]; decide)))
    (fun h => hn (List.mem_of_mem_take (i := 12) (a := '$') (by rw [h]; decide)))

/-- The renaming keeps the name `n$heap` of the Core function of a state-reading function whose
name `n` has no `$`. -/
theorem boxOp_append_heap {n : String} (hn : '$' ∉ n.toList) :
    boxOp (n ++ "$heap") = n ++ "$heap" := by
  refine boxOp_eq_self ?_ ?_ ?_ <;> rw [String.toList_append]
  · exact take_heap_ne (p := []) (q := "ox".toList) 4 hn (by simp) (by decide)
  · exact take_heap_ne (p := "Array".toList) (q := "ag$".toList) 10 hn (by decide) (by decide)
  · exact take_heap_ne (p := "Array".toList) (q := "lems$".toList) 12 hn (by decide)
      (by decide)

/-- The renaming of a name is the name itself or a name with `$`. -/
theorem boxOp_mem_or (n : String) : '$' ∈ (boxOp n).toList ∨ boxOp n = n := by
  unfold boxOp
  split
  · exact .inl (by simp [toDynamicOp])
  split
  · exact .inl (by simp [fromDynamicOp])
  split
  · exact .inl (by simp [arrayTagName, String.toList_append])
  split
  · exact .inl (by simp [elemsName, String.toList_append])
  exact .inr rfl

/-- The renaming keeps the state-reading functions of a context whose state-reading functions have
names without `$` (`SfOpsKept`). -/
theorem sfOpsKept_boxOp {Γ : UnorderedProgram}
    (h : ∀ f ∈ Γ.stateFunctions, '$' ∉ f.name.toList) : SfOpsKept boxOp Γ := by
  have hf : ∀ {n f}, Γ.findStateFunc? n = some f → '$' ∉ n.toList := fun {n f} hf => by
    have he : f.name = n := by simpa using List.find?_some hf
    exact he ▸ h _ (List.mem_of_find?_eq_some hf)
  refine ⟨fun n => ?_, fun f hf' => boxOp_append_heap (h f hf')⟩
  rcases boxOp_mem_or n with hd | he
  · cases h1 : Γ.findStateFunc? (boxOp n) with
    | some f => exact absurd hd (hf h1)
    | none =>
      cases h2 : Γ.findStateFunc? n with
      | none => rfl
      | some f => exact absurd (boxOp_eq_self_of_not_mem (hf h2) ▸ hd) (hf h2)
  · rw [he]

/-- The renaming keeps the sort of references. -/
theorem renCon_refTy : refTy.renCon boxTy dynamicTy = refTy := by
  simp [refTy, LMonoTy.renCon_tcons, boxTy]

/-- The renaming keeps the sort of objects. -/
theorem renCon_compositeTy : compositeTy.renCon boxTy dynamicTy = compositeTy := by
  simp [compositeTy, LMonoTy.renCon_tcons, boxTy]

/-- The renaming keeps the sort of heaps. -/
theorem renCon_heapTy : heapTy.renCon boxTy dynamicTy = heapTy := by
  simp [heapTy, LMonoTy.renCon_tcons, boxTy]

/-- The renaming of the sort `Map int t` of the elements of an array. -/
theorem renCon_elemMapTy :
    (elemMapTy t).renCon boxTy dynamicTy = elemMapTy (t.renCon boxTy dynamicTy) := by
  simp [elemMapTy, LMonoTy.renCon_tcons, boxTy, LMonoTy.int]

/-- The renaming keeps the sort of tags. -/
theorem renCon_tagTy : tagTy.renCon boxTy dynamicTy = tagTy := by
  simp [tagTy, LMonoTy.renCon_tcons, boxTy]

/-- The renaming keeps the sort of field identities. -/
theorem renCon_fieldIdTy : fieldIdTy.renCon boxTy dynamicTy = fieldIdTy := by
  simp [fieldIdTy, LMonoTy.renCon_tcons, boxTy]

/-- The renaming keeps the sort of location sets. -/
theorem renCon_locsTy : locsTy.renCon boxTy dynamicTy = locsTy := by
  simp [locsTy, LMonoTy.renCon_tcons, boxTy]

/-- The renaming keeps the integers. -/
theorem renCon_intTy : LMonoTy.int.renCon boxTy dynamicTy = .int := by
  simp [LMonoTy.int, LMonoTy.renCon_tcons, boxTy]

/-- The renaming keeps the Booleans. -/
theorem renCon_boolTy : LMonoTy.bool.renCon boxTy dynamicTy = .bool :=
  LMonoTy.renCon_bool box_reserved.1

/-- The renaming of the sort of fields of a type is the sort of fields of the renamed type. -/
theorem renCon_fieldTy (t : LMonoTy) :
    (fieldTy t).renCon boxTy dynamicTy = fieldTy (t.renCon boxTy dynamicTy) := by
  simp [fieldTy, LMonoTy.renCon_tcons]

/-- The renaming keeps a variable without annotation. -/
theorem renSig_apiVar (n : String) : (apiVar n).renSig a b on = apiVar n := by
  simp [apiVar, LExpr.renSig]

attribute [local simp] renCon_refTy renCon_compositeTy renCon_heapTy renCon_tagTy renCon_fieldIdTy renCon_locsTy
  renCon_boolTy renCon_fieldTy renSig_apiVar renSig_apiCall renCon_intTy

/-- The renaming keeps `Null`. -/
theorem renSig_nullRef : (nullRef : CExpr).renSig boxTy dynamicTy boxOp = nullRef := by
  simp (disch := decide) [nullRef, LExpr.renSig, boxOp_eq_self]

/-- The renaming keeps `Locs.none()`. -/
theorem renSig_locsNoneT : (locsNoneT : CExpr).renSig boxTy dynamicTy boxOp = locsNoneT := by
  simp (disch := decide) [locsNoneT, LExpr.renSig, boxOp_eq_self]

variable (x y z w : CExpr) (t : LMonoTy)

/-- The renaming of `Composite.tag(x)`. -/
theorem renSig_tagOfT : (tagOfT x).renSig boxTy dynamicTy boxOp =
    tagOfT (x.renSig boxTy dynamicTy boxOp) := by
  simp (disch := decide) [tagOfT, boxOp_eq_self]

/-- The renaming of `Heap.allocated(x, y)`. -/
theorem renSig_allocatedT : (allocatedT x y).renSig boxTy dynamicTy boxOp =
    allocatedT (x.renSig boxTy dynamicTy boxOp) (y.renSig boxTy dynamicTy boxOp) := by
  simp (disch := decide) [allocatedT, boxOp_eq_self]

/-- The renaming of `Heap.grows(x, y)`. -/
theorem renSig_growsT : (growsT x y).renSig boxTy dynamicTy boxOp =
    growsT (x.renSig boxTy dynamicTy boxOp) (y.renSig boxTy dynamicTy boxOp) := by
  simp (disch := decide) [growsT, boxOp_eq_self]

/-- The renaming of `Heap.closed(x)`. -/
theorem renSig_closedT : (closedT x).renSig boxTy dynamicTy boxOp =
    closedT (x.renSig boxTy dynamicTy boxOp) := by
  simp (disch := decide) [closedT, boxOp_eq_self]

/-- The renaming of `Heap.onlyModifies(x, y, z)`. -/
theorem renSig_onlyModifiesT : (onlyModifiesT x y z).renSig boxTy dynamicTy boxOp =
    onlyModifiesT (x.renSig boxTy dynamicTy boxOp) (y.renSig boxTy dynamicTy boxOp)
      (z.renSig boxTy dynamicTy boxOp) := by
  simp (disch := decide) [onlyModifiesT, boxOp_eq_self]

/-- The renaming of `Locs.mem(x, y, z)`. -/
theorem renSig_locsMemT : (locsMemT x y z).renSig boxTy dynamicTy boxOp =
    locsMemT (x.renSig boxTy dynamicTy boxOp) (y.renSig boxTy dynamicTy boxOp)
      (z.renSig boxTy dynamicTy boxOp) := by
  simp (disch := decide) [locsMemT, boxOp_eq_self]

/-- The renaming of `Locs.at(x, y)`. -/
theorem renSig_locsAtT : (locsAtT x y).renSig boxTy dynamicTy boxOp =
    locsAtT (x.renSig boxTy dynamicTy boxOp) (y.renSig boxTy dynamicTy boxOp) := by
  simp (disch := decide) [locsAtT, boxOp_eq_self]

/-- The renaming of `Locs.object(x)`. -/
theorem renSig_locsObjectT : (locsObjectT x).renSig boxTy dynamicTy boxOp =
    locsObjectT (x.renSig boxTy dynamicTy boxOp) := by
  simp (disch := decide) [locsObjectT, boxOp_eq_self]

/-- The renaming of `Field.id(x)` at field type `t`. -/
theorem renSig_fieldIdT : (fieldIdT t x).renSig boxTy dynamicTy boxOp =
    fieldIdT (t.renCon boxTy dynamicTy) (x.renSig boxTy dynamicTy boxOp) := by
  simp (disch := decide) [fieldIdT, boxOp_eq_self]

/-- The renaming of `Heap.read(x, y, z)` at field type `t`. -/
theorem renSig_readT : (readT t x y z).renSig boxTy dynamicTy boxOp =
    readT (t.renCon boxTy dynamicTy) (x.renSig boxTy dynamicTy boxOp)
      (y.renSig boxTy dynamicTy boxOp) (z.renSig boxTy dynamicTy boxOp) := by
  simp (disch := decide) [readT, boxOp_eq_self]

/-- The renaming of `Heap.write(x, y, z, w)` at field type `t`. -/
theorem renSig_writeT : (writeT t x y z w).renSig boxTy dynamicTy boxOp =
    writeT (t.renCon boxTy dynamicTy) (x.renSig boxTy dynamicTy boxOp)
      (y.renSig boxTy dynamicTy boxOp) (z.renSig boxTy dynamicTy boxOp)
      (w.renSig boxTy dynamicTy boxOp) := by
  simp (disch := decide) [writeT, boxOp_eq_self]

/-- The renaming of `NullableRef..isNull(x)` at the nullable type `t`. -/
theorem renSig_isNullT : (isNullT t x).renSig boxTy dynamicTy boxOp =
    isNullT (t.renCon boxTy dynamicTy) (x.renSig boxTy dynamicTy boxOp) := by
  simp (disch := decide) [isNullT, nullableName, boxOp_eq_self]

/-- The renaming of `NullableRef..value!(x)` at the nullable type `t`. -/
theorem renSig_nullableValueT : (nullableValueT t x).renSig boxTy dynamicTy boxOp =
    nullableValueT (t.renCon boxTy dynamicTy) (x.renSig boxTy dynamicTy boxOp) := by
  simp (disch := decide) [nullableValueT, nullableName, boxOp_eq_self]

/-- The renaming of the element field `Array$elems$…` of the element type `t`. -/
theorem renSig_elemsField : (elemsField t : CExpr).renSig boxTy dynamicTy boxOp =
    elemsField (t.renCon boxTy dynamicTy) := by
  simp only [elemsField, LExpr.renSig, boxOp_elemsName, fieldTy, Option.map_some]
  rw [← renCon_elemMapTy]; simp [LMonoTy.renCon_tcons, boxTy]

/-- The renaming of `m[i]` at the element type `t`. -/
theorem renSig_selectT : (selectT t x y).renSig boxTy dynamicTy boxOp =
    selectT (t.renCon boxTy dynamicTy) (x.renSig boxTy dynamicTy boxOp)
      (y.renSig boxTy dynamicTy boxOp) := by
  simp (disch := decide) [selectT, renCon_elemMapTy, boxOp_eq_self]

/-- The renaming of `m[i := v]` at the element type `t`. -/
theorem renSig_updateT : (updateT t x y z).renSig boxTy dynamicTy boxOp =
    updateT (t.renCon boxTy dynamicTy) (x.renSig boxTy dynamicTy boxOp)
      (y.renSig boxTy dynamicTy boxOp) (z.renSig boxTy dynamicTy boxOp) := by
  simp (disch := decide) [updateT, renCon_elemMapTy, boxOp_eq_self]

/-- The renaming of `Array$length(x)`. -/
theorem renSig_lengthT : (lengthT x).renSig boxTy dynamicTy boxOp =
    lengthT (x.renSig boxTy dynamicTy boxOp) := by
  simp (disch := decide) [lengthT, lengthName, boxOp_eq_self]

/-- The renaming of the tag of the arrays of `t` is the tag of the arrays of `t` with `$Box` and
`$Dynamic` exchanged. -/
theorem renSig_arrayTagT : (arrayTagT t : CExpr).renSig boxTy dynamicTy boxOp = arrayTagT (boxSwapTy t) := by
  simp [arrayTagT, LExpr.renSig, boxOp_arrayTagName]

/-- The renaming of an equation. -/
theorem renSig_eq (m : Core.ExpressionMetadata) : (LExpr.eq m x y).renSig boxTy dynamicTy boxOp =
    .eq m (x.renSig boxTy dynamicTy boxOp) (y.renSig boxTy dynamicTy boxOp) := rfl

/-- The renaming of a tag constant whose name reads back as itself. -/
theorem renSig_tagConst {c : TypeName} (h : boxOp s!"{c}$Tag" = s!"{c}$Tag") :
    (tagConst c : CExpr).renSig boxTy dynamicTy boxOp = tagConst c := by
  simp [tagConst, LExpr.renSig, h]

/-- The renaming of a field constant whose name reads back as itself. -/
theorem renSig_fieldConst {r : FieldRef} (h : boxOp (fieldConstName r) = fieldConstName r) :
    (fieldConst r t : CExpr).renSig boxTy dynamicTy boxOp = fieldConst r (t.renCon boxTy dynamicTy) := by
  simp [fieldConst, LExpr.renSig, h]

attribute [local simp] renSig_nullRef renSig_locsNoneT renSig_tagOfT renSig_isNullT
  renSig_nullableValueT
  renSig_elemsField renSig_selectT renSig_updateT renSig_lengthT renSig_arrayTagT
  renSig_allocatedT renSig_growsT renSig_closedT renSig_onlyModifiesT renSig_locsMemT
  renSig_locsAtT renSig_locsObjectT renSig_fieldIdT renSig_readT renSig_writeT renSig_eq

/-! ## Values and stores -/

/-- Values with equal interpretations, equal sorts and heterogeneously equal elements are
equal. -/
theorem semValue_eq {v w : SemValue} (h1 : v.tc = w.tc) (h2 : v.sort = w.sort)
    (h3 : HEq v.val w.val) : v = w := by
  obtain ⟨tc, s, x⟩ := v
  obtain ⟨tc', s', x'⟩ := w
  simp only at h1 h2 h3
  subst h1 h2
  cases h3
  rfl

/-- Values related by the renaming are equal exactly when their related values are. -/
theorem valRen_inj {tc : TyConstrInterp} {v₁ v₁' v₂ v₂' : SemValue} (h₁ : ValRen a b tc v₁ v₁')
    (h₂ : ValRen a b tc v₂ v₂') : v₁ = v₂ ↔ v₁' = v₂' := by
  constructor
  · rintro rfl
    exact semValue_eq (h₁.tc_eq'.trans h₂.tc_eq'.symm)
      (LSort.renCon_inj h₁.hasCon h₂.hasCon (h₁.sort.symm.trans h₂.sort)) (h₁.val.symm.trans h₂.val)
  · rintro rfl
    exact semValue_eq (h₁.tc_eq.trans h₂.tc_eq.symm) (h₁.sort.trans h₂.sort.symm)
      (h₁.val.trans h₂.val.symm)

/-- A value of the pulled-back interpretation whose sort mentions no `b` is related to a value of
the original one. -/
theorem valRen_exists_left (ha : a ∉ reservedSortNames) {tc : TyConstrInterp} {v' : SemValue}
    (h1 : v'.tc = pullTc a b tc) (h2 : v'.sort.hasCon b = false) : ∃ v, ValRen a b tc v v' := by
  obtain ⟨tc', s', x'⟩ := v'
  simp only at h1 h2
  subst h1
  exact ⟨⟨tc, s'.renCon a b, cast (sortDenote_pullTc ha tc s') x'⟩, rfl, rfl, h2, rfl,
    cast_heq _ _⟩

/-- A value of the original interpretation is related to a value of the pulled-back one at each
sort that mentions no `b` and renames to its sort. -/
theorem valRen_exists_right (ha : a ∉ reservedSortNames) {tc : TyConstrInterp} {v : SemValue}
    (h1 : v.tc = tc) {s' : LSort} (hs : s'.hasCon b = false) (hr : s'.renCon a b = v.sort) :
    ∃ v', ValRen a b tc v v' ∧ v'.sort = s' := by
  obtain ⟨tc₀, s, x⟩ := v
  simp only at h1 hr
  subst h1 hr
  exact ⟨⟨pullTc a b tc₀, s', cast (sortDenote_pullTc ha tc₀ s').symm x⟩,
    ⟨rfl, rfl, hs, rfl, (cast_heq _ _).symm⟩, rfl⟩

/-! ## Constructor applications and safe values -/

/-- A list whose elements `p` and `q` agree on has the same `any` of both. -/
private theorem any_congr {α : Type _} {p q : α → Bool} :
    ∀ {l : List α}, (∀ x ∈ l, p x = q x) → l.any p = l.any q
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.any_cons, h x (.head _), any_congr fun y hy => h y (.tail _ hy)]

/-- The sort of a type with its type variables substituted mentions `c` exactly when the type
does or the sort of one of its type variables does. -/
theorem hasCon_substTyVars (c : String) (vt : TyVarVal) (t : LMonoTy) :
    (t.substTyVars vt).hasCon c = (t.hasCon c || t.freeVars.any fun x => (vt x).hasCon c) := by
  induction t with
  | ftvar x => simp [LMonoTy.substTyVars, LMonoTy.hasCon, LMonoTy.freeVars]
  | bitvec n =>
    simp [LMonoTy.substTyVars, LSort.hasCon, LSort.toMonoTy, LMonoTy.hasCon, LMonoTy.freeVars]
  | tcons n args ih =>
    have hm : ∀ l : List LMonoTy, (∀ t ∈ l, (t.substTyVars vt).hasCon c =
          (t.hasCon c || t.freeVars.any fun x => (vt x).hasCon c)) →
        LMonoTy.hasCon.list c (LSort.toMonoTy.map (LMonoTy.substTyVars.map vt l)) =
          (LMonoTy.hasCon.list c l || (LMonoTys.freeVars l).any fun x => (vt x).hasCon c) := by
      intro l hl
      induction l with
      | nil => rfl
      | cons t ts iht =>
        have h1 : (LMonoTy.substTyVars vt t).toMonoTy.hasCon c =
            (t.hasCon c || t.freeVars.any fun x => (vt x).hasCon c) := hl t (.head _)
        simp only [LMonoTy.substTyVars.map, LSort.toMonoTy.map, LMonoTy.hasCon.list,
          LMonoTys.freeVars, List.any_append, h1, iht fun t ht => hl t (.tail _ ht)]
        cases LMonoTy.hasCon c t <;> cases LMonoTy.hasCon.list c ts <;> simp
    have hlen : (LSort.toMonoTy.map (LMonoTy.substTyVars.map vt args)).isEmpty = args.isEmpty := by
      cases args <;> rfl
    simp only [LMonoTy.substTyVars, LSort.hasCon, LSort.toMonoTy, LMonoTy.hasCon, hlen,
      hm args ih, LMonoTy.freeVars, Bool.or_assoc]

/-- A substituted type whose sort mentions no `c` has type variables whose sorts mention no
`c`. -/
theorem hasCon_var {c : String} {vt : TyVarVal} {t : LMonoTy}
    (h : (t.substTyVars vt).hasCon c = false) {x : TyIdentifier} (hx : x ∈ t.freeVars) :
    (vt x).hasCon c = false := by
  rw [hasCon_substTyVars] at h
  simp only [Bool.or_eq_false_iff, List.any_eq_false, Bool.not_eq_true] at h
  exact h.2 x hx

/-- A type that mentions no `c`, with type variables whose sorts mention no `c`, gives a sort that
mentions no `c`. -/
theorem hasCon_subst {c : String} {vt : TyVarVal} {t : LMonoTy} (ht : t.hasCon c = false)
    (hv : ∀ x ∈ t.freeVars, (vt x).hasCon c = false) : (t.substTyVars vt).hasCon c = false := by
  rw [hasCon_substTyVars, ht, Bool.false_or, List.any_eq_false]
  exact fun x hx => by simp [hv x hx]

/-- The renaming keeps a type that does not mention `a`. -/
theorem LMonoTy.renCon_of_hasCon : ∀ t : LMonoTy, t.hasCon a = false → t.renCon a b = t
  | .ftvar _, _ | .bitvec _, _ => rfl
  | .tcons n args, h => by
    simp only [LMonoTy.hasCon, LMonoTy.hasCon.list_eq, Bool.or_eq_false_iff, List.any_eq_false,
      Bool.not_eq_true] at h
    rw [LMonoTy.renCon_tcons]
    have hargs : args.map (LMonoTy.renCon a b) = args := by
      conv => rhs; rw [← List.map_id args]
      exact List.map_congr_left fun t ht => LMonoTy.renCon_of_hasCon t (h.2 t ht)
    rw [hargs]
    by_cases he : args = [] <;> by_cases hna : n = a <;> simp_all

/-- The renaming keeps a sort that does not mention `a`. -/
theorem LSort.renCon_of_hasCon {s : LSort} (h : s.hasCon a = false) : s.renCon a b = s := by
  apply LSort.toMonoTy_injective
  rw [LSort.toMonoTy_renCon]
  exact LMonoTy.renCon_of_hasCon _ h

/-- Substituting the renamed valuation into a type that does not mention `a` gives the renamed
sort. -/
theorem renCon_subst {t : LMonoTy} (ht : t.hasCon a = false) (vt : TyVarVal) :
    (t.substTyVars vt).renCon a b = t.substTyVars fun x => (vt x).renCon a b := by
  rw [← LMonoTy.substTyVars_renCon, LMonoTy.renCon_of_hasCon t ht]

/-- A sort is a datatype sort that `SafeRef` takes apart exactly when its renaming is. -/
theorem isDataSort_renCon (s : LSort) : IsDataSort (s.renCon boxTy dynamicTy) = IsDataSort s := by
  cases s with
  | bitvec => rfl
  | tcons n args =>
    have h := LSort.isDataSort_renCon box_reserved (.tcons n args)
    simp only [LSort.renCon] at h ⊢
    simp only [IsDataSort, h]
    split <;> simp_all [heapApiTypeNames, boxTy, dynamicTy, nullableName]

/-- Values of the pulled-back interpretation at the sorts `ss` are related to values of the
interpretation at their renamings. -/
theorem exists_hlistRen_left (tc : TyConstrInterp) : ∀ {ss : List LSort}
    (xs' : HList (SortDenote (pullTc boxTy dynamicTy tc)) ss),
    ∃ xs, HListRen boxTy dynamicTy tc ss xs xs'
  | [], .nil => ⟨.nil, .nil⟩
  | s :: _, .cons x' xs' =>
    let ⟨xs, h⟩ := exists_hlistRen_left tc xs'
    ⟨.cons (cast (sortDenote_pullTc box_reserved.1 tc s) x') xs, .cons (cast_heq _ _) h⟩

/-- Values of the interpretation at the renamings of the sorts `ss` are related to values of the
pulled-back interpretation at `ss`. -/
theorem exists_hlistRen_right (tc : TyConstrInterp) : ∀ {ss : List LSort}
    (xs : HList (SortDenote tc) (ss.map (LSort.renCon boxTy dynamicTy))),
    ∃ xs', HListRen boxTy dynamicTy tc ss xs xs'
  | [], .nil => ⟨.nil, .nil⟩
  | s :: _, .cons x xs =>
    let ⟨xs', h⟩ := exists_hlistRen_right tc xs
    ⟨.cons (cast (sortDenote_pullTc box_reserved.1 tc s).symm x) xs',
      .cons (cast_heq _ _).symm h⟩

/-- The components of related lists of values, at sorts that mention no `$Dynamic`, are related
values. -/
theorem valRen_semValues (tc : TyConstrInterp) : ∀ {ss : List LSort} {xs xs'},
    HListRen boxTy dynamicTy tc ss xs xs' → (∀ s ∈ ss, s.hasCon dynamicTy = false) →
    List.Rel₂ (ValRen boxTy dynamicTy tc) (semValues tc xs)
      (semValues (pullTc boxTy dynamicTy tc) xs')
  | [], _, _, .nil, _ => .nil
  | _ :: _, _, _, .cons hx h, hs =>
    .cons ⟨rfl, rfl, hs _ (.head _), rfl, hx⟩ (valRen_semValues tc h fun s hm => hs s (.tail _ hm))

/-- Applications of heterogeneously equal functions to heterogeneously equal arguments, at equal
sorts. -/
theorem heq_applyArgs_congr {tc : TyConstrInterp} {r₁ r₂ : LSort} {L₁ L₂ : List LSort}
    (hr : r₁ = r₂) (hL : L₁ = L₂) {g₁ : SortDenote tc (LSort.mkArrow r₁ L₁)}
    {g₂ : SortDenote tc (LSort.mkArrow r₂ L₂)} (hg : HEq g₁ g₂)
    {x₁ : HList (SortDenote tc) L₁} {x₂ : HList (SortDenote tc) L₂} (hx : HEq x₁ x₂) :
    HEq (SortDenote.applyArgs tc g₁ x₁) (SortDenote.applyArgs tc g₂ x₂) := by
  subst hr hL; cases hg; cases hx; rfl

/-- The components of heterogeneously equal lists of values at equal sorts are equal. -/
theorem semValues_congr {tc : TyConstrInterp} {L₁ L₂ : List LSort} (hL : L₁ = L₂)
    {x₁ : HList (SortDenote tc) L₁} {x₂ : HList (SortDenote tc) L₂} (hx : HEq x₁ x₂) :
    semValues tc x₁ = semValues tc x₂ := by
  subst hL; cases hx; rfl

/-- An operator at equal sorts denotes heterogeneously equal values. -/
theorem heq_op {tc : TyConstrInterp} (op : OpInterp tc) (n : String) {s₁ s₂ : LSort}
    (h : s₁ = s₂) : HEq (op n s₁) (op n s₂) := by
  subst h; rfl

/-- An element of the right list of related lists is related to an element of the left one. -/
theorem rel₂_mem_right {α β : Type _} {R : α → β → Prop} :
    ∀ {l : List α} {l' : List β}, List.Rel₂ R l l' → ∀ y ∈ l', ∃ x ∈ l, R x y
  | _, _, .nil, _, h => nomatch h
  | _, _, .cons hr h, y, hy => by
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨_, .head _, hr⟩
    · obtain ⟨x, hx, h'⟩ := rel₂_mem_right h y hy
      exact ⟨x, .tail _ hx, h'⟩

/-- An element of the left list of related lists is related to an element of the right one. -/
theorem rel₂_mem_left {α β : Type _} {R : α → β → Prop} :
    ∀ {l : List α} {l' : List β}, List.Rel₂ R l l' → ∀ x ∈ l, ∃ y ∈ l', R x y
  | _, _, .nil, _, h => nomatch h
  | _, _, .cons hr h, x, hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨_, .head _, hr⟩
    · obtain ⟨y, hy, h'⟩ := rel₂_mem_left h x hx
      exact ⟨y, .tail _ hy, h'⟩

/-- The box constructor `c`'s input type, at any valuation, is a sort that mentions neither
`$Box` nor `$Dynamic` and that the renaming keeps. -/
private theorem box_input {c : LFunc Core.CoreLParams} {t : LMonoTy}
    (hfv : ∀ t ∈ c.inputs.values, ∀ x ∈ t.freeVars, x ∈ c.output.freeVars)
    (hout : c.output = .tcons boxTy []) (hins : c.inputs.values = [t])
    (hta : t.hasCon boxTy = false) (htb : t.hasCon dynamicTy = false) (vt vt' : TyVarVal) :
    t.substTyVars vt = t.substTyVars vt' ∧ (t.substTyVars vt).hasCon boxTy = false ∧
      (t.substTyVars vt).hasCon dynamicTy = false ∧
      (t.substTyVars vt).renCon boxTy dynamicTy = t.substTyVars vt := by
  have hnil : ∀ x ∈ t.freeVars, False := fun x hx => by
    have h := hfv t (by rw [hins]; exact .head _) x hx
    simp [hout, LMonoTy.freeVars, LMonoTys.freeVars] at h
  have hg : t.IsGround :=
    LMonoTy.IsGround.of_freeVars_eq_nil (List.eq_nil_iff_forall_not_mem.2 hnil)
  have ha := hasCon_subst (vt := vt) hta fun x hx => (hnil x hx).elim
  exact ⟨hg.substTyVars_eq vt vt', ha, hasCon_subst htb fun x hx => (hnil x hx).elim,
    LSort.renCon_of_hasCon ha⟩

/-- The sort `$Box` renames to `$Dynamic`. -/
private theorem renCon_boxSort :
    (LSort.tcons boxTy []).renCon boxTy dynamicTy = .tcons dynamicTy [] := by
  simp [LSort.renCon, LSort.renCon.map]

/-- The sort `$Box` denotes, under the pulled-back interpretation, what `$Dynamic` denotes. -/
private theorem sortDenote_box (tc : TyConstrInterp) : SortDenote (pullTc boxTy dynamicTy tc)
    (.tcons boxTy []) = SortDenote tc (.tcons dynamicTy []) := by
  rw [sortDenote_pullTc box_reserved.1, renCon_boxSort]

/-- A list of values at sorts that form the empty list is the empty list. -/
private theorem hlist_nil_heq {F : LSort → Type} {L : List LSort} (h : L = [])
    (x : HList F L) : HEq x (HList.nil : HList F []) := by
  subst h; cases x; rfl

/-- `$toDynamic` has no prefix `$Box$`. -/
private theorem not_prefix_toDynamic : "$Box$".isPrefixOf toDynamicOp = false := by
  unfold String.isPrefixOf
  rw [Bool.eq_false_iff]
  intro h
  rw [String.startsWith_string_iff] at h
  simp [toDynamicOp] at h

/-- A name with the prefix `$Box$` reads back as `$toDynamic`. -/
private theorem boxOp_of_prefix {n : String} (h : "$Box$".isPrefixOf n = true) :
    boxOp n = toDynamicOp := by
  simp [boxOp, h]

/-- A name with the prefix `$Box$` does not read back as itself. -/
private theorem not_prefix_of_boxOp {n : String} (h : boxOp n = n) :
    "$Box$".isPrefixOf n = false := by
  rw [Bool.eq_false_iff]
  intro hp
  have hn := h.symm.trans (boxOp_of_prefix hp)
  rw [hn, not_prefix_toDynamic] at hp
  exact absurd hp (by decide)

/-- **A constructor application of the pulled-back factory is one of the factory**: a value
related to it is a constructor application with related arguments, or it is a constant of `$Box`
and the related value is a dynamic value that is no constructor application. -/
theorem constrOf_left {f f' : Fac} (hf : FacRen boxTy dynamicTy boxOp f f') {v v' : SemValue}
    (hv : ValRen boxTy dynamicTy f.model.tcInterp v v') {as' : List SemValue}
    (hc : ConstrOf f' v' as') :
    (∃ as, ConstrOf f v as ∧ List.Rel₂ (ValRen boxTy dynamicTy f.model.tcInterp) as as') ∨
      (as' = [] ∧ v.sort = .tcons dynamicTy [] ∧ ∀ as, ¬ ConstrOf f v as) := by
  obtain ⟨F', ⟨tc', op', inh', ic', ax', cc'⟩, tv'⟩ := f'
  obtain ⟨⟨htc, hop, -⟩, hfun, hctors, -⟩ := hf
  dsimp only at htc hop hfun
  subst htc hfun
  rcases hc with ⟨hd', c, hcm, hcon, vt', args', rfl, rfl⟩ | ⟨c, -, -, -, t, vt', x', -, rfl, -⟩
  · obtain ⟨hfv, ⟨hpre, hon, hout, t, hins, hta, htb⟩ | ⟨hon, hout, hins⟩ |
        ⟨hon, -, hoa, hob, hins⟩⟩ := hctors c hcm hcon
    · refine .inl ?_
      obtain ⟨-, -, hsb, hsr⟩ := box_input hfv hout hins hta htb vt' vt'
      have hval := hv.val
      have hsort : v.sort = (c.output.substTyVars vt').renCon boxTy dynamicTy := hv.sort
      have htc := hv.tc_eq
      clear hv hd'
      simp only [constrApp] at hval
      generalize hL : c.inputs.values = L at args' hval ⊢
      generalize hO : c.output = O at hval hsort
      rw [hins] at hL
      rw [hout] at hO
      subst hL hO
      obtain _ | ⟨x', xs⟩ := args'
      cases xs
      have hxs :=
        sortDenote_pullTc (b := dynamicTy) box_reserved.1 f.model.tcInterp (t.substTyVars vt')
      rw [hsr] at hxs
      refine ⟨[⟨f.model.tcInterp, t.substTyVars vt', cast hxs x'⟩],
        .inr ⟨c, hcm, hcon, hpre, t, vt', cast hxs x', hins, ?_, rfl⟩,
        .cons ⟨rfl, rfl, hsb, hsr.symm, cast_heq _ _⟩ .nil⟩
      refine semValue_eq htc (hsort.trans renCon_boxSort) (hval.trans ?_)
      have h1 := hop c.name.name (LSort.mkArrow (.tcons boxTy []) [t.substTyVars vt'])
      rw [hon, LSort.renCon_mkArrow] at h1
      rw [List.map_cons, List.map_nil, hsr, renCon_boxSort] at h1
      exact heq_app hxs (sortDenote_box _) h1 (cast_heq _ _).symm
    · have hnil : c.inputs.values.map (LMonoTy.substTyVars vt') = [] := by rw [hins]; rfl
      have hsort : v.sort = (c.output.substTyVars vt').renCon boxTy dynamicTy := hv.sort
      have hsd : v.sort = .tcons dynamicTy [] := by
        rw [hsort, show c.output.substTyVars vt' = .tcons boxTy [] by rw [hout]; rfl]
        exact renCon_boxSort
      refine .inr ⟨semValues_congr hnil (hlist_nil_heq hnil args'), hsd, fun as hcf => ?_⟩
      rcases hcf with ⟨-, c1, hcm1, hcon1, vt1, _, he1, -⟩ |
        ⟨c2, hcm2, hcon2, hpre2, t, vt2, x, hins2, he2, -⟩
      · have hs1 : c1.output.substTyVars vt1 = .tcons dynamicTy [] :=
          (congrArg SemValue.sort he1).symm.trans hsd
        obtain ⟨-, ⟨-, -, hout1, -⟩ | ⟨-, hout1, -⟩ | ⟨-, hvar1, -, hob1, -⟩⟩ :=
          hctors c1 hcm1 hcon1
        · rw [hout1] at hs1
          simp [LMonoTy.substTyVars, LMonoTy.substTyVars.map, boxTy, dynamicTy] at hs1
        · rw [hout1] at hs1
          simp [LMonoTy.substTyVars, LMonoTy.substTyVars.map, boxTy, dynamicTy] at hs1
        · revert hs1 hob1 hvar1
          cases c1.output with
          | ftvar y => exact fun _ h _ => absurd rfl (h y)
          | bitvec n => simp [LMonoTy.substTyVars]
          | tcons n args =>
            cases args <;> simp [LMonoTy.substTyVars, LMonoTy.substTyVars.map, LMonoTy.hasCon,
              LMonoTy.hasCon.list]
      · obtain ⟨hfv2, ⟨-, hon2, hout2, t', hins2', hta, htb⟩ | ⟨hon2, -⟩ | ⟨hon2, -⟩⟩ :=
          hctors c2 hcm2 hcon2
        · rw [hins2] at hins2'
          obtain rfl : t = t' := by simpa using hins2'
          obtain ⟨-, -, -, hsr⟩ := box_input hfv2 hout2 hins2 hta htb vt2 vt2
          subst he2
          have hne : c2.name.name ≠ c.name.name := fun h =>
            absurd hpre2 (by rw [h, not_prefix_of_boxOp hon]; decide)
          have hxs :=
            sortDenote_pullTc (b := dynamicTy) box_reserved.1 f.model.tcInterp (t.substTyVars vt2)
          rw [hsr] at hxs
          let x' : SortDenote (pullTc boxTy dynamicTy f.model.tcInterp) (t.substTyVars vt2) :=
            cast hxs.symm x
          have h1 := hop c2.name.name (LSort.mkArrow (.tcons boxTy []) [t.substTyVars vt2])
          rw [hon2, LSort.renCon_mkArrow] at h1
          rw [List.map_cons, List.map_nil, hsr, renCon_boxSort] at h1
          have h2 : HEq ((op' c2.name.name (.tcons "arrow" [t.substTyVars vt2, .tcons boxTy []]) :
                SortDenote _ (t.substTyVars vt2) → SortDenote _ _) x')
              ((f.model.opInterp toDynamicOp
                (.tcons "arrow" [t.substTyVars vt2, .tcons dynamicTy []]) :
                SortDenote _ (t.substTyVars vt2) → SortDenote _ _) x) :=
            heq_app hxs (sortDenote_box _) h1 (cast_heq _ _)
          have hA := h2.trans hv.val
          have heqo : c2.output.substTyVars vt2 = c.output.substTyVars vt2 := by rw [hout2, hout]
          have hL2 : c2.inputs.values.map (LMonoTy.substTyVars vt2) = [t.substTyVars vt2] := by
            rw [hins2]; rfl
          have hL1 : c.inputs.values.map (LMonoTy.substTyVars vt2) = [] := by rw [hins]; rfl
          let a2 : HList (SortDenote (pullTc boxTy dynamicTy f.model.tcInterp))
              (c2.inputs.values.map (LMonoTy.substTyVars vt2)) :=
            cast (by rw [hL2]) (HList.cons x' .nil)
          have ha2 : HEq a2 (HList.cons x' .nil) := cast_heq _ _
          let a1 : HList (SortDenote (pullTc boxTy dynamicTy f.model.tcInterp))
              (c.inputs.values.map (LMonoTy.substTyVars vt2)) := cast (by rw [hL1]) HList.nil
          have ha1 : HEq a1
              (HList.nil : HList (SortDenote (pullTc boxTy dynamicTy f.model.tcInterp)) []) :=
            cast_heq _ _
          have hr2 : c2.output.substTyVars vt2 = .tcons boxTy [] := by rw [hout2]; rfl
          have hr1 : c.output.substTyVars vt' = c.output.substTyVars vt2 := by rw [hout]; rfl
          refine cc'.constr_disjoint c2 c hcm2 hcm hcon2 hcon hne vt2 heqo a2 a1 (eq_of_heq ?_)
          refine (rec_heq _ _).trans (HEq.trans ?_ (hA.trans ?_))
          · exact heq_applyArgs_congr (r₂ := .tcons boxTy []) (L₂ := [t.substTyVars vt2])
              (g₂ := op' c2.name.name (LSort.mkArrow (.tcons boxTy []) [t.substTyVars vt2]))
              (x₂ := HList.cons x' .nil) hr2 hL2 (heq_op _ _ (by rw [hr2, hL2])) ha2
          · show HEq (SortDenote.applyArgs _ _ _) _
            exact heq_applyArgs_congr hr1 (hnil.trans hL1.symm)
              (heq_op _ _ (by rw [hr1, hnil, hL1])) ((hlist_nil_heq hnil args').trans ha1.symm)
        all_goals exact absurd hpre2 (by rw [not_prefix_of_boxOp hon2]; decide)
    · refine .inl ?_
      have hob' : (c.output.substTyVars vt').hasCon dynamicTy = false := hv.hasCon
      have hin : ∀ t ∈ c.inputs.values,
          (t.substTyVars vt').hasCon dynamicTy = false ∧
            (t.substTyVars vt').renCon boxTy dynamicTy =
              t.substTyVars fun x => (vt' x).renCon boxTy dynamicTy := fun t ht =>
        ⟨hasCon_subst (hins t ht).2 fun x hx => hasCon_var hob' (hfv t ht x hx),
          renCon_subst (hins t ht).1 vt'⟩
      have hL : c.inputs.values.map (LMonoTy.substTyVars fun x => (vt' x).renCon boxTy dynamicTy) =
          (c.inputs.values.map (LMonoTy.substTyVars vt')).map (LSort.renCon boxTy dynamicTy) := by
        rw [List.map_map]
        exact List.map_congr_left fun t ht => (hin t ht).2.symm
      obtain ⟨xs, hxs⟩ := exists_hlistRen_left f.model.tcInterp args'
      let args : HList (SortDenote f.model.tcInterp)
          (c.inputs.values.map (LMonoTy.substTyVars fun x => (vt' x).renCon boxTy dynamicTy)) :=
        cast (by rw [hL]) xs
      have hxa : HEq args xs := cast_heq _ _
      refine ⟨semValues _ args, .inl ⟨?_, c, hcm, hcon, _, args, ?_, rfl⟩, ?_⟩
      · rw [hv.sort, isDataSort_renCon]; exact hd'
      · have hO := renCon_subst (b := dynamicTy) hoa vt'
        refine semValue_eq hv.tc_eq (hv.sort.trans hO) (hv.val.trans ?_)
        have h1 := hop c.name.name (LSort.mkArrow (c.output.substTyVars vt')
          (c.inputs.values.map (LMonoTy.substTyVars vt')))
        rw [hon, LSort.renCon_mkArrow] at h1
        refine (heq_applyArgs box_reserved.1 hxs h1.symm).symm.trans ?_
        exact heq_applyArgs_congr hO hL.symm (heq_op _ _ (by rw [hO, hL])) hxa.symm
      · rw [semValues_congr hL hxa]
        exact valRen_semValues _ hxs fun s hs => by
          obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
          exact (hin t ht).1
  · exact absurd hv.hasCon (by simp [LSort.hasCon, LSort.toMonoTy, LSort.toMonoTy.map,
      LMonoTy.hasCon, LMonoTy.hasCon.list])

/-- **A constructor application of the factory is one of the pulled-back factory**: a value
related to it is a constructor application with related arguments. -/
theorem constrOf_right {f f' : Fac} (hf : FacRen boxTy dynamicTy boxOp f f') {v v' : SemValue}
    (hv : ValRen boxTy dynamicTy f.model.tcInterp v v') {as : List SemValue}
    (hc : ConstrOf f v as) :
    ∃ as', ConstrOf f' v' as' ∧ List.Rel₂ (ValRen boxTy dynamicTy f.model.tcInterp) as as' := by
  obtain ⟨F', ⟨tc', op', inh', ic', ax', cc'⟩, tv'⟩ := f'
  obtain ⟨⟨htc, hop, -⟩, hfun, hctors, -⟩ := hf
  dsimp only at htc hop hfun
  subst htc hfun
  have hna : v.sort.hasCon boxTy = false := by
    rw [hv.sort]; exact LSort.hasCon_renCon (by decide) _
  rcases hc with ⟨hd, c, hcm, hcon, vt, args, rfl, rfl⟩ |
    ⟨c, hcm, hcon, hpre, t, vt, x, hins, rfl, rfl⟩
  · obtain ⟨hfv, ⟨-, -, hout, -⟩ | ⟨-, hout, -⟩ | ⟨hon, -, hoa, hob, hins⟩⟩ := hctors c hcm hcon
    · simp [hout, LMonoTy.substTyVars, LMonoTy.substTyVars.map, LSort.hasCon, LSort.toMonoTy,
        LSort.toMonoTy.map, LMonoTy.hasCon] at hna
    · simp [hout, LMonoTy.substTyVars, LMonoTy.substTyVars.map, LSort.hasCon, LSort.toMonoTy,
        LSort.toMonoTy.map, LMonoTy.hasCon] at hna
    · have hva : ∀ x ∈ c.output.freeVars, (vt x).hasCon boxTy = false := fun x hx =>
        hasCon_var hna hx
      let vt' : TyVarVal := fun x => (vt x).renCon dynamicTy boxTy
      have hback : ∀ t : LMonoTy, t.hasCon boxTy = false → t.hasCon dynamicTy = false →
          (∀ x ∈ t.freeVars, (vt x).hasCon boxTy = false) →
          (t.substTyVars vt').hasCon dynamicTy = false ∧
            (t.substTyVars vt').renCon boxTy dynamicTy = t.substTyVars vt := by
        intro t hta htb hx
        have h1 : t.substTyVars vt' = (t.substTyVars vt).renCon dynamicTy boxTy :=
          (renCon_subst htb vt).symm
        rw [h1]
        exact ⟨LSort.hasCon_renCon (by decide) _, LSort.renCon_renCon (hasCon_subst hta hx)⟩
      obtain ⟨hOb, hO⟩ := hback _ hoa hob hva
      have hL : c.inputs.values.map (LMonoTy.substTyVars vt) =
          (c.inputs.values.map (LMonoTy.substTyVars vt')).map (LSort.renCon boxTy dynamicTy) := by
        rw [List.map_map]
        exact List.map_congr_left fun t ht =>
          ((hback t (hins t ht).1 (hins t ht).2 fun x hx => hva x (hfv t ht x hx)).2).symm
      let xs : HList (SortDenote f.model.tcInterp)
          ((c.inputs.values.map (LMonoTy.substTyVars vt')).map (LSort.renCon boxTy dynamicTy)) :=
        cast (by rw [hL]) args
      have hxa : HEq xs args := cast_heq _ _
      obtain ⟨xs', hxs⟩ := exists_hlistRen_right f.model.tcInterp xs
      have hs' : v'.sort = c.output.substTyVars vt' :=
        LSort.renCon_inj hv.hasCon hOb (hv.sort.symm.trans hO.symm)
      refine ⟨semValues _ xs', .inl ⟨?_, c, hcm, hcon, vt', xs', ?_, rfl⟩, ?_⟩
      · rw [← isDataSort_renCon, ← hv.sort]; exact hd
      · refine semValue_eq hv.tc_eq' hs' (hv.val.symm.trans ?_)
        have h1 := hop c.name.name (LSort.mkArrow (c.output.substTyVars vt')
          (c.inputs.values.map (LMonoTy.substTyVars vt')))
        rw [hon, LSort.renCon_mkArrow] at h1
        refine HEq.trans ?_ (heq_applyArgs box_reserved.1 hxs h1.symm)
        exact heq_applyArgs_congr hO.symm hL (heq_op _ _ (by rw [hO, hL])) hxa.symm
      · rw [semValues_congr hL hxa.symm]
        exact valRen_semValues _ hxs fun s hs => by
          obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
          exact (hback t (hins t ht).1 (hins t ht).2 fun x hx => hva x (hfv t ht x hx)).1
  · obtain ⟨hfv, ⟨-, hon, hout, t', hins', hta, htb⟩ | ⟨hon, -⟩ | ⟨hon, -⟩⟩ := hctors c hcm hcon
    · rw [hins] at hins'
      obtain rfl : t = t' := by simpa using hins'
      obtain ⟨-, -, hsb, hsr⟩ := box_input hfv hout hins hta htb vt vt
      have hs' : v'.sort = .tcons boxTy [] :=
        LSort.renCon_inj hv.hasCon (by decide) (hv.sort.symm.trans renCon_boxSort.symm)
      have hxs :=
        sortDenote_pullTc (b := dynamicTy) box_reserved.1 f.model.tcInterp (t.substTyVars vt)
      rw [hsr] at hxs
      let x' : SortDenote (pullTc boxTy dynamicTy f.model.tcInterp) (t.substTyVars vt) :=
        cast hxs.symm x
      have hargs : (c.inputs.values.map (LMonoTy.substTyVars vt)) = [t.substTyVars vt] := by
        rw [hins]; rfl
      let args' : HList (SortDenote (pullTc boxTy dynamicTy f.model.tcInterp))
          (c.inputs.values.map (LMonoTy.substTyVars vt)) :=
        cast (by rw [hargs]) (HList.cons x' .nil)
      have hxa : HEq args' (HList.cons x' .nil) := cast_heq _ _
      have hr : LSort.tcons boxTy [] = c.output.substTyVars vt := by rw [hout]; rfl
      refine ⟨semValues _ args', .inl ⟨by rw [hs']; decide, c, hcm, hcon, vt, args', ?_, rfl⟩, ?_⟩
      · refine semValue_eq hv.tc_eq' (hs'.trans hr) (hv.val.symm.trans ?_)
        have h1 := hop c.name.name (LSort.mkArrow (.tcons boxTy []) [t.substTyVars vt])
        rw [hon, LSort.renCon_mkArrow] at h1
        rw [List.map_cons, List.map_nil, hsr, renCon_boxSort] at h1
        have h2 : HEq ((f.model.opInterp toDynamicOp
            (.tcons "arrow" [t.substTyVars vt, .tcons dynamicTy []]) :
              SortDenote _ (t.substTyVars vt) → SortDenote _ _) x)
            ((op' c.name.name (.tcons "arrow" [t.substTyVars vt, .tcons boxTy []]) :
              SortDenote _ (t.substTyVars vt) → SortDenote _ _) x') :=
          heq_app hxs.symm (sortDenote_box _).symm h1.symm (cast_heq _ _).symm
        refine h2.trans ?_
        show HEq _ (SortDenote.applyArgs _ _ _)
        refine heq_applyArgs_congr (r₁ := .tcons boxTy []) (L₁ := [t.substTyVars vt])
          (g₁ := op' c.name.name (LSort.mkArrow (.tcons boxTy []) [t.substTyVars vt]))
          (x₁ := HList.cons x' .nil) hr hargs.symm (heq_op _ _ (by rw [← hr, hargs]))
          hxa.symm
      · rw [semValues_congr hargs hxa]
        exact .cons ⟨rfl, rfl, hsb, hsr.symm, (cast_heq _ _).symm⟩ .nil
    all_goals exact absurd hpre (by rw [not_prefix_of_boxOp hon]; decide)

/-- An object is allocated in a heap exactly when a related object is in a related heap. -/
private theorem allocated_ren {f f' : Fac} (hf : FacRen boxTy dynamicTy boxOp f f')
    {h h' r r' : SemValue} (hh : ValRen boxTy dynamicTy f.model.tcInterp h h')
    (hr : ValRen boxTy dynamicTy f.model.tcInterp r r') :
    apiHolds f [("$h", h), ("$o", r)] (allocatedT (apiVar "$h") (apiVar "$o")) ↔
      apiHolds f' [("$h", h'), ("$o", r')] (allocatedT (apiVar "$h") (apiVar "$o")) := by
  have a := apiHolds_ren box_reserved hf (bs := [("$h", h), ("$o", r)])
    (bs' := [("$h", h'), ("$o", r')]) (.two "$h" "$o" hh hr)
    (e := allocatedT (apiVar "$h") (apiVar "$o")) (by decide)
  simpa only [renSig_allocatedT, renSig_apiVar] using a

/-- A value that is no nullable reference or is null or holds an object allocated in a heap is so
exactly when a related value is in a related heap. -/
private theorem nullableCond_ren {f f' : Fac} (hf : FacRen boxTy dynamicTy boxOp f f')
    {h h' v v' : SemValue} (hh : ValRen boxTy dynamicTy f.model.tcInterp h h')
    (hv : ValRen boxTy dynamicTy f.model.tcInterp v v') :
    (∀ t, isNullableTy t = true → IsOfTy f v t →
        apiHolds f [("$o", v)] (isNullT t (apiVar "$o")) ∨
          ∃ o, apiEval f [("$o", v)] (nullableValueT t (apiVar "$o")) = some o ∧
            apiHolds f [("$h", h), ("$o", o)] (allocatedT (apiVar "$h") (apiVar "$o"))) ↔
      (∀ t, isNullableTy t = true → IsOfTy f' v' t →
        apiHolds f' [("$o", v')] (isNullT t (apiVar "$o")) ∨
          ∃ o, apiEval f' [("$o", v')] (nullableValueT t (apiVar "$o")) = some o ∧
            apiHolds f' [("$h", h'), ("$o", o)] (allocatedT (apiVar "$h") (apiVar "$o"))) := by
  refine forall_congr' fun t => imp_congr_right fun hn => ?_
  obtain ⟨h1, h2, h3, h4⟩ : t.hasCon dynamicTy = false ∧ t.renCon boxTy dynamicTy = t ∧
      (isNullT t (apiVar "$o")).hasCon dynamicTy = false ∧
      (nullableValueT t (apiVar "$o")).hasCon dynamicTy = false := by
    rcases isNullableTy_cases hn with rfl | rfl <;> decide
  have i1 := isOfTy_ren hf hv h1
  have a1 := apiHolds_ren box_reserved hf (.one "$o" hv) h3
  have e1 := apiEval_ren box_reserved hf (.one "$o" hv) h4
  simp only [renSig_isNullT, renSig_nullableValueT, renSig_apiVar, h2] at i1 a1 e1
  rw [i1]
  refine imp_congr_right fun _ => or_congr a1 ?_
  generalize apiEval f [("$o", v)] (nullableValueT t (apiVar "$o")) = x at e1 ⊢
  generalize apiEval f' [("$o", v')] (nullableValueT t (apiVar "$o")) = x' at e1 ⊢
  cases e1 with
  | none => simp
  | some hr =>
    simp only [Option.some.injEq, exists_eq_left']
    exact allocated_ren hf hh hr

/-- A value that is no object or is allocated in a heap is so exactly when a related value is in a
related heap. -/
private theorem compositeCond_ren {f f' : Fac} (hf : FacRen boxTy dynamicTy boxOp f f')
    {h h' v v' : SemValue} (hh : ValRen boxTy dynamicTy f.model.tcInterp h h')
    (hv : ValRen boxTy dynamicTy f.model.tcInterp v v') :
    (IsOfTy f v compositeTy →
        apiHolds f [("$h", h), ("$o", v)] (allocatedT (apiVar "$h") (apiVar "$o"))) ↔
      (IsOfTy f' v' compositeTy →
        apiHolds f' [("$h", h'), ("$o", v')] (allocatedT (apiVar "$h") (apiVar "$o"))) := by
  have i1 := isOfTy_ren hf hv (t := compositeTy) (by decide)
  simp only [renCon_compositeTy] at i1
  exact imp_congr i1 (allocated_ren hf hh hv)

/-- **A value holds only safe references in a heap exactly when a related value does in a related
heap**: constructor applications, `$toDynamic` at the sorts of the box constructors among them,
correspond across the renaming (`constrOf_left`, `constrOf_right`). -/
theorem safeRef_ren {f f' : Fac} (hf : FacRen boxTy dynamicTy boxOp f f') {h h' v v' : SemValue}
    (hh : ValRen boxTy dynamicTy f.model.tcInterp h h')
    (hv : ValRen boxTy dynamicTy f.model.tcInterp v v') :
    SafeRef f h v ↔ SafeRef f' h' v' := by
  constructor
  · intro hs
    induction hs generalizing v' with
    | atom hn ho hl =>
      by_cases hd : ∃ as', ConstrOf f' v' as'
      · obtain ⟨as', hc⟩ := hd
        rcases constrOf_left hf hv hc with ⟨as, hc', -⟩ | ⟨rfl, -, -⟩
        · exact (hn as hc').elim
        · exact .constr hc nofun
      · exact .atom (fun as' hc => hd ⟨as', hc⟩) ((compositeCond_ren hf hh hv).1 ho)
          ((nullableCond_ren hf hh hv).1 hl)
    | constr hc _ ih =>
      obtain ⟨as', hc', hrel⟩ := constrOf_right hf hv hc
      refine .constr hc' fun a' ha' => ?_
      obtain ⟨a, ha, hr⟩ := rel₂_mem_right hrel a' ha'
      exact ih a ha hr
  · intro hs
    induction hs generalizing v with
    | atom hn ho hl =>
      refine .atom (fun as hc => ?_) ((compositeCond_ren hf hh hv).2 ho)
        ((nullableCond_ren hf hh hv).2 hl)
      obtain ⟨as', hc', -⟩ := constrOf_right hf hv hc
      exact hn as' hc'
    | constr hc _ ih =>
      rcases constrOf_left hf hv hc with ⟨as, hc', hrel⟩ | ⟨-, hsd, hn⟩
      · refine .constr hc' fun a ha => ?_
        obtain ⟨a', ha', hr⟩ := rel₂_mem_left hrel a ha
        exact ih a' ha' hr
      · refine .atom hn (fun ho => absurd ho.2 ?_) fun t ht hl => absurd hl.2 ?_
        · simp [LTy.toMonoType?, hsd, LSort.toMonoTy, LSort.toMonoTy.map, compositeTy, dynamicTy]
        · rcases isNullableTy_cases ht with rfl | rfl <;>
            simp [LTy.toMonoType?, hsd, LSort.toMonoTy, LSort.toMonoTy.map, nullableName, dynamicTy]
/-- A value has the type of the value stored at `x` exactly when it has its sort, both under
the factory. -/
theorem valueOfStoredTy_iff {f : Fac} {σ : Store} {x : Core.Expression.Ident} {v : SemValue} :
    HasVal.valueOfStoredTy (P := Core.Expression) f σ x v ↔
      ∃ w, σ x = some w ∧ w.tc = f.model.tcInterp ∧ v.tc = f.model.tcInterp ∧ w.sort = v.sort := by
  simp only [HasVal.valueOfStoredTy, HasVal.valueOfTy]
  constructor
  · rintro ⟨w, ty, hw, ⟨h1, h2⟩, h3, h4⟩
    exact ⟨w, hw, h1, h3, LSort.toMonoTy_injective (Option.some.inj (h2.symm.trans h4))⟩
  · rintro ⟨w, hw, h1, h3, h4⟩
    exact ⟨w, .forAll [] w.sort.toMonoTy, hw, ⟨h1, rfl⟩, h3, by rw [h4]; rfl⟩

variable {f f' : Fac} {σ σ' : Store}

/-- A value has the type of the value stored at `x` exactly when a related value has the type
of the related value stored there. -/
theorem valueOfStoredTy_ren (hf : FacRen a b on f f') (hσ : StoreRen a b f σ σ')
    {x : Core.Expression.Ident} {v v' : SemValue} (hv : ValRen a b f.model.tcInterp v v') :
    HasVal.valueOfStoredTy (P := Core.Expression) f σ x v ↔
      HasVal.valueOfStoredTy (P := Core.Expression) f' σ' x v' := by
  simp only [valueOfStoredTy_iff, hf.model.tc]
  rcases option_rel_cases (hσ x) with ⟨h1, h2⟩ | ⟨w, w', h1, h2, hw⟩
  · simp [h1, h2]
  · simp only [h1, h2, Option.some.injEq, exists_eq_left', hw.tc_eq, hv.tc_eq, hw.tc_eq',
      hv.tc_eq', true_and, hw.sort, hv.sort]
    exact ⟨LSort.renCon_inj hw.hasCon hv.hasCon, fun h => h ▸ rfl⟩

/-- Writing related values at a name keeps stores related. -/
theorem StoreRen.update (hσ : StoreRen a b f σ σ') (x : Core.Expression.Ident) {v v' : SemValue}
    (hv : ValRen a b f.model.tcInterp v v') : StoreRen a b f (σ.update x v) (σ'.update x v') := by
  intro y
  simp only [SemanticStore.update]
  split
  · exact .some hv
  · exact hσ y

/-- A store a variable write gives is the store with the variable updated. -/
private theorem write_eq {σ₁ : Store} {x : Core.Expression.Ident} {v : SemValue}
    (h1 : σ₁ x = some v) (h2 : ∀ y, x ≠ y → σ₁ y = σ y) : σ₁ = σ.update x v := by
  funext y
  simp only [SemanticStore.update]
  split
  · subst y; exact h1
  · exact h2 y (Ne.symm ‹_›)

/-- An initialization by related values in related stores gives related stores. -/
theorem initState_ren (hσ : StoreRen a b f σ σ') {x : Core.Expression.Ident} {v v' : SemValue}
    (hv : ValRen a b f.model.tcInterp v v') {σ₁ : Store}
    (h : InitState Core.Expression σ x v σ₁) :
    ∃ σ₁', InitState Core.Expression σ' x v' σ₁' ∧ StoreRen a b f σ₁ σ₁' := by
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨σ'.update x v', .init ?_ (by simp [SemanticStore.update]) fun y hy => ?_, ?_⟩
  · rcases option_rel_cases (hσ x) with ⟨-, h2⟩ | ⟨w, w', h1, -, -⟩
    · exact h2
    · rw [h0] at h1; cases h1
  · simp [SemanticStore.update, Ne.symm hy]
  · rw [write_eq h1 h2]
    exact hσ.update x hv

/-- An update by related values in related stores gives related stores. -/
theorem updateState_ren (hσ : StoreRen a b f σ σ') {x : Core.Expression.Ident} {v v' : SemValue}
    (hv : ValRen a b f.model.tcInterp v v') {σ₁ : Store}
    (h : UpdateState Core.Expression σ x v σ₁) :
    ∃ σ₁', UpdateState Core.Expression σ' x v' σ₁' ∧ StoreRen a b f σ₁ σ₁' := by
  obtain ⟨h0, h1, h2⟩ := h
  rcases option_rel_cases (hσ x) with ⟨h3, -⟩ | ⟨w, w', -, h4, -⟩
  · rw [h0] at h3; cases h3
  refine ⟨σ'.update x v', .update h4 (by simp [SemanticStore.update]) fun y hy => ?_, ?_⟩
  · simp [SemanticStore.update, Ne.symm hy]
  · rw [write_eq h1 h2]
    exact hσ.update x hv


/-! ## Typing of the heap API's terms -/

/-- A sort whose type is a type constructor without arguments is that constructor. -/
theorem sort_of_toMonoTy {s : LSort} {n : String} (h : s.toMonoTy = .tcons n []) :
    s = .tcons n [] :=
  LSort.toMonoTy_injective (h.trans rfl)

/-- A value bound at `$h` and one bound at `$o` for which `Heap.allocated($h, $o)` has a value are
a heap and an object. -/
theorem allocated_typed {f : Fac} {h v w : SemValue}
    (he : apiEval f [("$h", h), ("$o", v)] (allocatedT (apiVar "$h") (apiVar "$o")) = some w) :
    IsOfTy f h heapTy ∧ IsOfTy f v compositeTy := by
  obtain ⟨hd, τ, hτ, -, -⟩ := (LExpr.denoteEval_eq_some_iff (T := Core.CoreLParams)).1 he
  obtain ⟨h₁, hh₁, ht₁⟩ := hd ⟨"$h", ()⟩ (by
    simp [allocatedT, apiCall, LExpr.mkApp, apiVar])
  obtain ⟨v₁, hv₁, ht₂⟩ := hd ⟨"$o", ()⟩ (by
    simp [allocatedT, apiCall, LExpr.mkApp, apiVar])
  have e1 : h₁ = h := by simpa [bindStore, List.lookup] using hh₁.symm
  have e2 : v₁ = v := by simpa [bindStore, List.lookup] using hv₁.symm

  subst e1 e2
  simp only [IsOfTy, HasVal.valueOfTy, LTy.toMonoType?, Option.some.injEq, ht₁, ht₂, true_and]
  simp only [allocatedT, apiCall, LExpr.mkApp, apiVar, List.foldr,
    LExpr.annotateFvars, ValStore.ann, bindStore] at hτ
  cases hτ with
  | app h1 h2 =>
    cases h1 with
    | app h3 h4 =>
      simp only [List.lookup] at h2 h4

      have e3 := HasTypeA_unique h3 .op
      rw [HasTypeA_unique h4 (.read (fun _ hc => by simp at hc)),
        HasTypeA_unique h2 (.read (fun _ hc => by simp at hc))] at e3
      simp only [LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq] at e3
      exact ⟨e3.2.1.symm, e3.2.2.1.2.1.symm⟩

/-- A value whose tag an equation that holds mentions is an object. -/
theorem tagEq_typed {f : Fac} {v : SemValue} {e : CExpr}
    (he : apiHolds f [("$o", v)] (.eq Core.coreLoc (tagOfT (apiVar "$o")) e)) :
    IsOfTy f v compositeTy := by
  obtain ⟨hd, τ, hτ, -, -⟩ := (LExpr.denoteEval_eq_some_iff (T := Core.CoreLParams)).1 he
  obtain ⟨v₁, hv₁, ht₁⟩ := hd ⟨"$o", ()⟩ (by
    simp [tagOfT, apiCall, LExpr.mkApp, apiVar])
  have e1 : v₁ = v := by simpa [bindStore, List.lookup] using hv₁.symm
  subst e1
  simp only [IsOfTy, HasVal.valueOfTy, LTy.toMonoType?, Option.some.injEq, ht₁, true_and]
  rw [LExpr.annotateFvars_eq] at hτ
  obtain ⟨ty, -, ha, -⟩ := HasTypeA.eq_inv hτ
  simp only [tagOfT, apiCall, LExpr.mkApp, apiVar, List.foldr,
    LExpr.annotateFvars, ValStore.ann, bindStore] at ha
  cases ha with
  | app h1 h2 =>
    simp only [List.lookup] at h2
    have e2 := HasTypeA_unique h1 .op
    rw [HasTypeA_unique h2 (.read (fun _ hc => by simp at hc))] at e2
    simp only [LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq] at e2
    exact e2.2.1.symm


/-! ## Allocation -/

/-- A value of the original interpretation whose sort mentions no `a` is related to a value of
the pulled-back one. -/
theorem valRen_exists (ha : a ∉ reservedSortNames) (hab : a ≠ b) {tc : TyConstrInterp}
    {v : SemValue} (h1 : v.tc = tc) (h2 : v.sort.hasCon a = false) :
    ∃ v', ValRen a b tc v v' := by
  obtain ⟨v', hv', -⟩ := valRen_exists_right ha h1 (LSort.hasCon_renCon (Ne.symm hab) v.sort)
    (LSort.renCon_renCon h2)
  exact ⟨v', hv'⟩

/-- A value of the original factory of a type renamed back is related to a value of the
pulled-back factory of the type. -/
theorem isOfTy_exists_right {f f' : Fac} (hf : FacRen boxTy dynamicTy boxOp f f') {v : SemValue}
    {t : LMonoTy} (ht : t.hasCon dynamicTy = false) (hv : IsOfTy f v (t.renCon boxTy dynamicTy)) :
    ∃ v', ValRen boxTy dynamicTy f.model.tcInterp v v' ∧ IsOfTy f' v' t := by
  have hs : v.sort.toMonoTy = t.renCon boxTy dynamicTy := by
    simpa [IsOfTy, HasVal.valueOfTy, LTy.toMonoType?] using hv.2.symm
  obtain ⟨v', hv'⟩ := valRen_exists (b := dynamicTy) box_reserved.1 (by decide) hv.1

    (show v.sort.toMonoTy.hasCon boxTy = false from hs ▸ LMonoTy.hasCon_renCon (by decide) t)
  exact ⟨v', hv', (isOfTy_ren hf hv' ht).1 hv⟩


/-- A value of the pulled-back factory of a type that mentions no `$Dynamic` is related to a value
of the original factory of the type renamed back. -/
theorem isOfTy_exists_left {f f' : Fac} (hf : FacRen boxTy dynamicTy boxOp f f') {v' : SemValue}
    {t : LMonoTy} (ht : t.hasCon dynamicTy = false) (hv : IsOfTy f' v' t) :
    ∃ v, ValRen boxTy dynamicTy f.model.tcInterp v v' ∧ IsOfTy f v (t.renCon boxTy dynamicTy) := by
  have hs : v'.sort.toMonoTy = t := by
    simpa [IsOfTy, HasVal.valueOfTy, LTy.toMonoType?] using hv.2.symm
  obtain ⟨v, hv'⟩ := valRen_exists_left box_reserved.1 (hv.1.trans hf.model.tc)
    (show v'.sort.toMonoTy.hasCon dynamicTy = false from hs ▸ ht)
  exact ⟨v, hv', (isOfTy_ren hf hv' ht).2 hv⟩

/-- **Allocation under related factories**: an allocation of the original factory from a heap
has one of the pulled-back factory from a related heap, of a related object to a related heap,
when the tag of the class reads back as itself. -/
theorem newObj_ren {f f' : Fac} (hf : FacRen boxTy dynamicTy boxOp f f') {h h₀ : SemValue}
    (hh : ValRen boxTy dynamicTy f.model.tcInterp h h₀) {ty : TypeName}
    (htag : boxOp s!"{ty}$Tag" = s!"{ty}$Tag") {v h' : SemValue} (hn : NewObj f h ty v h') :
    ∃ v₀ h₀', NewObj f' h₀ ty v₀ h₀' ∧ ValRen boxTy dynamicTy f.model.tcInterp v v₀ ∧
      ValRen boxTy dynamicTy f.model.tcInterp h' h₀' := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hn
  obtain ⟨ht₁, ht₂⟩ := allocated_typed n2
  obtain ⟨h₀', hh', -⟩ := isOfTy_exists_right hf (t := heapTy) (by decide) (renCon_heapTy ▸ ht₁)
  obtain ⟨v₀, hv, -⟩ := isOfTy_exists_right hf (t := compositeTy) (by decide)
    (renCon_compositeTy ▸ ht₂)
  have hab := box_reserved
  refine ⟨v₀, h₀', ⟨?_, ?_, ?_, fun o' ho' ha' => ?_, ?_, ?_⟩, hv, hh'⟩
  · exact (apiFails_ren hab hf (.two "$h" "$o" hh hv)
      (e := allocatedT (apiVar "$h") (apiVar "$o")) (by decide)).1 (by simpa using n1)
  · exact (apiHolds_ren hab hf (.two "$h" "$o" hh' hv)
      (e := allocatedT (apiVar "$h") (apiVar "$o")) (by decide)).1 (by simpa using n2)
  · refine (apiHolds_ren hab hf (.one "$o" hv)
      (e := .eq Core.coreLoc (tagOfT (apiVar "$o")) (tagConst ty)) ?_).1
      (by simpa [renSig_tagConst htag] using n3)
    simp [LExpr.hasCon, tagOfT, apiCall, LExpr.mkApp, apiVar, tagConst, tagTy, compositeTy,
      LMonoTy.hasCon, LMonoTy.hasCon.list, LMonoTy.arrow, dynamicTy]
  · obtain ⟨o, ho, ho₀⟩ := isOfTy_exists_left hf (t := compositeTy) (by decide) ho'
    rw [renCon_compositeTy] at ho₀
    have ha := (apiHolds_ren hab hf (.two "$h" "$o" hh' ho)
      (e := allocatedT (apiVar "$h") (apiVar "$o")) (by decide)).2 ha'
    simp only [renSig_allocatedT, renSig_apiVar] at ha
    refine (n4 o ho₀ ha).imp (fun h₁ => ?_) fun h₁ => (valRen_inj ho hv).1 h₁
    exact (apiHolds_ren hab hf (.two "$h" "$o" hh ho)
      (e := allocatedT (apiVar "$h") (apiVar "$o")) (by decide)).1 (by simpa using h₁)
  · exact (apiHolds_ren hab hf (.two "$h" "$h'" hh hh')
      (e := growsT (apiVar "$h") (apiVar "$h'")) (by decide)).1 (by simpa using n5)
  · exact (apiHolds_ren hab hf (.two "$h" "$h'" hh hh')
      (e := onlyModifiesT (apiVar "$h") (apiVar "$h'") locsNoneT) (by decide)).1
      (by simpa using n6)

/-! ## Classes and heaps -/

/-- `find?` of two predicates that agree on the list. -/
private theorem find?_congr {α : Type _} {p q : α → Bool} :
    ∀ {l : List α}, (∀ x ∈ l, p x = q x) → l.find? p = l.find? q
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.find?_cons, h x (.head _), find?_congr fun y hy => h y (.tail _ hy)]

/-- An object has the tag `e` read back exactly when a related object has the tag `e`. -/
theorem refTag_iff {f f' : Fac} (hf : FacRen boxTy dynamicTy boxOp f f') {v v' : SemValue}
    (hv : ValRen boxTy dynamicTy f.model.tcInterp v v') {e e₀ : CExpr}
    (he : e.hasCon dynamicTy = false) (he₀ : e.renSig boxTy dynamicTy boxOp = e₀) :
    apiHolds f [("$o", v)] (.eq Core.coreLoc (tagOfT (apiVar "$o")) e₀) ↔
      apiHolds f' [("$o", v')] (.eq Core.coreLoc (tagOfT (apiVar "$o")) e) := by
  have h := apiHolds_ren box_reserved hf (.one "$o" hv)
    (e := .eq Core.coreLoc (tagOfT (apiVar "$o")) e)
    (by simp [LExpr.hasCon, tagOfT, apiCall, LExpr.mkApp, apiVar, tagTy, compositeTy,
      LMonoTy.hasCon, LMonoTy.hasCon.list, LMonoTy.arrow]; simpa [dynamicTy] using he)
  simpa only [renSig_eq, renSig_apiVar, renSig_tagOfT, he₀] using h

/-- The class of a value is the class of a related value, in contexts whose composites have the
same names, with tags that read back as themselves. -/
theorem semDynType_ren {f f' : Fac} (hf : FacRen boxTy dynamicTy boxOp f f')
    {Γ Γ' : UnorderedProgram} (hn : Γ'.composites.map (·.name) = Γ.composites.map (·.name))
    (htag : ∀ c ∈ Γ.composites, boxOp s!"{c.name}$Tag" = s!"{c.name}$Tag") {v v' : SemValue}
    (hv : ValRen boxTy dynamicTy f.model.tcInterp v v') :
    semDynType Γ' f' v' = semDynType Γ f v := by
  simp only [semDynType]
  open Classical in
  have key : ∀ (C : UnorderedProgram) (g : Fac) (u : SemValue), (C.composites.find? fun c =>
      decide (apiHolds g [("$o", u)]
        (.eq Core.coreLoc (tagOfT (apiVar "$o")) (tagConst c.name)))).map
        (·.name) = (C.composites.map (·.name)).find? fun n =>
      decide (apiHolds g [("$o", u)] (.eq Core.coreLoc (tagOfT (apiVar "$o")) (tagConst n))) := by
    intro C g u
    rw [List.find?_map]
    rfl
  rw [key, key, hn]
  refine find?_congr fun n hn' => ?_
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hn'
  refine decide_eq_decide.2 (refTag_iff hf hv (e := tagConst c.name) ?_ ?_).symm
  · simp [LExpr.hasCon, tagConst, tagTy, LMonoTy.hasCon, LMonoTy.hasCon.list, dynamicTy]
  · exact renSig_tagConst (htag c hc)


/-- The value of the tag of the arrays of `t`, in every store. -/
private theorem arrayTag_eval (f : Fac) (t : LMonoTy) (σ : Store) :
    (arrayTagT t : CExpr).denoteEval f σ = some ⟨f.model.tcInterp, tagTy.substTyVars f.tyVarVal,
      f.model.opInterp (arrayTagName t) (tagTy.substTyVars f.tyVarVal)⟩ :=
  LExpr.denoteEval_op_val (LMonoTy.IsGround.of_freeVars_eq_nil rfl)

/-- An equation of the tag of an object `r` with the tag of the arrays of `t` that holds makes
the tag of `r` the value of that tag. -/
private theorem tag_of_holds {f : Fac} {r : SemValue} (hr : IsOfTy f r compositeTy) {t : LMonoTy}
    (h : apiHolds f [("$o", r)] (.eq Core.coreLoc (tagOfT (apiVar "$o")) (arrayTagT t))) :
    apiEval f [("$o", r)] (tagOfT (apiVar "$o")) = (arrayTagT t : CExpr).denoteEval f (bindStore []) := by
  obtain ⟨x, hx, hxt⟩ := apiCall_typed (f := f) (bs := [("$o", r)])
    (n := "Composite.tag") (ts := [compositeTy]) (res := tagTy) (es := [apiVar "$o"])
    (.cons ⟨r, LExpr.denoteEval_fvar (by simp [bindStore]) hr.1, hr⟩ .nil)
    (LMonoTy.IsGround.of_freeVars_eq_nil rfl)
  have hs : x.sort = tagTy.substTyVars f.tyVarVal := by
    have h2 : tagTy = x.sort.toMonoTy := by simpa [LTy.toMonoType?] using hxt.2
    rw [h2, LSort.toMonoTy_substTyVars]
  refine hx.trans (Eq.trans ?_ (arrayTag_eval f t _).symm)
  refine congrArg some (Classical.byContradiction fun hne => ?_)
  exact HasBool.ttVal_ne_ffVal (P := Core.Expression) f (Option.some.inj (h.symm.trans
    (LExpr.denoteEval_eq_false hx (arrayTag_eval f t _) hs hne)))

/-- The element type of an array is unique when the tags of arrays of distinct element types are
distinct (`RefTagModel.arrayTagsDistinct`). -/
theorem isArrayOf_unique {f : Fac}
    (hm : ∀ t t', t ≠ t' → apiFails f [] (.eq Core.coreLoc (arrayTagT t) (arrayTagT t')))
    {v : SemValue} {t t' : LMonoTy} (h : IsArrayOf f v t) (h' : IsArrayOf f v t') : t = t' := by
  have hrt := tagEq_typed h
  have e := (tag_of_holds hrt h).symm.trans (tag_of_holds hrt h')
  refine Classical.byContradiction fun hne => ?_
  exact HasBool.ttVal_ne_ffVal (P := Core.Expression) f (Option.some.inj
    ((LExpr.denoteEval_eq_true (arrayTag_eval f t _) (e.symm.trans (arrayTag_eval f t _))).symm.trans
      (hm t t' hne)))

/-- A value is an array of `t` exactly when a related value is an array of `t` with `$Box` and
`$Dynamic` exchanged. -/
theorem isArrayOf_ren {f f' : Fac} (hf : FacRen boxTy dynamicTy boxOp f f') {v v' : SemValue}
    (hv : ValRen boxTy dynamicTy f.model.tcInterp v v') (t : LMonoTy) :
    IsArrayOf f' v' t ↔ IsArrayOf f v (boxSwapTy t) :=
  (refTag_iff hf hv (e := arrayTagT t) (by
    simp [LExpr.hasCon, arrayTagT, tagTy, LMonoTy.hasCon, LMonoTy.hasCon.list, dynamicTy])
    (renSig_arrayTagT t)).symm

/-- The type of a value is the type of a related value with `$Box` and `$Dynamic` exchanged, in
contexts whose composites have the same names, which are neither `$Box` nor `$Dynamic`, with
tags that read back as themselves, when the tags of arrays of distinct element types of the
input are distinct. -/
theorem semDynTy_ren {f f' : Fac} (hf : FacRen boxTy dynamicTy boxOp f f')
    {Γ Γ' : UnorderedProgram}
    (hm : ∀ t t', t ≠ t' → apiFails f [] (.eq Core.coreLoc (arrayTagT t) (arrayTagT t')))
    (hn : Γ'.composites.map (·.name) = Γ.composites.map (·.name))
    (hb : ∀ c ∈ Γ.composites, c.name ≠ boxTy ∧ c.name ≠ dynamicTy)
    (htag : ∀ c ∈ Γ.composites, boxOp s!"{c.name}$Tag" = s!"{c.name}$Tag") {v v' : SemValue}
    (hv : ValRen boxTy dynamicTy f.model.tcInterp v v') :
    semDynTy Γ f v = (semDynTy Γ' f' v').map boxSwapTy := by
  simp only [semDynTy, semDynType_ren hf hn htag hv]
  cases hd : semDynType Γ f v with
  | some c =>
    simp only [Option.map_some, Option.some.injEq]
    simp only [semDynType, Option.map_eq_some_iff] at hd
    obtain ⟨d, hdm, rfl⟩ := hd
    have := hb d (List.mem_of_find?_eq_some hdm)
    simp [tcon, boxSwapTy, boxSwapTy.map, boxSwapName, this.1, this.2]
  | none =>
    have hex : (∃ t, IsArrayOf f' v' t) ↔ ∃ t, IsArrayOf f v t :=
      ⟨fun ⟨t, ht⟩ => ⟨_, (isArrayOf_ren hf hv t).1 ht⟩, fun ⟨t, ht⟩ =>
        ⟨boxSwapTy t, (isArrayOf_ren hf hv _).2 (by rwa [boxSwapTy_boxSwapTy])⟩⟩
    by_cases h : ∃ t, IsArrayOf f v t
    · rw [dite_eq_left h, dite_eq_left (hex.2 h)]
      have hu := isArrayOf_unique hm h.choose_spec
        ((isArrayOf_ren hf hv _).1 (hex.2 h).choose_spec)
      simp [arrayTy, boxSwapTy, boxSwapTy.map, hu]
    · rw [dite_eq_right h, dite_eq_right (mt hex.1 h)]
      rfl

/-- A name of composites with the same names is one of a composite. -/
private theorem mem_names {Γ Γ' : UnorderedProgram}
    (hn : Γ'.composites.map (·.name) = Γ.composites.map (·.name)) {c : CompositeDecl}
    (hc : c ∈ Γ.composites) : ∃ c' ∈ Γ'.composites, c'.name = c.name := by
  have h : c.name ∈ Γ'.composites.map (·.name) := hn ▸ List.mem_map.2 ⟨c, hc, rfl⟩
  simpa using h

/-- A tag equation mentions no `$Dynamic`. -/
private theorem hasCon_tagEq (n : String) :
    (LExpr.eq Core.coreLoc (tagOfT (apiVar "$o")) (tagConst n)).hasCon dynamicTy = false := by
  simp [LExpr.hasCon, tagOfT, apiCall, LExpr.mkApp, apiVar, tagConst, tagTy, compositeTy,
    LMonoTy.hasCon, LMonoTy.hasCon.list, LMonoTy.arrow, dynamicTy]

/-- An equation of a tag with the tag of the arrays of `t` mentions no `$Dynamic`. -/
private theorem hasCon_arrayTagEq (t : LMonoTy) :
    (LExpr.eq Core.coreLoc (tagOfT (apiVar "$o")) (arrayTagT t)).hasCon dynamicTy = false := by
  simp [LExpr.hasCon, tagOfT, apiCall, LExpr.mkApp, apiVar, arrayTagT, tagTy, compositeTy,
    LMonoTy.hasCon, LMonoTy.hasCon.list, LMonoTy.arrow, dynamicTy]

/-- A heap whose allocated objects have the tag of a composite or of arrays is related to
such a heap, in
contexts whose composites have the same names, with tags that read back as themselves. -/
theorem wellTagged_ren {f f' : Fac} (hf : FacRen boxTy dynamicTy boxOp f f')
    {Γ Γ' : UnorderedProgram} (hn : Γ'.composites.map (·.name) = Γ.composites.map (·.name))
    (htag : ∀ c ∈ Γ.composites, boxOp s!"{c.name}$Tag" = s!"{c.name}$Tag") {h h' : SemValue}
    (hh : ValRen boxTy dynamicTy f.model.tcInterp h h') (hw : WellTagged Γ f h) :
    WellTagged Γ' f' h' := by
  have hab := box_reserved
  intro o' ho' ha'
  obtain ⟨o, ho, ho₀⟩ := isOfTy_exists_left hf (t := compositeTy) (by decide) ho'
  rw [renCon_compositeTy] at ho₀
  have ha := (apiHolds_ren hab hf (.two "$h" "$o" hh ho)
    (e := allocatedT (apiVar "$h") (apiVar "$o")) (by decide)).2 ha'
  simp only [renSig_allocatedT, renSig_apiVar] at ha
  rcases hw o ho₀ ha with ⟨c, hc, ht⟩ | ⟨t, ht⟩
  · obtain ⟨c', hc', hcn⟩ := mem_names hn hc
    refine .inl ⟨c', hc', hcn ▸ (apiHolds_ren hab hf (.one "$o" ho) (hasCon_tagEq c.name)).1 ?_⟩
    simpa [renSig_tagConst (htag c hc)] using ht
  · refine .inr ⟨boxSwapTy t, (apiHolds_ren hab hf (.one "$o" ho) (hasCon_arrayTagEq _)).1 ?_⟩
    simpa [renSig_arrayTagT, boxSwapTy_boxSwapTy] using ht

/-- A field read of a field type that mentions no `$Dynamic` mentions no `$Dynamic`. -/
theorem hasCon_readT {t : LMonoTy} (ht : t.hasCon dynamicTy = false) (r : FieldRef) :
    (readT t (apiVar "$h") (apiVar "$o") (fieldConst r t)).hasCon dynamicTy = false := by
  simp [LExpr.hasCon, readT, apiCall, LExpr.mkApp, apiVar, fieldConst, fieldTy, heapTy,
    compositeTy, LMonoTy.hasCon, LMonoTy.hasCon.list, LMonoTy.arrow]
  simpa [dynamicTy] using ht


/-- A read of an element of a type that mentions no `$Dynamic` mentions no `$Dynamic`. -/
theorem hasCon_elemReadT {t : LMonoTy} (ht : t.hasCon dynamicTy = false) :
    (elemReadT t).hasCon dynamicTy = false := by
  simp [LExpr.hasCon, elemReadT, elemAtT, selectT, readT, elemsField, elemMapTy, apiCall,
    LExpr.mkApp, apiVar, fieldTy, heapTy, compositeTy, LMonoTy.hasCon, LMonoTy.hasCon.list,
    LMonoTy.arrow]
  simpa [dynamicTy] using ht

/-- A closed heap is related to a closed heap, when each field of the second context is one of
the first whose type is renamed back and whose constant reads back as itself, and each erased
element type of the second context mentions no `$Dynamic` and renamed back is one of the
first. -/
theorem heapClosed_ren {f f' : Fac} (hf : FacRen boxTy dynamicTy boxOp f f')
    {Γ Γ' : UnorderedProgram}
    (hfd : ∀ r d', Γ'.findField? r = some d' → ∃ d, Γ.findField? r = some d ∧
      fieldMonoTy Γ d = (fieldMonoTy Γ' d').renCon boxTy dynamicTy ∧
      (fieldMonoTy Γ' d').hasCon dynamicTy = false ∧ boxOp (fieldConstName r) = fieldConstName r)
    (hel : ∀ t' ∈ elemTys Γ', t'.hasCon dynamicTy = false ∧ t'.renCon boxTy dynamicTy ∈ elemTys Γ)
    {h h' : SemValue} (hh : ValRen boxTy dynamicTy f.model.tcInterp h h')
    (hc : HeapClosed Γ f h) : HeapClosed Γ' f' h' := by
  refine ⟨fun r d' hr o' w' ho' hw' => ?_, fun t' ht' o' i' w' ho' hi' hw' => ?_⟩
  rotate_left
  · obtain ⟨hnd, hmem⟩ := hel t' ht'
    obtain ⟨o, ho, ho₀⟩ := isOfTy_exists_left hf (t := compositeTy) (by decide) ho'
    obtain ⟨i, hi, hi₀⟩ := isOfTy_exists_left hf (t := .int) (by decide) hi'
    rw [renCon_compositeTy] at ho₀
    rw [renCon_intTy] at hi₀
    have hrel := apiEval_ren box_reserved hf (bs := [("$h", h), ("$o", o), ("$i", i)])
      (bs' := [("$h", h'), ("$o", o'), ("$i", i')])
      (.cons ⟨rfl, hh⟩ (.cons ⟨rfl, ho⟩ (.cons ⟨rfl, hi⟩ .nil))) (hasCon_elemReadT hnd)
    rw [hw'] at hrel
    simp only [elemReadT, elemAtT, renSig_selectT, renSig_readT, renSig_elemsField, renSig_apiVar,
      renCon_elemMapTy] at hrel
    rcases option_rel_cases hrel with ⟨-, h2⟩ | ⟨w, w₁, h1, h2, hw⟩
    · cases h2
    · cases h2
      exact (safeRef_ren hf hh hw).1 (hc.2 _ hmem o i w ho₀ hi₀ h1)
  obtain ⟨d, hd, hty, hnd, hnm⟩ := hfd r d' hr
  obtain ⟨o, ho, ho₀⟩ := isOfTy_exists_left hf (t := compositeTy) (by decide) ho'
  rw [renCon_compositeTy] at ho₀
  have hrel := apiEval_ren box_reserved hf (.two "$h" "$o" hh ho) (hasCon_readT hnd r)
  rw [hw'] at hrel
  simp only [renSig_readT, renSig_apiVar, renSig_fieldConst _ hnm, ← hty] at hrel
  rcases option_rel_cases hrel with ⟨-, h2⟩ | ⟨w, w₁, h1, h2, hw⟩
  · cases h2
  · cases h2
    exact (safeRef_ren hf hh hw).1 (hc.1 r d hd o w ho₀ h1)

end

end Cortex.LowerDynamic
