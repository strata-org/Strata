/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.LowerDynamicSim
import all Strata.Languages.Cortex.Module
import all Strata.Languages.Cortex.AST
import all Strata.Languages.Cortex.Semantics
import all Strata.Languages.Cortex.LowerDynamic
import all Strata.Languages.Cortex.LowerDynamicProps
import all Strata.Languages.Cortex.LowerDynamicRen
import all Strata.Languages.Cortex.LowerDynamicSim
import all Strata.DL.Lambda.Denote.LExprDenoteTyRename
import all Strata.DL.Lambda.LTy

/-! # Lawful models of the heap API under the renaming of `$Box` to `$Dynamic`

A factory whose interpretation pulls back a lawful model of the references and of the heap API
of the input of `LowerDynamic` along the renaming is a lawful model of them for the output.

## Key theorems

- `CtxRen.refTag`, `CtxRen.heapApi`: `RefTagModel` and `HeapApiModel` transfer.
-/

namespace Cortex.LowerDynamic

open Imperative Lambda Cortex.Sem

public section

attribute [local simp] renSig_eq renSig_apiVar renSig_nullRef renSig_locsNoneT renSig_tagOfT
  renSig_allocatedT renSig_growsT renSig_closedT renSig_onlyModifiesT renSig_locsMemT
  renSig_locsAtT renSig_locsObjectT renSig_fieldIdT renSig_readT renSig_writeT
  renSig_refOfCompositeT renSig_elemT renSig_lengthField renCon_intTy

section Fix

variable {f f' : Fac} (hf : FacRen boxTy dynamicTy boxOp f f')
include hf

/-- A term of the heap API that the renaming keeps holds under related factories and bindings
exactly when it holds under the original ones. -/
theorem holds_fix {bs bs' : List (String × SemValue)} (hb : BindsRen boxTy dynamicTy f bs bs')
    {e : Expr} (he : e.renSig boxTy dynamicTy boxOp = e) (hd : e.hasCon dynamicTy = false) :
    apiHolds f bs e ↔ apiHolds f' bs' e := by
  have h := apiHolds_ren box_reserved hf hb hd
  rwa [he] at h

/-- A term of the heap API that the renaming keeps fails under related factories and bindings
exactly when it fails under the original ones. -/
theorem fails_fix {bs bs' : List (String × SemValue)} (hb : BindsRen boxTy dynamicTy f bs bs')
    {e : Expr} (he : e.renSig boxTy dynamicTy boxOp = e) (hd : e.hasCon dynamicTy = false) :
    apiFails f bs e ↔ apiFails f' bs' e := by
  have h := apiFails_ren box_reserved hf hb hd
  rwa [he] at h

/-- A value of the pulled-back factory of a type the renaming keeps is related to a value of the
original factory of that type. -/
theorem lift {t : LMonoTy} (ht : t.hasCon dynamicTy = false)
    (hk : t.renCon boxTy dynamicTy = t) {v' : SemValue} (hv : IsOfTy f' v' t) :
    ∃ v, ValRen boxTy dynamicTy f.model.tcInterp v v' ∧ IsOfTy f v t := by
  obtain ⟨v, h1, h2⟩ := isOfTy_exists_left hf ht hv
  exact ⟨v, h1, hk ▸ h2⟩

omit hf in
/-- No bindings are related. -/
theorem bindsRen_nil : BindsRen boxTy dynamicTy f [] [] := List.Rel₂.nil

omit hf in
/-- Four bindings of related values. -/
theorem BindsRen.four {n m k l : String} {v v' w w' u u' x x' : SemValue}
    (hv : ValRen boxTy dynamicTy f.model.tcInterp v v')
    (hw : ValRen boxTy dynamicTy f.model.tcInterp w w')
    (hu : ValRen boxTy dynamicTy f.model.tcInterp u u')
    (hx : ValRen boxTy dynamicTy f.model.tcInterp x x') :
    BindsRen boxTy dynamicTy f [(n, v), (m, w), (k, u), (l, x)]
      [(n, v'), (m, w'), (k, u'), (l, x')] :=
  .cons ⟨rfl, hv⟩ (.cons ⟨rfl, hw⟩ (.cons ⟨rfl, hu⟩ (.cons ⟨rfl, hx⟩ .nil)))

omit hf in
/-- Two options related to one are equal. -/
theorem rel_unique {tc : TyConstrInterp} {o o₁ o₂ : Option SemValue}
    (h₁ : Option.Rel (ValRen boxTy dynamicTy tc) o o₁)
    (h₂ : Option.Rel (ValRen boxTy dynamicTy tc) o o₂) :
    o₁ = o₂ := by
  cases h₁ with
  | none => cases h₂; rfl
  | some h =>
    cases h₂ with
    | some h' => exact congrArg some ((valRen_inj h h').1 rfl)

/-- A value of the original factory of a type the renaming keeps is related to a value of the
pulled-back factory of that type. -/
theorem lift' {t : LMonoTy} (ht : t.hasCon dynamicTy = false)
    (hk : t.renCon boxTy dynamicTy = t) {v : SemValue} (hv : IsOfTy f v t) :
    ∃ v', ValRen boxTy dynamicTy f.model.tcInterp v v' ∧ IsOfTy f' v' t :=
  isOfTy_exists_right hf ht (hk.symm ▸ hv)

end Fix

/-- The fields of a context after a signature map. -/
theorem programFields_sigCtx (a b : String) (on : String → String) (X : UnorderedProgram) :
    programFields (sigCtx a b on X) = (programFields X).map fun (r, d) => (r, sigField a b d) := by
  simp [programFields, sigCtx, List.flatMap_map, List.map_flatMap, sigField, Function.comp_def]

section HasCon

variable {t t' : LMonoTy} (ht : t.hasCon dynamicTy = false) (ht' : t'.hasCon dynamicTy = false)
  (r r' : FieldRef)
include ht

/-- A field identity of a type that mentions no `$Dynamic` mentions none. -/
theorem hasCon_fieldId : (fieldIdT t (fieldConst r t)).hasCon dynamicTy = false := by
  simp [LExpr.hasCon, fieldIdT, apiCall, mkApp, fieldConst, fieldTy, fieldIdTy, LMonoTy.hasCon,
    LMonoTy.hasCon.list, LMonoTy.arrow]
  simpa [dynamicTy] using ht

include ht' in
/-- An equation of field identities of types that mention no `$Dynamic` mentions none. -/
theorem hasCon_fieldIdEq :
    (LExpr.eq Core.coreLoc (fieldIdT t (fieldConst r t)) (fieldIdT t' (fieldConst r' t'))).hasCon
      dynamicTy = false := by
  simp only [LExpr.hasCon, hasCon_fieldId ht, hasCon_fieldId ht', Bool.or_self]

/-- A field write of a type that mentions no `$Dynamic` mentions none. -/
theorem hasCon_writeT :
    (writeT t (apiVar "$h") (apiVar "$o") (fieldConst r t) (apiVar "$w")).hasCon dynamicTy =
      false := by
  simp [LExpr.hasCon, writeT, apiCall, mkApp, apiVar, mkFvar, fieldConst, fieldTy, heapTy, refTy,
    LMonoTy.hasCon, LMonoTy.hasCon.list, LMonoTy.arrow]
  simpa [dynamicTy] using ht

/-- A membership of a field location of a type that mentions no `$Dynamic` mentions none. -/
theorem hasCon_memFid :
    (locsMemT (apiVar "$L") (apiVar "$o") (fieldIdT t (fieldConst r t))).hasCon dynamicTy =
      false := by
  have h := hasCon_fieldId ht r
  simp only [locsMemT, apiCall] at ⊢
  refine hasCon_mkApp (by simp [LExpr.hasCon, locsTy, refTy, fieldIdTy, LMonoTy.hasCon,
    LMonoTy.hasCon.list, LMonoTy.arrow, LMonoTy.bool, dynamicTy]) ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro e (rfl | rfl | rfl)
  · rfl
  · rfl
  · exact h

/-- A frame of a write of a field of a type that mentions no `$Dynamic` mentions none. -/
theorem hasCon_onlyModAt :
    (onlyModifiesT (apiVar "$h") (apiVar "$h'")
      (locsAtT (apiVar "$o") (fieldIdT t (fieldConst r t)))).hasCon dynamicTy = false := by
  have h := hasCon_fieldId ht r
  simp only [onlyModifiesT, apiCall] at ⊢
  refine hasCon_mkApp (by simp [LExpr.hasCon, locsTy, heapTy, LMonoTy.hasCon,
    LMonoTy.hasCon.list, LMonoTy.arrow, LMonoTy.bool, dynamicTy]) ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro e (rfl | rfl | rfl)
  · rfl
  · rfl
  · simp only [locsAtT, apiCall]
    refine hasCon_mkApp (by simp [LExpr.hasCon, locsTy, refTy, fieldIdTy, LMonoTy.hasCon,
      LMonoTy.hasCon.list, LMonoTy.arrow, dynamicTy]) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro e (rfl | rfl)
    · rfl
    · exact h


/-- An element id of a type that mentions no `$Dynamic` mentions none. -/
theorem hasCon_elemId (n : String) : (elemIdT t (apiVar n)).hasCon dynamicTy = false := by
  simp [LExpr.hasCon, elemIdT, fieldIdT, elemT, apiCall, mkApp, apiVar, mkFvar, fieldTy,
    fieldIdTy, LMonoTy.hasCon, LMonoTy.hasCon.list, LMonoTy.arrow]
  simpa [dynamicTy] using ht

/-- A membership of an element location of a type that mentions no `$Dynamic` mentions none. -/
theorem hasCon_memElem :
    (locsMemT (apiVar "$L") (apiVar "$o") (elemIdT t (apiVar "$i"))).hasCon dynamicTy = false := by
  have h := hasCon_elemId ht "$i"
  simp only [locsMemT, apiCall] at ⊢
  refine hasCon_mkApp (by simp [LExpr.hasCon, locsTy, refTy, fieldIdTy, LMonoTy.hasCon,
    LMonoTy.hasCon.list, LMonoTy.arrow, LMonoTy.bool, dynamicTy]) ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro e (rfl | rfl | rfl)
  · rfl
  · rfl
  · exact h

/-- A frame of a write of an element of a type that mentions no `$Dynamic` mentions none. -/
theorem hasCon_onlyModElem :
    (onlyModifiesT (apiVar "$h") (apiVar "$h'")
      (locsAtT (apiVar "$o") (elemIdT t (apiVar "$i")))).hasCon dynamicTy = false := by
  have h := hasCon_elemId ht "$i"
  simp only [onlyModifiesT, apiCall] at ⊢
  refine hasCon_mkApp (by simp [LExpr.hasCon, locsTy, heapTy, LMonoTy.hasCon,
    LMonoTy.hasCon.list, LMonoTy.arrow, LMonoTy.bool, dynamicTy]) ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro e (rfl | rfl | rfl)
  · rfl
  · rfl
  · simp only [locsAtT, apiCall]
    refine hasCon_mkApp (by simp [LExpr.hasCon, locsTy, refTy, fieldIdTy, LMonoTy.hasCon,
      LMonoTy.hasCon.list, LMonoTy.arrow, dynamicTy]) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro e (rfl | rfl)
    · rfl
    · exact h

include ht' in
/-- An equation of element ids of types that mention no `$Dynamic` mentions none. -/
theorem hasCon_elemIdEq :
    (LExpr.eq Core.coreLoc (elemIdT t (apiVar "$i")) (elemIdT t' (apiVar "$j"))).hasCon
      dynamicTy = false := by
  simp only [LExpr.hasCon, hasCon_elemId ht, hasCon_elemId ht', Bool.or_self]

include ht' in
/-- An equation of an element id and a field id of types that mention no `$Dynamic` mentions
none. -/
theorem hasCon_elemFieldEq :
    (LExpr.eq Core.coreLoc (elemIdT t (apiVar "$i")) (fieldIdT t' (fieldConst r t'))).hasCon
      dynamicTy = false := by
  simp only [LExpr.hasCon, hasCon_elemId ht, hasCon_fieldId ht', Bool.or_self]

/-- An equation of the length's id and an element id mentions no `$Dynamic`. -/
theorem hasCon_lengthElemEq :
    (LExpr.eq Core.coreLoc (fieldIdT .int lengthField) (elemIdT t (apiVar "$i"))).hasCon
      dynamicTy = false := by
  simp only [LExpr.hasCon, hasCon_elemId ht, Bool.or_false]
  decide

omit ht in
include ht' in
/-- An equation of the length's id and a field id mentions no `$Dynamic`. -/
theorem hasCon_lengthFieldEq :
    (LExpr.eq Core.coreLoc (fieldIdT .int lengthField) (fieldIdT t' (fieldConst r t'))).hasCon
      dynamicTy = false := by
  simp only [LExpr.hasCon, hasCon_fieldId ht', Bool.or_false]
  decide

end HasCon

namespace CtxRen

variable {Γ Γ' : UnorderedProgram} (hc : CtxRen Γ Γ') {f f' : Fac}
  (hf : FacRen boxTy dynamicTy boxOp f f')
include hc hf

omit hf in
/-- A composite of the output has a composite of the input of its name. -/
theorem comp_of {c' : CompositeDecl} (h : c' ∈ Γ'.composites) :
    ∃ c ∈ Γ.composites, c.name = c'.name := by
  have : c'.name ∈ Γ.composites.map (·.name) := hc.compNames ▸ List.mem_map_of_mem h
  simpa using this

omit hf in
/-- When the output has an array type, so has the input. -/
theorem arrayTys_ne (h : arrayTys Γ' ≠ []) : arrayTys Γ ≠ [] := by
  obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil _ h
  rw [mem_arrayTys] at hu
  have hm : u.renCon boxTy dynamicTy ∈ arrayTysL Γ := hc.arrayTysL_eq ▸ List.mem_map_of_mem hu
  exact List.ne_nil_of_mem (mem_arrayTys.2 hm)

/-- **The references of a lawful model transfer to the output.** -/
theorem refTag (hm : RefTagModel Γ f) : RefTagModel Γ' f' where
  declared n hn := by
    have hn' : refTagNames Γ' = refTagNames Γ := by
      have h := congrArg (List.map fun n => s!"{n}$Tag") hc.compNames
      simp only [List.map_map, Function.comp_def] at h
      simp only [refTagNames, h]
    rw [hn'] at hn
    rw [hf.funcs]
    exact hm.declared n hn
  tagsDistinct c' hc' d' hd' hne := by
    obtain ⟨c, hcm, hcn⟩ := hc.comp_of hc'
    obtain ⟨d, hdm, hdn⟩ := hc.comp_of hd'
    have h := hm.tagsDistinct c hcm d hdm (by rwa [hcn, hdn])
    rw [hcn, hdn] at h
    refine (fails_fix hf bindsRen_nil ?_ ?_).1 h
    · simp [← hcn, ← hdn, renSig_tagConst (hc.boxNames c hcm).1,
        renSig_tagConst (hc.boxNames d hdm).1]
    · simp [LExpr.hasCon, tagConst, tagTy, LMonoTy.hasCon, LMonoTy.hasCon.list, dynamicTy]
  arrayTagsDistinct t t' hne := by
    have h := hm.arrayTagsDistinct (boxSwapTy t) (boxSwapTy t') fun e => hne (boxSwapTy_inj e)
    refine (apiFails_ren box_reserved hf bindsRen_nil
      (e := .eq Core.coreLoc (arrayTagT t) (arrayTagT t')) ?_).1 ?_
    · simp [LExpr.hasCon, arrayTagT, tagTy, LMonoTy.hasCon, LMonoTy.hasCon.list, dynamicTy]
    · simpa [renSig_arrayTagT] using h
  arrayTagsNotClass hne t c' hc' := by
    obtain ⟨c, hcm, hcn⟩ := hc.comp_of hc'
    have h := hm.arrayTagsNotClass (hc.arrayTys_ne hne) (boxSwapTy t) c hcm
    refine (apiFails_ren box_reserved hf bindsRen_nil
      (e := .eq Core.coreLoc (arrayTagT t) (tagConst c'.name)) ?_).1 ?_
    · simp [LExpr.hasCon, arrayTagT, tagConst, tagTy, LMonoTy.hasCon, LMonoTy.hasCon.list,
        dynamicTy]
    · simpa [← hcn, renSig_arrayTagT, renSig_tagConst (hc.boxNames c hcm).1] using h

omit hf in
/-- **A field of the output is one of the input**, whose erased type is the output's renamed
back, and whose constant reads back as itself. -/
theorem programField' {r : FieldRef} {d' : FieldDecl} (h : (r, d') ∈ programFields Γ') :
    ∃ d, (r, d) ∈ programFields Γ ∧
      fieldMonoTy Γ d = (fieldMonoTy Γ' d').renCon boxTy dynamicTy ∧
      (fieldMonoTy Γ' d').hasCon dynamicTy = false ∧
      boxOp (fieldConstName r) = fieldConstName r := by
  have hm : (r, sigField boxTy dynamicTy d') ∈ programFields (sigCtx boxTy dynamicTy boxOp Γ') := by
    rw [programFields_sigCtx]
    exact List.mem_map_of_mem
      (f := fun (x : FieldRef × FieldDecl) => (x.1, sigField boxTy dynamicTy x.2)) h
  rw [hc.readBack, programFields_sigCtx] at hm
  obtain ⟨⟨r₀, d⟩, hd, he⟩ := List.mem_map.1 hm
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, he⟩ := he
  have hdyn : (fieldDeclTy d').hasCon dynamicTy = false := by
    simp only [programFields, List.mem_flatMap, List.mem_map, Prod.mk.injEq] at h
    obtain ⟨c', hc', fd, hfd, -, rfl⟩ := h
    have := hc.fieldsDyn c' hc' fd hfd
    rcases fd with ⟨n, ⟨vs, t⟩⟩
    exact this
  refine ⟨d, hd, ?_, ?_, ?_⟩
  · have ht := congrArg fieldDeclTy he
    simp only [fieldDeclTy_sig, sigTy, LMonoTy.renCon_self] at ht
    rw [fieldMonoTy_eq, fieldMonoTy_eq, ht, hc.eraseMono hdyn]
  · rw [fieldMonoTy_eq]
    exact hasCon_eraseMono (by decide) hc.constrainedDyn hdyn
  · simp only [programFields, List.mem_flatMap, List.mem_map, Prod.mk.injEq] at hd
    obtain ⟨c, hcm, fd, hfd, rfl, rfl⟩ := hd
    exact (hc.boxNames c hcm).2 fd hfd

/-- A heap related to a closed heap of the output is closed. -/
theorem heapClosed_back {h h' : SemValue} (hh : ValRen boxTy dynamicTy f.model.tcInterp h h')
    (hcl : HeapClosed Γ' f' h') : HeapClosed Γ f h := by
  refine ⟨fun r d hr o w ho hw => ?_, fun t ht o i w ho hi hw => ?_⟩
  · obtain ⟨d', hd', hty, hnd, hnm⟩ := hc.findField hr
    obtain ⟨o', ho', ho₀'⟩ := lift' hf (t := refTy) (by decide) (by decide) ho
    have hrel := apiEval_ren box_reserved hf (.two "$h" "$o" hh ho') (hasCon_readT hnd r)
    simp only [renSig_readT, renSig_apiVar, renSig_fieldConst _ hnm, ← hty, hw] at hrel
    rcases option_rel_cases hrel with ⟨h1, -⟩ | ⟨w₁, w', h1, h2, hw'⟩
    · cases h1
    cases h1
    exact (safeRef_ren hf hh hw').2 (hcl.1 r d' hd' o' w' ho₀' h2)
  · obtain ⟨t', ht', rfl⟩ := hc.elemTys_back t ht
    obtain ⟨hnd, -⟩ := hc.elemTys_rel t' ht'
    obtain ⟨o', ho', ho₀'⟩ := lift' hf (t := refTy) (by decide) (by decide) ho
    obtain ⟨i', hi', hi₀'⟩ := lift' hf (t := .int) (by decide) (by decide) hi
    have hrel := apiEval_ren box_reserved hf (.three "$h" "$o" "$i" hh ho' hi')
      (hasCon_elemReadT hnd)
    simp only [renSig_elemReadT, hw] at hrel
    rcases option_rel_cases hrel with ⟨h1, -⟩ | ⟨w₁, w', h1, h2, hw'⟩
    · cases h1
    cases h1
    exact (safeRef_ren hf hh hw').2 (hcl.2 t' ht' o' i' w' ho₀' hi₀' h2)

/-- A closed heap is related to a closed heap of the output. -/
theorem heapClosed_iff {h h' : SemValue} (hh : ValRen boxTy dynamicTy f.model.tcInterp h h') :
    HeapClosed Γ f h ↔ HeapClosed Γ' f' h' :=
  ⟨heapClosed_ren hf (fun _ _ hr => hc.findField' hr) hc.elemTys_rel hh, hc.heapClosed_back hf hh⟩

omit hc in
/-- An operator named and typed like Boolean ones interprets alike. -/
theorem op_bool {n : String} (hn : n.toList.take 4 ≠ "$Box".toList)
    (hn' : n.toList.take 10 ≠ "Array$Tag$".toList) {s : LSort}
    (hs : s.renCon boxTy dynamicTy = s) :
    HEq (f'.model.opInterp n s) (f.model.opInterp n s) := by
  have h := hf.model.op n s
  rwa [boxOp_eq_self hn hn', hs] at h

/-- **The heap API of a lawful model transfers to the output.** -/
theorem heapApi (hm : HeapApiModel Γ f) : HeapApiModel Γ' f' where
  declared n hn := by
    have hpf : (programFields Γ').map (fun x => fieldConstName x.1) =
        (programFields Γ).map (fun x => fieldConstName x.1) := by
      have h := congrArg (List.map fun x : FieldRef × FieldDecl => fieldConstName x.1)
        (programFields_sigCtx boxTy dynamicTy boxOp Γ')
      rw [hc.readBack, programFields_sigCtx] at h
      simpa [List.map_map, Function.comp_def] using h.symm
    have he : ∀ X, (arrayTys X).isEmpty = (arrayTysL X).isEmpty := fun X => by
      rw [Bool.eq_iff_iff, List.isEmpty_iff, List.isEmpty_iff, List.eq_nil_iff_forall_not_mem,
        List.eq_nil_iff_forall_not_mem]
      exact forall_congr' fun u => not_congr mem_arrayTys
    have hn' : heapApiNames Γ' = heapApiNames Γ := by
      simp only [heapApiNames, hpf, he, ← hc.arrayTysL_eq, List.isEmpty_map]
    rw [hn'] at hn
    rw [hf.funcs]
    exact hm.declared n hn
  memNone o' k' ho' hk' := by
    obtain ⟨o, ho, ho₀⟩ := lift hf (t := refTy) (by decide) (by decide) ho'
    obtain ⟨k, hk, hk₀⟩ := lift hf (t := fieldIdTy) (by decide) (by decide) hk'
    exact (fails_fix hf (.two "$o" "$k" ho hk) (by simp) (by decide)).1 (hm.memNone o k ho₀ hk₀)
  nullNotAllocated h' hh' := by
    obtain ⟨h, hh, hh₀⟩ := lift hf (t := heapTy) (by decide) (by decide) hh'
    exact (fails_fix hf (.one "$h" hh) (by simp) (by decide)).1 (hm.nullNotAllocated h hh₀)
  grows h0' h1' h0t h1t := by
    obtain ⟨h0, hr0, h0₀⟩ := lift hf (t := heapTy) (by decide) (by decide) h0t
    obtain ⟨h1, hr1, h1₀⟩ := lift hf (t := heapTy) (by decide) (by decide) h1t
    rw [← holds_fix hf (.two "$h" "$h'" hr0 hr1) (by simp) (by decide), hm.grows h0 h1 h0₀ h1₀]
    constructor
    · intro hg o' ho' ha'
      obtain ⟨o, ho, ho₀⟩ := lift hf (t := refTy) (by decide) (by decide) ho'
      exact (holds_fix hf (.two "$h" "$o" hr1 ho) (by simp) (by decide)).1
        (hg o ho₀ ((holds_fix hf (.two "$h" "$o" hr0 ho) (by simp) (by decide)).2 ha'))
    · intro hg o ho ha
      obtain ⟨o', ho', ho₀'⟩ := lift' hf (t := refTy) (by decide) (by decide) ho
      exact (holds_fix hf (.two "$h" "$o" hr1 ho') (by simp) (by decide)).2
        (hg o' ho₀' ((holds_fix hf (.two "$h" "$o" hr0 ho') (by simp) (by decide)).1 ha))
  onlyModifiesRefl h' L' hh' hL' := by
    obtain ⟨h, hh, hh₀⟩ := lift hf (t := heapTy) (by decide) (by decide) hh'
    obtain ⟨L, hL, hL₀⟩ := lift hf (t := locsTy) (by decide) (by decide) hL'
    exact (holds_fix hf (.three "$h" "$h'" "$L" hh hh hL) (by simp) (by decide)).1
      (hm.onlyModifiesRefl h L hh₀ hL₀)
  onlyModifiesTrans h0' h1' h2' L' M' t0 t1 t2 tL tM hA hB hsub := by
    obtain ⟨h0, r0, t0'⟩ := lift hf (t := heapTy) (by decide) (by decide) t0
    obtain ⟨h1, r1, t1'⟩ := lift hf (t := heapTy) (by decide) (by decide) t1
    obtain ⟨h2, r2, t2'⟩ := lift hf (t := heapTy) (by decide) (by decide) t2
    obtain ⟨L, rL, tL'⟩ := lift hf (t := locsTy) (by decide) (by decide) tL
    obtain ⟨M, rM, tM'⟩ := lift hf (t := locsTy) (by decide) (by decide) tM
    refine (holds_fix hf (.three "$h" "$h'" "$L" r0 r2 rL) (by simp) (by decide)).1
      (hm.onlyModifiesTrans h0 h1 h2 L M t0' t1' t2' tL' tM'
        ((holds_fix hf (.three "$h" "$h'" "$L" r0 r1 rL) (by simp) (by decide)).2 hA)
        ((holds_fix hf (.three "$h" "$h'" "$L" r1 r2 rM) (by simp) (by decide)).2 hB)
        fun o k ho hk hmem => ?_)
    obtain ⟨o', ro, ho'⟩ := lift' hf (t := refTy) (by decide) (by decide) ho
    obtain ⟨k', rk, hk'⟩ := lift' hf (t := fieldIdTy) (by decide) (by decide) hk
    exact (holds_fix hf (.three "$L" "$o" "$k" rL ro rk) (by simp) (by decide)).2
      (hsub o' k' ho' hk'
        ((holds_fix hf (.three "$L" "$o" "$k" rM ro rk) (by simp) (by decide)).1 hmem))
  memAt p' j' o' k' tp tj to tk := by
    obtain ⟨p, rp, tp'⟩ := lift hf (t := refTy) (by decide) (by decide) tp
    obtain ⟨j, rj, tj'⟩ := lift hf (t := fieldIdTy) (by decide) (by decide) tj
    obtain ⟨o, ro, to'⟩ := lift hf (t := refTy) (by decide) (by decide) to
    obtain ⟨k, rk, tk'⟩ := lift hf (t := fieldIdTy) (by decide) (by decide) tk
    rw [← holds_fix hf (BindsRen.four rp rj ro rk) (by simp) (by decide),
      ← holds_fix hf (.two "$p" "$o" rp ro) (by simp) (by decide),
      ← holds_fix hf (.two "$j" "$k" rj rk) (by simp) (by decide)]
    exact hm.memAt p j o k tp' tj' to' tk'
  memObject p' o' k' tp to tk := by
    obtain ⟨p, rp, tp'⟩ := lift hf (t := refTy) (by decide) (by decide) tp
    obtain ⟨o, ro, to'⟩ := lift hf (t := refTy) (by decide) (by decide) to
    obtain ⟨k, rk, tk'⟩ := lift hf (t := fieldIdTy) (by decide) (by decide) tk
    rw [← holds_fix hf (.three "$p" "$o" "$k" rp ro rk) (by simp) (by decide),
      ← holds_fix hf (.two "$p" "$o" rp ro) (by simp) (by decide)]
    exact hm.memObject p o k tp' to' tk'
  fieldIdsDistinct r d' hr r'' d'' hr'' hne := by
    obtain ⟨d, hd, hty, hnd, hnm⟩ := hc.programField' hr
    obtain ⟨e, he, hty', hnd', hnm'⟩ := hc.programField' hr''
    have h := hm.fieldIdsDistinct r d hd r'' e he hne
    refine (apiFails_ren box_reserved hf bindsRen_nil (hasCon_fieldIdEq hnd hnd' r r'')).1 ?_
    simpa [renSig_fieldConst _ hnm, renSig_fieldConst _ hnm', ← hty, ← hty'] using h
  frame r d' hr h0' h1' L' o' t0 t1 tL to hA hB := by
    obtain ⟨d, hd, hty, hnd, hnm⟩ := hc.programField' hr
    obtain ⟨h0, r0, t0'⟩ := lift hf (t := heapTy) (by decide) (by decide) t0
    obtain ⟨h1, r1, t1'⟩ := lift hf (t := heapTy) (by decide) (by decide) t1
    obtain ⟨L, rL, tL'⟩ := lift hf (t := locsTy) (by decide) (by decide) tL
    obtain ⟨o, ro, to'⟩ := lift hf (t := refTy) (by decide) (by decide) to
    have hA' := (holds_fix hf (.three "$h" "$h'" "$L" r0 r1 rL) (by simp) (by decide)).2 hA
    have hB' := (apiFails_ren box_reserved hf (.two "$L" "$o" rL ro) (hasCon_memFid hnd r)).2 hB
    simp only [renSig_locsMemT, renSig_apiVar, renSig_fieldIdT, renSig_fieldConst _ hnm,
      ← hty] at hB'
    have h := hm.frame r d hd h0 h1 L o t0' t1' tL' to' hA' hB'
    have e1 := apiEval_ren box_reserved hf (.two "$h" "$o" r1 ro) (hasCon_readT hnd r)
    have e0 := apiEval_ren box_reserved hf (.two "$h" "$o" r0 ro) (hasCon_readT hnd r)
    simp only [renSig_readT, renSig_apiVar, renSig_fieldConst _ hnm, ← hty] at e1 e0
    rw [h] at e1
    exact rel_unique e1 e0
  readWriteSame r d' hr h' o' w' h'' th to tw hw := by
    obtain ⟨d, hd, hty, hnd, hnm⟩ := hc.programField' hr
    obtain ⟨h, rh, th'⟩ := lift hf (t := heapTy) (by decide) (by decide) th
    obtain ⟨o, ro, to'⟩ := lift hf (t := refTy) (by decide) (by decide) to
    obtain ⟨w, rw', tw'⟩ := isOfTy_exists_left hf hnd tw
    rw [← hty] at tw'
    have ew := apiEval_ren box_reserved hf (.three "$h" "$o" "$w" rh ro rw') (hasCon_writeT hnd r)
    simp only [renSig_writeT, renSig_apiVar, renSig_fieldConst _ hnm, ← hty, hw] at ew
    rcases option_rel_cases ew with ⟨-, h2⟩ | ⟨h₀, h₀', h1, h2, rh₀⟩
    · cases h2
    cases h2
    have h := hm.readWriteSame r d hd h o w h₀ th' to' tw' h1
    have er := apiEval_ren box_reserved hf (.two "$h" "$o" rh₀ ro) (hasCon_readT hnd r)
    simp only [renSig_readT, renSig_apiVar, renSig_fieldConst _ hnm, ← hty, h] at er
    rcases option_rel_cases er with ⟨h3, -⟩ | ⟨w₁, w'', h3, h4, rw''⟩
    · cases h3
    cases h3
    rw [h4, (valRen_inj rw'' rw').1 rfl]
  writeOnlyModifies r d' hr h' o' w' h'' th to tw hw := by
    obtain ⟨d, hd, hty, hnd, hnm⟩ := hc.programField' hr
    obtain ⟨h, rh, th'⟩ := lift hf (t := heapTy) (by decide) (by decide) th
    obtain ⟨o, ro, to'⟩ := lift hf (t := refTy) (by decide) (by decide) to
    obtain ⟨w, rw', tw'⟩ := isOfTy_exists_left hf hnd tw
    rw [← hty] at tw'
    have ew := apiEval_ren box_reserved hf (.three "$h" "$o" "$w" rh ro rw') (hasCon_writeT hnd r)
    simp only [renSig_writeT, renSig_apiVar, renSig_fieldConst _ hnm, ← hty, hw] at ew
    rcases option_rel_cases ew with ⟨-, h2⟩ | ⟨h₀, h₀', h1, h2, rh₀⟩
    · cases h2
    cases h2
    have h := hm.writeOnlyModifies r d hd h o w h₀ th' to' tw' h1
    refine (apiHolds_ren box_reserved hf (.three "$h" "$h'" "$o" rh rh₀ ro)
      (hasCon_onlyModAt hnd r)).1 ?_
    simpa [renSig_fieldConst _ hnm, ← hty] using h
  writeKeepsAllocated r d' hr h' o' w' h'' p' th to tw tp hw := by
    obtain ⟨d, hd, hty, hnd, hnm⟩ := hc.programField' hr
    obtain ⟨h, rh, th'⟩ := lift hf (t := heapTy) (by decide) (by decide) th
    obtain ⟨o, ro, to'⟩ := lift hf (t := refTy) (by decide) (by decide) to
    obtain ⟨p, rp, tp'⟩ := lift hf (t := refTy) (by decide) (by decide) tp
    obtain ⟨w, rw', tw'⟩ := isOfTy_exists_left hf hnd tw
    rw [← hty] at tw'
    have ew := apiEval_ren box_reserved hf (.three "$h" "$o" "$w" rh ro rw') (hasCon_writeT hnd r)
    simp only [renSig_writeT, renSig_apiVar, renSig_fieldConst _ hnm, ← hty, hw] at ew
    rcases option_rel_cases ew with ⟨-, h2⟩ | ⟨h₀, h₀', h1, h2, rh₀⟩
    · cases h2
    cases h2
    have h := hm.writeKeepsAllocated r d hd h o w h₀ p th' to' tw' tp' h1
    have e1 := apiEval_ren box_reserved hf (.two "$h" "$o" rh₀ rp)
      (e := allocatedT (apiVar "$h") (apiVar "$o")) (by decide)
    have e0 := apiEval_ren box_reserved hf (.two "$h" "$o" rh rp)
      (e := allocatedT (apiVar "$h") (apiVar "$o")) (by decide)
    simp only [renSig_allocatedT, renSig_apiVar] at e1 e0
    rw [h] at e1
    exact rel_unique e1 e0
  elemFrame t' ht' h0' h1' L' o' i' t0 t1 tL to ti hA hB := by
    obtain ⟨hnd, hmem⟩ := hc.elemTys_rel t' ht'
    obtain ⟨h0, r0, t0'⟩ := lift hf (t := heapTy) (by decide) (by decide) t0
    obtain ⟨h1, r1, t1'⟩ := lift hf (t := heapTy) (by decide) (by decide) t1
    obtain ⟨L, rL, tL'⟩ := lift hf (t := locsTy) (by decide) (by decide) tL
    obtain ⟨o, ro, to'⟩ := lift hf (t := refTy) (by decide) (by decide) to
    obtain ⟨i, ri, ti'⟩ := lift hf (t := .int) (by decide) (by decide) ti
    have hA' := (holds_fix hf (.three "$h" "$h'" "$L" r0 r1 rL) (by simp) (by decide)).2 hA
    have hB' := (apiFails_ren box_reserved hf (.three "$L" "$o" "$i" rL ro ri)
      (hasCon_memElem hnd)).2 hB
    simp only [renSig_locsMemT, renSig_apiVar, elemIdT, renSig_fieldIdT, renSig_elemT] at hB'
    have h := hm.elemFrame _ hmem h0 h1 L o i t0' t1' tL' to' ti' hA' hB'
    have e1 := apiEval_ren box_reserved hf (.three "$h" "$o" "$i" r1 ro ri) (hasCon_elemReadT hnd)
    have e0 := apiEval_ren box_reserved hf (.three "$h" "$o" "$i" r0 ro ri) (hasCon_elemReadT hnd)
    simp only [renSig_elemReadT] at e1 e0
    rw [h] at e1
    exact rel_unique e1 e0
  elemReadWriteSame t' ht' h' o' i' w' h'' th to ti tw hw := by
    obtain ⟨hnd, hmem⟩ := hc.elemTys_rel t' ht'
    obtain ⟨h, rh, th'⟩ := lift hf (t := heapTy) (by decide) (by decide) th
    obtain ⟨o, ro, to'⟩ := lift hf (t := refTy) (by decide) (by decide) to
    obtain ⟨i, ri, ti'⟩ := lift hf (t := .int) (by decide) (by decide) ti
    obtain ⟨w, rw', tw'⟩ := isOfTy_exists_left hf hnd tw
    have ew := apiEval_ren box_reserved hf
      (BindsRen.four (n := "$h") (m := "$o") (k := "$i") (l := "$w") rh ro ri rw')
      (hasCon_elemWriteT hnd)
    simp only [renSig_elemWriteT, hw] at ew
    rcases option_rel_cases ew with ⟨-, h2⟩ | ⟨h₀, h₀', h1, h2, rh₀⟩
    · cases h2
    cases h2
    have h := hm.elemReadWriteSame _ hmem h o i w h₀ th' to' ti' tw' h1
    have er := apiEval_ren box_reserved hf (.three "$h" "$o" "$i" rh₀ ro ri) (hasCon_elemReadT hnd)
    simp only [renSig_elemReadT, h] at er
    rcases option_rel_cases er with ⟨h3, -⟩ | ⟨w₁, w'', h3, h4, rw''⟩
    · cases h3
    cases h3
    rw [h4, (valRen_inj rw'' rw').1 rfl]
  elemWriteOnlyModifies t' ht' h' o' i' w' h'' th to ti tw hw := by
    obtain ⟨hnd, hmem⟩ := hc.elemTys_rel t' ht'
    obtain ⟨h, rh, th'⟩ := lift hf (t := heapTy) (by decide) (by decide) th
    obtain ⟨o, ro, to'⟩ := lift hf (t := refTy) (by decide) (by decide) to
    obtain ⟨i, ri, ti'⟩ := lift hf (t := .int) (by decide) (by decide) ti
    obtain ⟨w, rw', tw'⟩ := isOfTy_exists_left hf hnd tw
    have ew := apiEval_ren box_reserved hf
      (BindsRen.four (n := "$h") (m := "$o") (k := "$i") (l := "$w") rh ro ri rw')
      (hasCon_elemWriteT hnd)
    simp only [renSig_elemWriteT, hw] at ew
    rcases option_rel_cases ew with ⟨-, h2⟩ | ⟨h₀, h₀', h1, h2, rh₀⟩
    · cases h2
    cases h2
    have h := hm.elemWriteOnlyModifies _ hmem h o i w h₀ th' to' ti' tw' h1
    refine (apiHolds_ren box_reserved hf
      (BindsRen.four (n := "$h") (m := "$h'") (k := "$o") (l := "$i") rh rh₀ ro ri)
      (hasCon_onlyModElem hnd)).1 ?_
    simpa [elemIdT] using h
  elemWriteKeepsAllocated t' ht' h' o' i' w' h'' p' th to ti tw tp hw := by
    obtain ⟨hnd, hmem⟩ := hc.elemTys_rel t' ht'
    obtain ⟨h, rh, th'⟩ := lift hf (t := heapTy) (by decide) (by decide) th
    obtain ⟨o, ro, to'⟩ := lift hf (t := refTy) (by decide) (by decide) to
    obtain ⟨i, ri, ti'⟩ := lift hf (t := .int) (by decide) (by decide) ti
    obtain ⟨p, rp, tp'⟩ := lift hf (t := refTy) (by decide) (by decide) tp
    obtain ⟨w, rw', tw'⟩ := isOfTy_exists_left hf hnd tw
    have ew := apiEval_ren box_reserved hf
      (BindsRen.four (n := "$h") (m := "$o") (k := "$i") (l := "$w") rh ro ri rw')
      (hasCon_elemWriteT hnd)
    simp only [renSig_elemWriteT, hw] at ew
    rcases option_rel_cases ew with ⟨-, h2⟩ | ⟨h₀, h₀', h1, h2, rh₀⟩
    · cases h2
    cases h2
    have h := hm.elemWriteKeepsAllocated _ hmem h o i w h₀ p th' to' ti' tw' tp' h1
    have e1 := apiEval_ren box_reserved hf (.two "$h" "$o" rh₀ rp)
      (e := allocatedT (apiVar "$h") (apiVar "$o")) (by decide)
    have e0 := apiEval_ren box_reserved hf (.two "$h" "$o" rh rp)
      (e := allocatedT (apiVar "$h") (apiVar "$o")) (by decide)
    simp only [renSig_allocatedT, renSig_apiVar] at e1 e0
    rw [h] at e1
    exact rel_unique e1 e0
  elemIdsDistinct t' ht' u' hu' i' j' ti tj hne := by
    obtain ⟨hnd, hmem⟩ := hc.elemTys_rel t' ht'
    obtain ⟨hnd', hmem'⟩ := hc.elemTys_rel u' hu'
    obtain ⟨i, ri, ti'⟩ := lift hf (t := .int) (by decide) (by decide) ti
    obtain ⟨j, rj, tj'⟩ := lift hf (t := .int) (by decide) (by decide) tj
    have hne' : t'.renCon boxTy dynamicTy ≠ u'.renCon boxTy dynamicTy ∨ i ≠ j := by
      rcases hne with h | h
      · refine .inl fun e => h (boxSwapTy_inj ?_)
        rwa [boxSwapTy_eq_renCon _ hnd, boxSwapTy_eq_renCon _ hnd']
      · exact .inr fun e => h ((valRen_inj ri rj).1 e)
    have h := hm.elemIdsDistinct _ hmem _ hmem' i j ti' tj' hne'
    refine (apiFails_ren box_reserved hf (.two "$i" "$j" ri rj) (hasCon_elemIdEq hnd hnd')).1 ?_
    simpa [elemIdT] using h
  elemFieldIdsDistinct t' ht' r d' hr i' ti := by
    obtain ⟨hnd, hmem⟩ := hc.elemTys_rel t' ht'
    obtain ⟨d, hd, hty, hnd', hnm⟩ := hc.programField' hr
    obtain ⟨i, ri, ti'⟩ := lift hf (t := .int) (by decide) (by decide) ti
    have h := hm.elemFieldIdsDistinct _ hmem r d hd i ti'
    refine (apiFails_ren box_reserved hf (.one "$i" ri) (hasCon_elemFieldEq hnd hnd' r)).1 ?_
    simpa [elemIdT, renSig_fieldConst _ hnm, ← hty] using h
  lengthFrame hne h0' h1' L' o' t0 t1 tL to hA hB := by
    obtain ⟨h0, r0, t0'⟩ := lift hf (t := heapTy) (by decide) (by decide) t0
    obtain ⟨h1, r1, t1'⟩ := lift hf (t := heapTy) (by decide) (by decide) t1
    obtain ⟨L, rL, tL'⟩ := lift hf (t := locsTy) (by decide) (by decide) tL
    obtain ⟨o, ro, to'⟩ := lift hf (t := refTy) (by decide) (by decide) to
    have hA' := (holds_fix hf (.three "$h" "$h'" "$L" r0 r1 rL) (by simp) (by decide)).2 hA
    have hB' := (fails_fix hf (.two "$L" "$o" rL ro) (by simp) (by decide)).2 hB
    have h := hm.lengthFrame (hc.arrayTys_ne hne) h0 h1 L o t0' t1' tL' to' hA' hB'
    have e1 := apiEval_ren box_reserved hf (.two "$h" "$o" r1 ro) (e := lengthReadT) (by decide)
    have e0 := apiEval_ren box_reserved hf (.two "$h" "$o" r0 ro) (e := lengthReadT) (by decide)
    simp only [renSig_lengthReadT] at e1 e0
    rw [h] at e1
    exact rel_unique e1 e0
  lengthStable hne h0' h1' o' t0 t1 to ha0 ha1 := by
    obtain ⟨h0, r0, t0'⟩ := lift hf (t := heapTy) (by decide) (by decide) t0
    obtain ⟨h1, r1, t1'⟩ := lift hf (t := heapTy) (by decide) (by decide) t1
    obtain ⟨o, ro, to'⟩ := lift hf (t := refTy) (by decide) (by decide) to
    have h := hm.lengthStable (hc.arrayTys_ne hne) h0 h1 o t0' t1' to'
      ((holds_fix hf (.two "$h" "$o" r0 ro) (by simp) (by decide)).2 ha0)
      ((holds_fix hf (.two "$h" "$o" r1 ro) (by simp) (by decide)).2 ha1)
    have e1 := apiEval_ren box_reserved hf (.two "$h" "$o" r1 ro) (e := lengthReadT) (by decide)
    have e0 := apiEval_ren box_reserved hf (.two "$h" "$o" r0 ro) (e := lengthReadT) (by decide)
    simp only [renSig_lengthReadT] at e1 e0
    rw [h] at e1
    exact rel_unique e1 e0
  lengthIdDistinct hne := by
    obtain ⟨hl1, hl2⟩ := hm.lengthIdDistinct (hc.arrayTys_ne hne)
    refine ⟨fun r d' hr => ?_, fun t' ht' i' ti => ?_⟩
    · obtain ⟨d, hd, hty, hnd, hnm⟩ := hc.programField' hr
      refine (apiFails_ren box_reserved hf bindsRen_nil (hasCon_lengthFieldEq hnd r)).1 ?_
      simpa [renSig_fieldConst _ hnm, ← hty] using hl1 r d hd
    · obtain ⟨hnd, hmem⟩ := hc.elemTys_rel t' ht'
      obtain ⟨i, ri, ti'⟩ := lift hf (t := .int) (by decide) (by decide) ti
      refine (apiFails_ren box_reserved hf (.one "$i" ri) (hasCon_lengthElemEq hnd)).1 ?_
      simpa [elemIdT] using hl2 _ hmem i ti'
  boolNot a := by
    have h := op_bool hf (n := "Bool.Not") (by decide) (by decide) (s := LSort.mkArrow .bool [.bool]) rfl
    rw [show f'.model.opInterp "Bool.Not" (LSort.mkArrow .bool [.bool]) =
      f.model.opInterp "Bool.Not" (LSort.mkArrow .bool [.bool]) from eq_of_heq h]
    exact hm.boolNot a
  boolOr a b := by
    have h := op_bool hf (n := "Bool.Or") (by decide) (by decide) (s := LSort.mkArrow .bool [.bool, .bool]) rfl
    rw [show f'.model.opInterp "Bool.Or" (LSort.mkArrow .bool [.bool, .bool]) =
      f.model.opInterp "Bool.Or" (LSort.mkArrow .bool [.bool, .bool]) from eq_of_heq h]
    exact hm.boolOr a b
  boolImplies a b := by
    have h := op_bool hf (n := "Bool.Implies") (by decide) (by decide)
      (s := LSort.mkArrow .bool [.bool, .bool]) rfl
    rw [show f'.model.opInterp "Bool.Implies" (LSort.mkArrow .bool [.bool, .bool]) =
      f.model.opInterp "Bool.Implies" (LSort.mkArrow .bool [.bool, .bool]) from eq_of_heq h]
    exact hm.boolImplies a b
  closed h' th := by
    obtain ⟨h, rh, th'⟩ := lift hf (t := heapTy) (by decide) (by decide) th
    rw [← holds_fix hf (.one "$h" rh) (by simp) (by decide), hm.closed h th',
      hc.heapClosed_iff hf rh]
  compositeIso := by
    have hm := hm.compositeIso
    have ref {o : SemValue} {o' : SemValue} (ro : ValRen boxTy dynamicTy f.model.tcInterp o o') :
        Option.Rel (ValRen boxTy dynamicTy f.model.tcInterp)
          (apiEval f [("$o", o)] (refOfCompositeT (apiVar "$o")))
          (apiEval f' [("$o", o')] (refOfCompositeT (apiVar "$o"))) := by
      simpa using apiEval_ren box_reserved hf (.one "$o" ro)
        (e := refOfCompositeT (apiVar "$o")) (by decide)
    refine ⟨fun o' ho' => ?_, fun o₁' o₂' r' h₁ h₂ => ?_, fun r' hr' hn' => ?_,
      fun o' r' h => ?_⟩
    · obtain ⟨o, ro, ho₀⟩ := lift hf (t := compositeTy) (by decide) (by decide) ho'
      obtain ⟨r, hr, hrt, hn⟩ := hm.total o ho₀
      have e1 := ref ro
      rw [show apiEval f [("$o", o)] (refOfCompositeT (apiVar "$o")) = some r from hr] at e1
      rcases option_rel_cases e1 with ⟨h1, -⟩ | ⟨w, r', h1, h2, hw⟩
      · cases h1
      cases h1
      exact ⟨r', h2, (isOfTy_ren hf hw (t := refTy) (by decide)).1 (by rwa [renCon_refTy]),
        (fails_fix hf (.one "$o" hw) (by simp) (by decide)).1 hn⟩
    · obtain ⟨o₁, r1, -⟩ := lift hf (t := compositeTy) (by decide) (by decide)
        (HeapExplicit.compositeRef_isComposite h₁)
      obtain ⟨o₂, r2, -⟩ := lift hf (t := compositeTy) (by decide) (by decide)
        (HeapExplicit.compositeRef_isComposite h₂)
      have e1 := ref r1
      have e2 := ref r2
      rw [show apiEval f' [("$o", o₁')] (refOfCompositeT (apiVar "$o")) = some r' from h₁] at e1
      rw [show apiEval f' [("$o", o₂')] (refOfCompositeT (apiVar "$o")) = some r' from h₂] at e2
      rcases option_rel_cases e1 with ⟨-, h1⟩ | ⟨w₁, _, h1, h1', hw₁⟩
      · cases h1
      rcases option_rel_cases e2 with ⟨-, h2⟩ | ⟨w₂, _, h2, h2', hw₂⟩
      · cases h2
      cases h1'
      cases h2'
      obtain rfl := (valRen_inj hw₁ hw₂).2 rfl
      exact (valRen_inj r1 r2).1 (hm.inj o₁ o₂ w₁ h1 h2)
    · obtain ⟨r, rr, hr₀⟩ := lift hf (t := refTy) (by decide) (by decide) hr'
      obtain ⟨o, ho, hco⟩ := hm.onto r hr₀
        ((fails_fix hf (.one "$o" rr) (by simp) (by decide)).2 hn')
      obtain ⟨o', ro, ho'⟩ := lift' hf (t := compositeTy) (by decide) (by decide) ho
      have e1 := ref ro
      rw [show apiEval f [("$o", o)] (refOfCompositeT (apiVar "$o")) = some r from hco] at e1
      rcases option_rel_cases e1 with ⟨h1, -⟩ | ⟨w, r₁, h1, h2, hw⟩
      · cases h1
      cases h1
      exact ⟨o', ho', h2.trans (congrArg some ((valRen_inj hw rr).1 rfl))⟩
    · obtain ⟨o, ro, -⟩ := lift hf (t := compositeTy) (by decide) (by decide)
        (HeapExplicit.compositeRef_isComposite h)
      have e1 := ref ro
      rw [show apiEval f' [("$o", o')] (refOfCompositeT (apiVar "$o")) = some r' from h] at e1
      rcases option_rel_cases e1 with ⟨-, h1⟩ | ⟨r, _, h1, h1', hr⟩
      · cases h1
      cases h1'
      exact (holds_fix hf (.two "$o" "$r" ro hr) (by
        simp (disch := decide) [compositeTagT, renSig_apiCall, boxOp_eq_self, renCon_compositeTy,
          renCon_tagTy])
        (by decide)).1 (hm.tag o r h1)

end CtxRen

end

end Cortex.LowerDynamic
