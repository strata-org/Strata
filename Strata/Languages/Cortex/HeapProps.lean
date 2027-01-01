/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.LangDef
import all Strata.Languages.Cortex.Semantics
import Std.Data.String.ToNat
import all Strata.DL.Lambda.Factory
import all Strata.DL.Lambda.IntBoolFactory
import all Strata.DL.Lambda.LConstData
import all Strata.DL.Lambda.Denote.LExprDenote

/-! # Properties of the relation's heap

The laws of a lawful heap API model (`HeapApiModel`) say nothing about which tags the
allocated objects of a heap have: a model's `Tag` may have values that are no class's tag,
and a heap of the model may hold objects allocated with them. The heaps a run of the relation
goes through have only the tags of classes and of arrays (`WellTagged`): the heap a run starts
from has it by the initial-environment premise, and this file proves that allocation and field
writes keep it. It also proves that the names of the tags of arrays (`arrayTagName`) are distinct
for distinct element types and are no class's tag name, so that the laws of the tags of arrays
(`RefTagModel.arrayTagsDistinct`, `RefTagModel.arrayTagsNotClass`) can hold together in a model
that interprets each tag by its name.

## Key results

- `not_holds_of_fails`: an API term that fails does not hold.
- `entryHeap_spec`: the heap a run starts from is a well-tagged heap.
- `wellTagged_newObj`, `wellTagged_newArr`: an allocation keeps a heap well tagged.
- `entryHeap_finite`, `finiteAlloc_newObj`, `finiteAlloc_newArr`: the heap a run starts from
  allocates finitely many objects, and an allocation keeps it so (`FiniteAlloc`).
- `wellTagged_write`: a field write keeps a heap well tagged.
- `tyCode_inj`, `arrayTagName_inj`, `elemsName_inj`: a type is read back from its code, and
  distinct element types have distinct array tag names and element field names.
- `arrayTagName_ne_tagName`: the name of an array tag is no class's tag name.
- `mangledName_array_inj`, `mangle_array_inj`: distinct array types have distinct names
  (`mangledName`, `mangle`), and `mangle_eq_mangledName`: the two names agree.
- `opInterp_boolNot`, `opInterp_boolOr`, `opInterp_boolImplies`: the model of a factory that has
  Core's function of the name interprets the Boolean operator as that function evaluates it (the
  laws `HeapApiModel.boolNot`, `boolOr`, `boolImplies`).
-/

namespace Cortex.Sem

open Imperative Lambda

public section

/-- A term that fails does not hold. -/
theorem not_holds_of_fails {f : Fac} {bs : List (String × SemValue)} {e : CExpr}
    (hf : apiFails f bs e) : ¬ apiHolds f bs e := fun ht =>
  HasBool.ttVal_ne_ffVal (P := Core.Expression) f (Option.some.inj (ht.symm.trans hf))

/-- The heap a run starts from is a well-tagged heap. -/
theorem entryHeap_spec {Γ : UnorderedProgram} {params : Core.Logic.InitEnvWFParams} {fr : Frame}
    {ρ : Imperative.Env Core.Expression} (h : CortexInitEnvWF Γ params fr ρ) :
    IsOfTy ρ.factory (entryHeap ρ.factory ρ.store) heapTy ∧
      WellTagged Γ ρ.factory (entryHeap ρ.factory ρ.store) := by
  obtain ⟨v, hv, hty, hwt, -⟩ := h.entryHeap
  simp only [entryHeap, hv, Option.getD_some]
  exact ⟨hty, hwt⟩

/-- The heap a run starts from allocates finitely many objects. -/
theorem entryHeap_finite {Γ : UnorderedProgram} {params : Core.Logic.InitEnvWFParams}
    {fr : Frame} {ρ : Imperative.Env Core.Expression} (h : CortexInitEnvWF Γ params fr ρ) :
    FiniteAlloc ρ.factory (entryHeap ρ.factory ρ.store) := by
  obtain ⟨v, hv, -, -, hfin⟩ := h.entryHeap
  simp only [entryHeap, hv, Option.getD_some]
  exact hfin

/-- An allocation keeps a heap's allocated objects finitely many: it adds one. -/
theorem finiteAlloc_newObj {f : Fac} {h h' v : SemValue} {ty : TypeName}
    (hfin : FiniteAlloc f h) (hn : NewObj f h ty v h') : FiniteAlloc f h' := by
  obtain ⟨os, hos⟩ := hfin
  obtain ⟨-, -, -, hex, -, -⟩ := hn
  refine ⟨v :: os, fun o ho ha => ?_⟩
  rcases hex o ho ha with hold | rfl
  · exact List.mem_cons_of_mem _ (hos o ho hold)
  · exact List.mem_cons_self ..

/-- An allocation of an array keeps a heap's allocated objects finitely many: it adds one. -/
theorem finiteAlloc_newArr {Γ : UnorderedProgram} {f : Fac} {h n v h' : SemValue} {t : LMonoTy}
    (hfin : FiniteAlloc f h) (hn : NewArr Γ f h t n v h') : FiniteAlloc f h' := by
  obtain ⟨os, hos⟩ := hfin
  obtain ⟨-, -, -, hex, -⟩ := hn
  refine ⟨v :: os, fun o ho ha => ?_⟩
  rcases hex o ho ha with hold | rfl
  · exact List.mem_cons_of_mem _ (hos o ho hold)
  · exact List.mem_cons_self ..

/-- A heap whose allocated objects are allocated in a heap that allocates finitely many objects
allocates finitely many objects. -/
theorem FiniteAlloc.of_sub {f : Fac} {h h' : SemValue} (hfin : FiniteAlloc f h)
    (hsub : ∀ o, IsOfTy f o compositeTy →
      apiHolds f [("$h", h'), ("$o", o)] (allocatedT (apiVar "$h") (apiVar "$o")) →
      apiHolds f [("$h", h), ("$o", o)] (allocatedT (apiVar "$h") (apiVar "$o"))) :
    FiniteAlloc f h' := by
  obtain ⟨os, hos⟩ := hfin
  exact ⟨os, fun o ho ha => hos o ho (hsub o ho ha)⟩

/-- An allocation of a composite of `Γ` keeps a heap well tagged: the only new object has the
composite's tag. -/
theorem wellTagged_newObj {Γ : UnorderedProgram} {f : Fac} {h h' v : SemValue}
    {ty : TypeName} {cd : CompositeDecl} (hc : Γ.findComposite? ty = some cd)
    (hwt : WellTagged Γ f h) (hn : NewObj f h ty v h') : WellTagged Γ f h' := fun o ho ha => by
  obtain ⟨-, -, htag, hex, -, -⟩ := hn
  rcases hex o ho ha with hold | rfl
  · exact hwt o ho hold
  · have hc' : Γ.composites.find? (·.name == ty) = some cd := hc
    have hmem : cd ∈ Γ.composites := List.mem_of_find?_eq_some hc'
    have hname : cd.name = ty :=
      eq_of_beq (List.find?_some (p := fun c : CompositeDecl => c.name == ty) hc')
    subst hname
    exact .inl ⟨cd, hmem, htag⟩

/-- An allocation of an array keeps a heap well tagged: the only new object has the tag of
arrays of its element type. -/
theorem wellTagged_newArr {Γ : UnorderedProgram} {f : Fac} {h h' n v : SemValue}
    {ety : LMonoTy} (hwt : WellTagged Γ f h) (hn : NewArr Γ f h ety n v h') :
    WellTagged Γ f h' := fun o ho ha => by
  obtain ⟨-, -, htag, hex, -⟩ := hn
  rcases hex o ho ha with hold | rfl
  · exact hwt o ho hold
  · exact .inr ⟨ety, htag⟩

/-- A field write keeps a heap well tagged: it allocates nothing. -/
theorem wellTagged_write {Γ : UnorderedProgram} {f : Fac} (hm : HeapApiModel Γ f)
    {r : FieldRef} {d : FieldDecl} (hrd : (r, d) ∈ programFields Γ) {h o w h' : SemValue}
    (hh : IsOfTy f h heapTy) (ho : IsOfTy f o compositeTy) (hw : IsOfTy f w (fieldMonoTy Γ d))
    (hwr : apiEval f [("$h", h), ("$o", o), ("$w", w)]
      (writeT (fieldMonoTy Γ d) (apiVar "$h") (apiVar "$o") (fieldConst r (fieldMonoTy Γ d))
        (apiVar "$w")) = some h')
    (hwt : WellTagged Γ f h) : WellTagged Γ f h' := fun p hp ha =>
  hwt p hp ((hm.writeKeepsAllocated r d hrd h o w h' p hh ho hw hp hwr).symm.trans ha)

/-! ## The names of the tags of arrays -/

/-- A list of characters coded as by `escName` is read back from its code followed by any rest. -/
private theorem escList_inj : ∀ {l l' r r' : List Char},
    l.flatMap (fun c => ['\\', c]) ++ '.' :: r = l'.flatMap (fun c => ['\\', c]) ++ '.' :: r' →
    l = l' ∧ r = r'
  | [], [], _, _, h => by simpa using h
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => by simp at h
  | _ :: _, _ :: _, _, _, h => by
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq,
      true_and] at h
    obtain ⟨rfl, h1⟩ := h
    exact (escList_inj h1).imp_left (congrArg _)

/-- A name is read back from its code (`escName`) followed by any rest. -/
private theorem escName_inj {a b : String} {r r' : List Char}
    (h : escName a ++ r = escName b ++ r') : a = b ∧ r = r' := by
  simp only [escName, List.append_assoc, List.cons_append, List.nil_append] at h
  exact (escList_inj h).imp_left String.toList_inj.1

/-- A unary number ended by `.` is read back from its code followed by any rest. -/
private theorem unary_inj : ∀ {n m : Nat} {r r' : List Char},
    List.replicate n '|' ++ '.' :: r = List.replicate m '|' ++ '.' :: r' → n = m ∧ r = r'
  | 0, 0, _, _, h => by simpa using h
  | 0, _ + 1, _, _, h | _ + 1, 0, _, _, h => by simp [List.replicate_succ] at h
  | _ + 1, _ + 1, _, _, h => by
    simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
    exact (unary_inj h).imp_left (congrArg _)

mutual
/-- A type is read back from its code (`tyCode`) followed by any rest. -/
theorem tyCode_inj : ∀ {t t' : LMonoTy} {r r' : List Char}, tyCode t ++ r = tyCode t' ++ r' →
    t = t' ∧ r = r'
  | .ftvar a, .ftvar b, _, _, h => by
    simp only [tyCode, List.cons_append, List.cons.injEq, true_and] at h
    exact (escName_inj h).imp_left (congrArg _)
  | .bitvec n, .bitvec m, _, _, h => by
    simp only [tyCode, List.cons_append, List.cons.injEq, true_and, List.append_assoc,
      List.nil_append] at h
    exact (unary_inj h).imp_left (congrArg _)
  | .tcons n as, .tcons m bs, _, _, h => by
    simp only [tyCode, List.cons_append, List.cons.injEq, true_and, List.append_assoc,
      List.nil_append] at h
    obtain ⟨rfl, h1⟩ := escName_inj h
    obtain ⟨rfl, h2⟩ := tyCodes_inj h1
    exact ⟨rfl, h2⟩
  | .ftvar _, .bitvec _, _, _, h | .ftvar _, .tcons .., _, _, h | .bitvec _, .ftvar _, _, _, h
  | .bitvec _, .tcons .., _, _, h | .tcons .., .ftvar _, _, _, h | .tcons .., .bitvec _, _, _, h =>
    by simp [tyCode] at h

/-- A list of types is read back from its codes (`tyCodes`) followed by `)` and any rest. -/
private theorem tyCodes_inj : ∀ {ts ts' : List LMonoTy} {r r' : List Char},
    tyCodes ts ++ ')' :: r = tyCodes ts' ++ ')' :: r' → ts = ts' ∧ r = r'
  | [], [], _, _, h => by simpa [tyCodes] using h
  | [], t :: _, _, _, h | t :: _, [], _, _, h => by cases t <;> simp [tyCodes, tyCode] at h
  | _ :: _, _ :: _, _, _, h => by
    simp only [tyCodes, List.append_assoc] at h
    obtain ⟨rfl, h1⟩ := tyCode_inj h
    exact (tyCodes_inj h1).imp_left (congrArg _)
end

/-- Distinct element types have distinct array tag names. -/
theorem arrayTagName_inj {t t' : LMonoTy} (h : arrayTagName t = arrayTagName t') : t = t' := by
  have hl := congrArg String.toList h
  simp only [arrayTagName, String.toList_append, String.toList_ofList, List.append_cancel_left_eq]
    at hl
  exact (tyCode_inj (r := []) (r' := []) (by simpa using hl)).1

/-- Distinct element types have distinct names of element fields. -/
theorem elemsName_inj {t t' : LMonoTy} (h : elemsName t = elemsName t') : t = t' := by
  have hl := congrArg String.toList h
  simp only [elemsName, String.toList_append, String.toList_ofList, List.append_cancel_left_eq]
    at hl
  exact (tyCode_inj (r := []) (r' := []) (by simpa using hl)).1

/-- Names without `$`, each followed by `$` and a rest, are equal and so are the rests. -/
private theorem dollar_split : ∀ {n m x y : List Char}, '$' ∉ n → '$' ∉ m →
    n ++ '$' :: x = m ++ '$' :: y → n = m ∧ x = y
  | [], [], _, _, _, _, h => by simpa using h
  | [], _ :: _, _, _, h1, h2, h | _ :: _, [], _, _, h1, h2, h => by simp_all
  | _ :: _, _ :: _, _, _, hn, hm, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    exact (dollar_split (by simp_all) (by simp_all) h).imp_left (congrArg _)

/-- A plain name (`mangleAtom`) followed by a rest that does not start with `v` does not start
with `bv`. -/
private theorem atom_ne_bv {n : String} (hn : mangleAtom n) {x y : List Char}
    (hx : x.head? ≠ some 'v') : n.toList ++ x ≠ 'b' :: 'v' :: y := by
  simp only [mangleAtom, Bool.and_eq_true, Bool.not_eq_true'] at hn
  match hl : n.toList, x with
  | [], _ => simp_all
  | [c], x => cases x <;> simp_all
  | c :: d :: r, _ =>
    intro h; simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, rfl, -⟩ := h; simp [hl, List.isPrefixOf] at hn

/-- The name (`mangledName`) of a bit-vector type. -/
private theorem mangledName_bitvec (k : Nat) :
    (mangledName (.bitvec k)).toList = 'b' :: 'v' :: Nat.toDigits 10 k := by
  simp [mangledName]; rfl

/-- The name (`mangledName`) of a type constructor of one plain argument. -/
private theorem mangledName_plain_cons {n : String} {a : LMonoTy} (ha : plainTy a) :
    (mangledName (.tcons n [a])).toList = n.toList ++ '$' :: (mangledName a).toList := by
  simp [mangledName, mangledNames, codedArray, ha]

/-- The name of a plain type (`plainTy`) does not start with `$`. -/
private theorem mangledName_plain_head : ∀ {t : LMonoTy}, plainTy t →
    (mangledName t).toList.head? ≠ some '$'
  | .bitvec _, _ => by simp [mangledName_bitvec]
  | .tcons n [], h | .tcons n [a], h => by
    simp only [plainTy, mangleAtom, Bool.and_eq_true, Bool.not_eq_true'] at h
    first | rw [mangledName_plain_cons h.2] | simp only [mangledName]
    match hl : n.toList with
    | [] => simp_all
    | c :: _ => rintro ⟨⟩; simp_all

/-- Distinct plain types (`plainTy`) have distinct names (`mangledName`). -/
private theorem mangledName_plain_inj : ∀ {t t' : LMonoTy}, plainTy t → plainTy t' →
    (mangledName t).toList = (mangledName t').toList → t = t'
  | .bitvec k, .bitvec l, _, _, h => by
    simp only [mangledName_bitvec, List.cons.injEq, true_and] at h
    exact congrArg _ (Nat.repr_injective (String.toList_inj.1 (by simp [Nat.toList_repr, h])))
  | .tcons n [], .tcons m [], _, _, h => by simp_all [mangledName, String.toList_inj]
  | .tcons n [a], .tcons m [b], ht, ht', h => by
    simp only [plainTy, mangleAtom, Bool.and_eq_true, Bool.not_eq_true'] at ht ht'
    rw [mangledName_plain_cons ht.2, mangledName_plain_cons ht'.2] at h
    obtain ⟨h1, h2⟩ := dollar_split (by simpa using ht.1.1.2) (by simpa using ht'.1.1.2) h
    rw [String.toList_inj.1 h1, mangledName_plain_inj ht.2 ht'.2 h2]
  | .tcons n [], .tcons m [b], ht, ht', h | .tcons m [b], .tcons n [], ht', ht, h => by
    simp only [plainTy, mangleAtom, Bool.and_eq_true, Bool.not_eq_true'] at ht ht'
    rw [mangledName_plain_cons ht'.2] at h
    simp only [mangledName] at h
    have : '$' ∈ n.toList := by first | (rw [h]; simp) | (rw [← h]; simp)
    simp_all
  | .tcons n [], .bitvec k, ht, _, h | .bitvec k, .tcons n [], _, ht, h => by
    simp only [plainTy] at ht
    have hne := atom_ne_bv ht (x := []) (y := Nat.toDigits 10 k) (by simp)
    simp only [mangledName_bitvec] at h
    simp only [mangledName, List.append_nil] at h hne
    exact (hne (by first | exact h | exact h.symm)).elim
  | .tcons n [a], .bitvec k, ht, _, h | .bitvec k, .tcons n [a], _, ht, h => by
    simp only [plainTy, Bool.and_eq_true] at ht
    have hne := atom_ne_bv ht.1 (x := '$' :: (mangledName a).toList) (y := Nat.toDigits 10 k)
      (by simp)
    rw [mangledName_plain_cons ht.2, mangledName_bitvec] at h
    exact (hne (by first | exact h | exact h.symm)).elim
  | .ftvar _, _, h, _, _ | _, .ftvar _, _, h, _ | .tcons _ (_ :: _ :: _), _, h, _, _
  | _, .tcons _ (_ :: _ :: _), _, h, _ => by simp [plainTy] at h

/-- Distinct array types have distinct names (`mangledName`): the name of an array type of a
plain element type (`plainTy`) is `Array$` followed by the element's name, which does not start
with `$`, and that of any other array type is `Array$$` followed by its code (`tyCode`). -/
theorem mangledName_array_inj {x y : LMonoTy}
    (h : mangledName (.tcons "Array" [x]) = mangledName (.tcons "Array" [y])) : x = y := by
  have hl := congrArg String.toList h
  cases hx : plainTy x <;> cases hy : plainTy y
  · simp only [mangledName, codedArray, hx, hy] at hl
    have := (tyCode_inj (t := .tcons "Array" [x]) (t' := .tcons "Array" [y]) (r := []) (r' := [])
      (by simpa using hl)).1
    simpa using this
  · have hd := mangledName_plain_head hy
    rw [mangledName_plain_cons hy] at hl
    simp only [mangledName, codedArray, BEq.rfl, hx, Bool.not_false, Bool.and_self, ↓reduceIte,
      String.toList_append, String.reduceToList, String.toList_ofList, List.cons_append,
      List.nil_append, List.cons.injEq, true_and] at hl
    first | (rw [← hl] at hd; simp at hd) | (rw [hl] at hd; simp at hd)
  · have hd := mangledName_plain_head hx
    rw [mangledName_plain_cons hx] at hl
    simp only [mangledName, codedArray, BEq.rfl, hy, Bool.not_false, Bool.and_self, ↓reduceIte,
      String.toList_append, String.reduceToList, String.toList_ofList, List.cons_append,
      List.nil_append, List.cons.injEq, true_and] at hl
    first | (rw [← hl] at hd; simp at hd) | (rw [hl] at hd; simp at hd)
  · rw [mangledName_plain_cons hx, mangledName_plain_cons hy] at hl
    exact mangledName_plain_inj hx hy (by simpa using hl)

/-- The intercalation of a nonempty list of names. -/
private theorem intercalate_cons_eq (x : String) (xs : List String) :
    String.intercalate "$" (x :: xs) = x ++ String.join (xs.map ("$" ++ ·)) := by
  induction xs generalizing x with
  | nil => simp [String.intercalate_singleton]
  | cons y ys ih => rw [String.intercalate_cons_cons, ih]; simp [String.append_assoc]

mutual
/-- `mangle` is `mangledName`. -/
theorem mangle_eq_mangledName : ∀ t : LMonoTy, mangle t = mangledName t
  | .ftvar _ | .bitvec _ => rfl
  | .tcons n [] => by simp [mangledName, mangle]
  | .tcons n (x :: xs) => by
    rw [mangledName, mangle.eq_2 _ _ (List.cons_ne_nil _ _), mangleList, intercalate_cons_eq,
      ← mangle_eq_mangledName x, mangleList_eq xs]
    simp [String.append_assoc]

/-- `mangledNames` puts a `$` before each name `mangle` gives. -/
private theorem mangleList_eq :
    ∀ ts : List LMonoTy, String.join ((mangleList ts).map ("$" ++ ·)) = mangledNames ts
  | [] => by simp [mangledNames, mangleList]
  | t :: ts => by
    rw [mangledNames, mangleList, ← mangle_eq_mangledName t, ← mangleList_eq ts]
    simp [String.append_assoc]
end

/-- Distinct array types have distinct names (`mangle`, `mangledName_array_inj`). -/
theorem mangle_array_inj {x y : LMonoTy}
    (h : mangle (.tcons "Array" [x]) = mangle (.tcons "Array" [y])) : x = y :=
  mangledName_array_inj (by rwa [mangle_eq_mangledName, mangle_eq_mangledName] at h)
/-- The code of a type ends with `.` or `)`. -/
private theorem tyCode_last (t : LMonoTy) :
    (tyCode t).getLast? = some '.' ∨ (tyCode t).getLast? = some ')' := by
  cases t <;> simp only [tyCode, ← List.cons_append, List.getLast?_append, escName,
    List.getLast?_singleton, Option.some_or, true_or, or_true]

/-- The name of an array tag is no class's tag name `C$Tag`. -/
theorem arrayTagName_ne_tagName (t : LMonoTy) (c : TypeName) : arrayTagName t ≠ s!"{c}$Tag" := by
  intro h
  have hl := congrArg (·.toList.getLast?) h
  have hg : (toString "$Tag").toList.getLast? = some 'g' := by decide
  simp only [arrayTagName, String.toList_append, String.toList_ofList, List.getLast?_append, hg,
    Option.some_or] at hl
  rcases tyCode_last t with ht | ht <;> simp [ht] at hl


/-! ## Core's Boolean operators in a consistent model

The laws `HeapApiModel.boolNot`, `boolOr` and `boolImplies` hold in the model of every factory
that has Core's function of the name: the model is consistent with the function's evaluator
(`FactoryG.InterpConsistent`), which computes these operators on literals. -/

/-- A function that a factory finds by name is a member of it, and is its `getElem`. -/
private theorem factory_get_of_get? {F : Factory Core.CoreLParams} {s : String}
    {fn : LFunc Core.CoreLParams} (h : F[s]? = some fn) : ∃ hm : s ∈ F, F[s] = fn := by
  change FactoryG.get? F s = some fn at h
  unfold FactoryG.get? at h
  split at h
  · contradiction
  · rename_i idx hidx
    obtain ⟨hk, rfl⟩ := Std.HashMap.getElem?_eq_some_iff.mp hidx
    exact ⟨hk, Option.some.inj h⟩

/-- `denoteArgs` on a nonempty list of arguments. -/
private theorem denoteArgs_cons' {T : LExprParams} {tc : TyConstrInterp} {op : OpInterp tc}
    {fv : FreeVarVal T tc} {vt : TyVarVal} {e : LExprM T} {es : List (LExprM T)} {ty : LMonoTy}
    {tys : List LMonoTy} (h : List.Rel₂ (LExpr.HasTypeA []) (e :: es) (ty :: tys)) :
    denoteArgs tc op fv vt .nil (e :: es) (ty :: tys) h =
      .cons (LExpr.denote tc op fv vt .nil e ty h.head) (denoteArgs tc op fv vt .nil es tys h.tail) :=
  rfl

/-- `denoteArgs` on no arguments. -/
private theorem denoteArgs_nil' {T : LExprParams} {tc : TyConstrInterp} {op : OpInterp tc}
    {fv : FreeVarVal T tc} {vt : TyVarVal} (h : List.Rel₂ (LExpr.HasTypeA (T := T) []) [] []) :
    denoteArgs tc op fv vt .nil [] [] h = .nil :=
  rfl

set_option hygiene false in
/-- The interpretation of the function `hg` finds, on the literal arguments `args`, is the value
of the literal `res` that its evaluator returns. -/
local macro "eval_law" hg:term:max args:term:max res:term:max : tactic => `(tactic| (
  obtain ⟨hm, hf⟩ := factory_get_of_get? $hg
  haveI := f.model.allInhabited
  have h2 := (hf ▸ f.model.interpConsistent.2 _ hm _ (by rw [hf]; rfl))
    (fun _ => .bool) (ValStore.fvarVal _ (fun _ => none)) Core.coreLoc [] $args $res
    (by first | rfl | (cases a <;> rfl))
    (by intro a ha; simp at ha; rcases ha with rfl | rfl <;>
          simp [LExpr.CtorsIn, LExpr.boolConst, LConst.ctorsIn])
    (by simp [LExpr.CtorsIn, LExpr.boolConst, LConst.ctorsIn])
    (by repeat' constructor) (by repeat' constructor)
  repeat (first | erw [denoteArgs_cons'] at h2 | erw [denoteArgs_nil'] at h2)
  simp only [LExpr.boolConst, LExpr.denote] at h2
  exact h2.symm))

variable {f : Fac}

/-- `Bool.Not` is Boolean negation in the model of a factory with Core's `Bool.Not`. -/
theorem opInterp_boolNot
    (hg : f.factory["Bool.Not"]? = some (boolNotFunc (T := Core.CoreLParams)).func)
    (a : Bool) :
    (f.model.opInterp "Bool.Not" (LSort.mkArrow .bool [.bool]) a : Bool) = !a := by
  eval_law hg [.boolConst Core.coreLoc a] (.boolConst Core.coreLoc (!a))

/-- `Bool.Or` is Boolean disjunction in the model of a factory with Core's `Bool.Or`. -/
theorem opInterp_boolOr
    (hg : f.factory["Bool.Or"]? = some (boolOrFunc (T := Core.CoreLParams)).func)
    (a b : Bool) :
    (f.model.opInterp "Bool.Or" (LSort.mkArrow .bool [.bool, .bool]) a b : Bool) = (a || b) := by
  eval_law hg [.boolConst Core.coreLoc a, .boolConst Core.coreLoc b]
    (.boolConst Core.coreLoc (a || b))

/-- `Bool.Implies` is Boolean implication in the model of a factory with Core's `Bool.Implies`. -/
theorem opInterp_boolImplies
    (hg : f.factory["Bool.Implies"]? = some (boolImpliesFunc (T := Core.CoreLParams)).func)
    (a b : Bool) :
    (f.model.opInterp "Bool.Implies" (LSort.mkArrow .bool [.bool, .bool]) a b : Bool) =
      (!a || b) := by
  eval_law hg [.boolConst Core.coreLoc a, .boolConst Core.coreLoc b]
    (.boolConst Core.coreLoc (!a || b))

end -- public section

end Cortex.Sem
