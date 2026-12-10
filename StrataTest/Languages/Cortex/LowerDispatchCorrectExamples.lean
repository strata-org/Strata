/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import Strata.Languages.Cortex.LowerDispatchCorrect
import all Strata.Languages.Cortex.LowerDispatchCorrect
import all Strata.Languages.Cortex.LowerDispatchSim
import all Strata.Languages.Cortex.LowerDispatchProps
import all Strata.Languages.Cortex.LowerDispatch
import Strata.Languages.Cortex.LangDef
import Strata.Languages.Cortex.HeapProps
import Strata.Languages.Cortex.HeapExplicitProps
import all Strata.Languages.Cortex.Ordering
import Strata.Languages.Core.InstWellFormedSemanticsEval
import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalProps
import Strata.DL.Lambda.LTyUnifyProps
import all Strata.DL.Lambda.Denote.LExprDenote
import all Strata.DL.Lambda.Denote.LExprDenoteCompute
import all Strata.DL.Lambda.DenoteEval.LExprDenoteEval
import all Strata.DL.Lambda.IntBoolFactory
import all Strata.DL.Lambda.Factory
import all Strata.Languages.Cortex.Semantics
import all Strata.Languages.Cortex.LangDef
import all Strata.Languages.Cortex.Module
import all Strata.Languages.Cortex.AST
import all StrataTest.Languages.Cortex.HeapModelHelpers
import all Strata.Languages.Cortex.SafeRefsProps
import Init.Data.String.Lemmas.Pattern.TakeDrop.String
import all Init.Data.String.TakeDrop

/-! # The premises of the correctness of `LowerDispatch` hold together

The program `twoClasses` declares the class `A` and its subclass `B`, each with a method `m`
(`A$m`, `B$m`); its procedure `g` makes the virtual call `r.m()` on a receiver `r : A`, which
`LowerDispatch` lowers to a test of `r`'s class followed by a direct call of `B$m` or of `A$m`;
`main` calls `g`. The model of the references and of the heap API is the one of
`InitEnvWFExamples`, with the tags of `A` and `B` declared.

## Key results

- `lowerDispatch_nonvacuous`: the premises of `lowerDispatch_overapproximates` hold together on
  `twoClasses`, with the entry of `main` and an initial environment, the pass removes the
  virtual call, and the theorem gives the initial environment's well-formedness for the output.
-/

namespace Cortex.LowerDispatch.Examples

open Imperative Lambda Cortex.Sem Cortex.Sem.HeapModel

/-! ## The model -/

/-- The carriers of the sorts the model interprets: objects, references, heaps and location
sets. -/
private def carrier : String → List LSort → Type
  | "Ref", [] => Option Int
  | "Heap", [] => Option Int → Int
  | "Locs", [] => Option Int → Bool
  | "Composite", [] => Int
  | "Tag", [] => String
  | _, _ => Unit

private instance carrier_inhabited : TyConstrInterp.AllInhabited carrier where
  inhabited name args := by
    unfold carrier
    split
    · exact ⟨none⟩
    · exact ⟨fun _ => 0⟩
    · exact ⟨fun _ => false⟩
    · exact ⟨0⟩
    · exact ⟨""⟩
    · exact ⟨()⟩

/-- The interpretation of the operators. -/
private noncomputable def opI : (name : String) → (s : LSort) → SortDenote carrier s
  | "Bool.Not", .tcons "arrow" [.tcons "bool" [], .tcons "bool" []] => fun (b : Bool) => !b
  | "Bool.Or", .tcons "arrow" [.tcons "bool" [], .tcons "arrow" [.tcons "bool" [],
      .tcons "bool" []]] => fun (a b : Bool) => a || b
  | "Bool.Implies", .tcons "arrow" [.tcons "bool" [], .tcons "arrow" [.tcons "bool" [],
      .tcons "bool" []]] => fun (a b : Bool) => !a || b
  | "Null", .tcons "Ref" [] => (none : Option Int)
  | "Ref.tag", .tcons "arrow" [.tcons "Ref" [], .tcons "Tag" []] =>
    fun (_ : Option Int) => "Box$Tag"
  | "Composite.tag", .tcons "arrow" [.tcons "Composite" [], .tcons "Tag" []] =>
    fun (_ : Int) => "Box$Tag"
  | "Locs.none", .tcons "Locs" [] => fun (_ : Option Int) => false
  | "Heap.read", .tcons "arrow" [.tcons "Heap" [], .tcons "arrow" [.tcons "Ref" [],
      .tcons "arrow" [.tcons "Field" [.tcons "int" []], .tcons "int" []]]] =>
    fun (h : Option Int → Int) (o : Option Int) (_ : Unit) => h o
  | "Heap.write", .tcons "arrow" [.tcons "Heap" [], .tcons "arrow" [.tcons "Ref" [],
      .tcons "arrow" [.tcons "Field" [.tcons "int" []], .tcons "arrow" [.tcons "int" [],
      .tcons "Heap" []]]]] =>
    fun (h : Option Int → Int) (o : Option Int) (_ : Unit) (w : Int) (p : Option Int) =>
      if p = o then w else h p
  | "Heap.allocated", .tcons "arrow" [.tcons "Heap" [], .tcons "arrow" [.tcons "Ref" [],
      .tcons "bool" []]] => fun (_ : Option Int → Int) (_ : Option Int) => false
  | "Heap.grows", .tcons "arrow" [.tcons "Heap" [], .tcons "arrow" [.tcons "Heap" [],
      .tcons "bool" []]] => fun (_ _ : Option Int → Int) => true
  | "Heap.closed", .tcons "arrow" [.tcons "Heap" [], .tcons "bool" []] =>
    fun (_ : Option Int → Int) => true
  | "Heap.onlyModifies", .tcons "arrow" [.tcons "Heap" [], .tcons "arrow" [.tcons "Heap" [],
      .tcons "arrow" [.tcons "Locs" [], .tcons "bool" []]]] =>
    fun (h h' : Option Int → Int) (l : Option Int → Bool) =>
      @decide (∀ o, l o = false → h' o = h o) (Classical.propDecidable _)
  | "Locs.mem", .tcons "arrow" [.tcons "Locs" [], .tcons "arrow" [.tcons "Ref" [],
      .tcons "arrow" [.tcons "FieldId" [], .tcons "bool" []]]] =>
    fun (l : Option Int → Bool) (o : Option Int) (_ : Unit) => l o
  | "Locs.at", .tcons "arrow" [.tcons "Ref" [], .tcons "arrow" [.tcons "FieldId" [],
      .tcons "Locs" []]] => fun (p : Option Int) (_ : Unit) (o : Option Int) => decide (o = p)
  | "Locs.object", .tcons "arrow" [.tcons "Ref" [], .tcons "Locs" []] =>
    fun (p : Option Int) (o : Option Int) => decide (o = p)
  | "Ref.ofComposite", .tcons "arrow" [.tcons "Composite" [], .tcons "Ref" []] =>
    fun (a : Int) => (some a : Option Int)
  | "Ref.composite", .tcons "arrow" [.tcons "Ref" [], .tcons "Composite" []] =>
    fun (o : Option Int) => o.getD 0
  | name, .tcons "Tag" [] => name
  | _, s => @default _ (SortDenote.inhabited carrier carrier_inhabited.inhabited s)

/-! ## The factory -/

/-- The names of the reference, tag and heap-API functions, with the tags of `A` and `B`. -/
private def apiNames : List String :=
  ["Null", "Ref.ofComposite", "Ref.composite", "Ref.tag", "A$Tag", "Locs.none", "Heap.read",
    "Heap.write", "Heap.allocated", "Heap.closed", "Heap.grows", "Heap.onlyModifies", "Field.id",
    "Locs.mem", "Locs.at", "Locs.object", "Box.v", "B$Tag"]

/-- The functions of the factory have distinct names. -/
private theorem funcs_nodup : ((funcs apiNames).toList.map (·.name.name)).Nodup := by decide

/-- The modeled factory of the runs. -/
private noncomputable abbrev fac : Core.Expression.Factory := HeapModel.fac apiNames carrier opI rfl

/-- A Boolean value of the model holds exactly when its Boolean is `true`. -/
private theorem holds {b : Bool} :
    (some ⟨carrier, .bool, b⟩ : Option SemValue) = some (HasBool.ttVal (P := Core.Expression) fac)
      ↔ b = true :=
  holds_iff

/-- No reference is allocated in any heap of the model. -/
private theorem allocated_fails {h o : SemValue} (hh : IsOfTy fac h heapTy)
    (ho : IsOfTy fac o refTy) :
    apiFails fac [("$h", h), ("$o", o)] (allocatedT (apiVar "$h") (apiVar "$o")) := by
  obtain ⟨x, rfl⟩ := ofTy hh
  obtain ⟨y, rfl⟩ := ofTy ho
  api_eval
  rfl

/-! ## The laws -/

/-- The tag of the arrays of `t` is the name `arrayTagName t`. -/
private theorem arrayTag_eval (t : LMonoTy) :
    apiEval fac [] (arrayTagT t) =
      some ⟨carrier, tagTy.substTyVars fun _ => .bool, (arrayTagName t : String)⟩ :=
  apiEval_of_Denotes (fun x hx => by simp [arrayTagT, LExpr.LExpr.getVars] at hx)
    (LExpr.typeCheck_to_HasTypeA rfl) rfl Denotes.op_ann

/-- The tag of `A` is the name `A$Tag`. -/
private theorem tagA_eval :
    apiEval fac [] (tagConst "A") = some ⟨carrier, tagTy.substTyVars fun _ => .bool, "A$Tag"⟩ :=
  apiEval_of_Denotes (fun x hx => by simp [tagConst, LExpr.LExpr.getVars] at hx)
    (LExpr.typeCheck_to_HasTypeA rfl) rfl Denotes.op_ann

/-- The tag of `B` is the name `B$Tag`. -/
private theorem tagB_eval :
    apiEval fac [] (tagConst "B") = some ⟨carrier, tagTy.substTyVars fun _ => .bool, "B$Tag"⟩ :=
  apiEval_of_Denotes (fun x hx => by simp [tagConst, LExpr.LExpr.getVars] at hx)
    (LExpr.typeCheck_to_HasTypeA rfl) rfl Denotes.op_ann

/-- The model satisfies the reference laws of a program whose composites are `A` and `B`. -/
private theorem refTag {Γ : UnorderedProgram} (hn : ∀ n ∈ refTagNames Γ, n ∈ "Bool.Not" :: apiNames)
    (hc : ∀ c ∈ Γ.composites, c.name = "A" ∨ c.name = "B") (ha : arrayTys Γ = []) :
    RefTagModel Γ fac where
  declared n h := name_mem funcs_nodup (hn n h)
  tagsDistinct c hc' d hd hne := by
    rcases hc c hc' with h1 | h1 <;> rcases hc d hd with h2 | h2 <;> rw [h1, h2] at hne ⊢
    · exact absurd rfl hne
    · exact LExpr.denoteEval_eq_false tagA_eval tagB_eval rfl fun h =>
        absurd (eq_of_heq (SemValue.mk.inj h).2.2 : ("A$Tag" : String) = "B$Tag") (by decide)
    · exact LExpr.denoteEval_eq_false tagB_eval tagA_eval rfl fun h =>
        absurd (eq_of_heq (SemValue.mk.inj h).2.2 : ("B$Tag" : String) = "A$Tag") (by decide)
    · exact absurd rfl hne
  arrayTagsDistinct t t' hne := LExpr.denoteEval_eq_false (arrayTag_eval t) (arrayTag_eval t')
    rfl fun h => hne (arrayTagName_inj (eq_of_heq (SemValue.mk.inj h).2.2))
  arrayTagsNotClass h := absurd ha h

/-- `Ref.ofComposite(a)` is `some a`. -/
private theorem ofComposite_eval (a : Int) :
    CompositeRef fac ⟨carrier, compositeTy.substTyVars fun _ => .bool, a⟩
      ⟨carrier, refTy.substTyVars fun _ => .bool, (some a : Option Int)⟩ := by
  api_eval
  rfl

/-- `Ref.ofComposite` is an isomorphism of the integers onto the references `some a`. -/
private theorem compositeIso : CompositeIso fac where
  total o ho := by
    obtain ⟨a, rfl⟩ := ofTy ho
    refine ⟨_, ofComposite_eval a, ⟨rfl, rfl⟩, ?_⟩
    api_eval
    exact some_bool (@decide_eq_false _ (Classical.propDecidable _) (Option.some_ne_none a))
  inj o o' r h h' := by
    obtain ⟨a, rfl⟩ := ofTy (HeapExplicit.compositeRef_isComposite h)
    obtain ⟨b, rfl⟩ := ofTy (HeapExplicit.compositeRef_isComposite h')
    have he := (ofComposite_eval a).symm.trans (h.trans (h'.symm.trans (ofComposite_eval b)))
    simp only [Option.some.injEq] at he
    cases he
    rfl
  onto r hr hn := by
    obtain ⟨y, rfl⟩ := ofTy hr
    change Option Int at y
    cases y with
    | none =>
      refine absurd ?_ (not_holds_of_fails hn)
      api_eval
      exact some_bool (@decide_eq_true _ (Classical.propDecidable _) rfl)
    | some a => exact ⟨_, ⟨rfl, rfl⟩, ofComposite_eval a⟩
  tag o r h := by
    obtain ⟨a, rfl⟩ := ofTy (HeapExplicit.compositeRef_isComposite h)
    cases (ofComposite_eval a).symm.trans h
    api_eval
    exact some_bool (@decide_eq_true _ (Classical.propDecidable _) rfl)

/-- A heap of the model. -/
private abbrev HeapV := Option Int → Int
/-- A reference of the model. -/
private abbrev RefV := Option Int
/-- A location set of the model. -/
private abbrev LocsV := Option Int → Bool
/-- A field identity of the model. -/
private abbrev FidV := Unit

/-- `Heap.onlyModifies(h, h', L)` holds when `h'` agrees with `h` outside `L`. -/
private theorem onlyMod_eval (a b : HeapV) (c : LocsV) :
    apiEval fac [("$h", ⟨carrier, heapTy.substTyVars fun _ => .bool, a⟩),
        ("$h'", ⟨carrier, heapTy.substTyVars fun _ => .bool, b⟩),
        ("$L", ⟨carrier, locsTy.substTyVars fun _ => .bool, c⟩)]
      (onlyModifiesT (apiVar "$h") (apiVar "$h'") (apiVar "$L")) =
    some ⟨carrier, .bool,
      @decide (∀ o, c o = false → b o = a o) (Classical.propDecidable _)⟩ := by
  api_eval
  rfl

/-- `Locs.mem(L, o, k)` is the membership of `o` in `L`. -/
private theorem mem_eval (c : LocsV) (o : RefV) (k : FidV) :
    apiEval fac [("$L", ⟨carrier, locsTy.substTyVars fun _ => .bool, c⟩),
        ("$o", ⟨carrier, refTy.substTyVars fun _ => .bool, o⟩),
        ("$k", ⟨carrier, fieldIdTy.substTyVars fun _ => .bool, k⟩)]
      (locsMemT (apiVar "$L") (apiVar "$o") (apiVar "$k")) =
    some ⟨carrier, .bool, c o⟩ := by
  api_eval
  rfl

/-- `Heap.read(h, o, Box.v)` is the value `h` gives `o`. -/
private theorem read_eval (x : HeapV) (y : RefV) :
    apiEval fac [("$h", ⟨carrier, heapTy.substTyVars fun _ => .bool, x⟩),
        ("$o", ⟨carrier, refTy.substTyVars fun _ => .bool, y⟩)]
      (readT .int (apiVar "$h") (apiVar "$o") (fieldConst ⟨"Box", "v"⟩ .int)) =
    some ⟨carrier, LMonoTy.int.substTyVars fun _ => .bool, x y⟩ := by
  api_eval
  rfl

/-- `Heap.write(h, o, Box.v, w)` gives `o` the value `w`. -/
private theorem write_eval (x : HeapV) (y : RefV) (z : Int) :
    apiEval fac [("$h", ⟨carrier, heapTy.substTyVars fun _ => .bool, x⟩),
        ("$o", ⟨carrier, refTy.substTyVars fun _ => .bool, y⟩),
        ("$w", ⟨carrier, LMonoTy.int.substTyVars fun _ => .bool, z⟩)]
      (writeT .int (apiVar "$h") (apiVar "$o") (fieldConst ⟨"Box", "v"⟩ .int) (apiVar "$w")) =
    some ⟨carrier, heapTy.substTyVars fun _ => .bool,
      (fun p => if p = y then z else x p : HeapV)⟩ := by
  api_eval
  rfl

/-- `Locs.mem(L, o, Field.id(Box.v))` is the membership of `o` in `L`. -/
private theorem memField_eval (l : LocsV) (y : RefV) :
    apiEval fac [("$L", ⟨carrier, locsTy.substTyVars fun _ => .bool, l⟩),
        ("$o", ⟨carrier, refTy.substTyVars fun _ => .bool, y⟩)]
      (locsMemT (apiVar "$L") (apiVar "$o") (fieldIdT .int (fieldConst ⟨"Box", "v"⟩ .int))) =
    some ⟨carrier, .bool, l y⟩ := by
  api_eval
  rfl

/-- A write of `Box.v` at `o` modifies only the location of `o`. -/
private theorem writeOnlyMod_holds (x : HeapV) (y : RefV) (z : Int) :
    apiHolds fac [("$h", ⟨carrier, heapTy.substTyVars fun _ => .bool, x⟩),
        ("$h'", ⟨carrier, heapTy.substTyVars fun _ => .bool,
          (fun p => if p = y then z else x p : HeapV)⟩),
        ("$o", ⟨carrier, refTy.substTyVars fun _ => .bool, y⟩)]
      (onlyModifiesT (apiVar "$h") (apiVar "$h'")
        (locsAtT (apiVar "$o") (fieldIdT .int (fieldConst ⟨"Box", "v"⟩ .int)))) := by
  api_eval
  refine some_bool (@decide_eq_true _ (Classical.propDecidable _) fun p hp => ?_)
  have hp' : decide (p = y) = false := hp
  exact ite_eq_right (fun h => by simp [h] at hp')

/-- `Heap.allocated(h, o)` is `false`. -/
private theorem allocated_eval (x : HeapV) (y : RefV) :
    apiEval fac [("$h", ⟨carrier, heapTy.substTyVars fun _ => .bool, x⟩),
        ("$o", ⟨carrier, refTy.substTyVars fun _ => .bool, y⟩)]
      (allocatedT (apiVar "$h") (apiVar "$o")) = some ⟨carrier, .bool, false⟩ := by
  api_eval
  rfl

/-- A program whose heap API names the model declares has no array types: the model declares
no `Array.elem`. -/
private theorem noArrays {Γ : UnorderedProgram}
    (hn : ∀ n ∈ heapApiNames Γ, n ∈ "Bool.Not" :: apiNames) : arrayTys Γ = [] :=
  Classical.byContradiction fun h =>
    absurd (hn "Array.elem" (by simp [heapApiNames, h])) (by decide)

/-- A program whose heap API names the model declares has no element types. -/
private theorem noElems {Γ : UnorderedProgram}
    (hn : ∀ n ∈ heapApiNames Γ, n ∈ "Bool.Not" :: apiNames) {t : LMonoTy} : t ∉ elemTys Γ := by
  simp [elemTys, noArrays hn]

set_option maxHeartbeats 800000 in
-- Each `api_eval` searches the factory, which here declares the tags of two classes.
/-- The model satisfies the heap laws of a program whose fields are all `Box.v` of type `int`. -/
private theorem heapApi {Γ : UnorderedProgram}
    (hn : ∀ n ∈ heapApiNames Γ, n ∈ "Bool.Not" :: apiNames)
    (hf : ∀ r d, (r, d) ∈ programFields Γ → r = ⟨"Box", "v"⟩ ∧ fieldMonoTy Γ d = .int) :
    HeapApiModel Γ fac where
  declared n h := name_mem funcs_nodup (hn n h)
  memNone o k ho hk := by
    obtain ⟨y, rfl⟩ := ofTy ho
    obtain ⟨z, rfl⟩ := ofTy hk
    api_eval
    rfl
  nullNotAllocated h hh := by
    obtain ⟨x, rfl⟩ := ofTy hh
    api_eval
    rfl
  grows h0 h1 hh0 hh1 := by
    refine ⟨fun _ o ho ha => absurd ha (not_holds_of_fails (allocated_fails hh0 ho)), fun _ => ?_⟩
    obtain ⟨x, rfl⟩ := ofTy hh0
    obtain ⟨y, rfl⟩ := ofTy hh1
    api_eval
    rfl
  onlyModifiesRefl h L hh hL := by
    obtain ⟨x, rfl⟩ := ofTy hh
    obtain ⟨l, rfl⟩ := ofTy hL
    api_eval
    exact some_bool (@decide_eq_true _ (Classical.propDecidable _) fun _ _ => rfl)
  onlyModifiesTrans h0 h1 h2 L M hh0 hh1 hh2 hL hM h01 h12 hsub := by
    obtain ⟨x0, rfl⟩ := ofTy hh0
    obtain ⟨x1, rfl⟩ := ofTy hh1
    obtain ⟨x2, rfl⟩ := ofTy hh2
    obtain ⟨l, rfl⟩ := ofTy hL
    obtain ⟨m, rfl⟩ := ofTy hM
    have h01' := @of_decide_eq_true _ (Classical.propDecidable _)
      (bool_inj ((onlyMod_eval x0 x1 l).symm.trans h01))
    have h12' := @of_decide_eq_true _ (Classical.propDecidable _)
      (bool_inj ((onlyMod_eval x1 x2 m).symm.trans h12))
    have hsub' (q : RefV) (hq : (m : LocsV) q = true) : (l : LocsV) q = true :=
      bool_inj ((mem_eval l q ()).symm.trans (hsub ⟨carrier, refTy.substTyVars fun _ => .bool, q⟩
        ⟨carrier, fieldIdTy.substTyVars fun _ => .bool, ()⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
        ((mem_eval m q ()).trans (holds_iff.mpr hq))))
    refine (onlyMod_eval x0 x2 l).trans
      (some_bool (@decide_eq_true _ (Classical.propDecidable _) fun q hq => ?_))
    have hm : (m : LocsV) q = false := Bool.eq_false_iff.mpr fun hm => by simp [hsub' q hm] at hq
    exact (h12' q hm).trans (h01' q hq)
  memAt p j o k hp hj ho hk := by
    obtain ⟨yp, rfl⟩ := ofTy hp
    obtain ⟨yj, rfl⟩ := ofTy hj
    obtain ⟨yo, rfl⟩ := ofTy ho
    obtain ⟨yk, rfl⟩ := ofTy hk
    change RefV at yp yo
    have e1 : apiEval fac [("$p", ⟨carrier, refTy.substTyVars fun _ => .bool, yp⟩),
        ("$j", ⟨carrier, _, yj⟩),
        ("$o", ⟨carrier, refTy.substTyVars fun _ => .bool, yo⟩), ("$k", ⟨carrier, _, yk⟩)]
        (locsMemT (locsAtT (apiVar "$p") (apiVar "$j")) (apiVar "$o") (apiVar "$k")) =
        some ⟨carrier, .bool, decide (yo = yp)⟩ := by
      api_eval
      rfl
    have e2 : apiEval fac [("$p", ⟨carrier, refTy.substTyVars fun _ => .bool, yp⟩),
        ("$o", ⟨carrier, refTy.substTyVars fun _ => .bool, yo⟩)]
        (.eq Core.coreLoc (apiVar "$o") (apiVar "$p")) =
        some ⟨carrier, .bool, @decide (yo = yp) (Classical.propDecidable _)⟩ := by
      api_eval
      rfl
    have e3 : apiEval fac [("$j", ⟨carrier, _, yj⟩), ("$k", ⟨carrier, _, yk⟩)]
        (.eq Core.coreLoc (apiVar "$k") (apiVar "$j")) =
        some ⟨carrier, .bool, @decide (yk = yj) (Classical.propDecidable _)⟩ := by
      api_eval
      rfl
    simp only [apiHolds, e1, e2, e3]
    rw [holds, holds, holds]
    simp only [decide_eq_true_eq]
    exact ⟨fun h => ⟨h, Subsingleton.elim (α := Unit) _ _⟩, And.left⟩
  memObject p o k hp ho hk := by
    obtain ⟨yp, rfl⟩ := ofTy hp
    obtain ⟨yo, rfl⟩ := ofTy ho
    obtain ⟨yk, rfl⟩ := ofTy hk
    change RefV at yp yo
    have e1 : apiEval fac [("$p", ⟨carrier, refTy.substTyVars fun _ => .bool, yp⟩),
        ("$o", ⟨carrier, refTy.substTyVars fun _ => .bool, yo⟩), ("$k", ⟨carrier, _, yk⟩)]
        (locsMemT (locsObjectT (apiVar "$p")) (apiVar "$o") (apiVar "$k")) =
        some ⟨carrier, .bool, decide (yo = yp)⟩ := by
      api_eval
      rfl
    have e2 : apiEval fac [("$p", ⟨carrier, refTy.substTyVars fun _ => .bool, yp⟩),
        ("$o", ⟨carrier, refTy.substTyVars fun _ => .bool, yo⟩)]
        (.eq Core.coreLoc (apiVar "$o") (apiVar "$p")) =
        some ⟨carrier, .bool, @decide (yo = yp) (Classical.propDecidable _)⟩ := by
      api_eval
      rfl
    simp only [apiHolds, e1, e2]
    rw [holds, holds]
    simp only [decide_eq_true_eq]
  fieldIdsDistinct r d hrd r' d' hrd' hne :=
    absurd ((hf r d hrd).1.trans (hf r' d' hrd').1.symm) hne
  frame r d hrd h0 h1 L o hh0 hh1 hL ho hmod hnot := by
    obtain ⟨rfl, hft⟩ := hf r d hrd
    rw [hft] at hnot ⊢
    obtain ⟨x0, rfl⟩ := ofTy hh0
    obtain ⟨x1, rfl⟩ := ofTy hh1
    obtain ⟨l, rfl⟩ := ofTy hL
    obtain ⟨y, rfl⟩ := ofTy ho
    have hm := @of_decide_eq_true _ (Classical.propDecidable _)
      (bool_inj ((onlyMod_eval x0 x1 l).symm.trans hmod))
    rw [read_eval x1 y, read_eval x0 y, hm y (bool_inj ((memField_eval l y).symm.trans hnot))]
  readWriteSame r d hrd h o w h' hh ho hw hwr := by
    obtain ⟨rfl, hft⟩ := hf r d hrd
    rw [hft] at hw hwr ⊢
    obtain ⟨x, rfl⟩ := ofTy hh
    obtain ⟨y, rfl⟩ := ofTy ho
    obtain ⟨z, rfl⟩ := ofTy hw
    cases (write_eval x y z).symm.trans hwr
    exact (read_eval _ y).trans
      (congrArg (fun v => (some ⟨carrier, LSort.int, v⟩ : Option SemValue)) (ite_eq_left rfl))
  writeOnlyModifies r d hrd h o w h' hh ho hw hwr := by
    obtain ⟨rfl, hft⟩ := hf r d hrd
    rw [hft] at hw hwr ⊢
    obtain ⟨x, rfl⟩ := ofTy hh
    obtain ⟨y, rfl⟩ := ofTy ho
    obtain ⟨z, rfl⟩ := ofTy hw
    cases (write_eval x y z).symm.trans hwr
    exact writeOnlyMod_holds x y z
  writeKeepsAllocated r d hrd h o w h' p hh ho hw hp hwr := by
    obtain ⟨rfl, hft⟩ := hf r d hrd
    rw [hft] at hw hwr
    obtain ⟨x, rfl⟩ := ofTy hh
    obtain ⟨y, rfl⟩ := ofTy ho
    obtain ⟨z, rfl⟩ := ofTy hw
    obtain ⟨q, rfl⟩ := ofTy hp
    cases (write_eval x y z).symm.trans hwr
    exact (allocated_eval _ q).trans (allocated_eval x q).symm
  elemFrame t ht := absurd ht (noElems hn)
  elemReadWriteSame t ht := absurd ht (noElems hn)
  elemWriteOnlyModifies t ht := absurd ht (noElems hn)
  elemWriteKeepsAllocated t ht := absurd ht (noElems hn)
  elemIdsDistinct t ht := absurd ht (noElems hn)
  elemFieldIdsDistinct t ht := absurd ht (noElems hn)
  lengthFrame h := absurd (noArrays hn) h
  lengthStable h := absurd (noArrays hn) h
  lengthIdDistinct h := absurd (noArrays hn) h
  boolNot _ := rfl
  boolOr _ _ := rfl
  boolImplies _ _ := rfl
  compositeIso := compositeIso
  closed h hh := by
    obtain ⟨x, rfl⟩ := ofTy hh
    refine ⟨fun _ => ⟨fun r d hd o w ho hr => ?_,
      fun t ht => absurd ht (noElems hn)⟩, fun _ => ?_⟩
    · obtain ⟨rfl, hft⟩ := hf r d (findField?_mem hd)
      obtain ⟨y, rfl⟩ := ofTy ho
      rw [hft] at hr
      cases (read_eval x y).symm.trans hr
      exact safeRef_of_isOfTy (t := .int) ⟨rfl, rfl⟩ (by decide) (by decide) (by decide)
    · api_eval
      rfl



/-- A body of one block, `b0`, running `cmds` and returning. -/
private def oneBlock (cmds : List IRCmd) : Body :=
  { cfg := { entry := "b0", blocks := [("b0", { cmds, transfer := .finish .empty })] },
    handlers := [] }

/-- The body of `main`: it declares `x : int := 0` and calls `g`. -/
private def mainBody : Body :=
  oneBlock [.cmd (.init ⟨"x", ()⟩ (.forAll [] .int) (.det (.intConst Core.coreLoc 0)) .empty),
    .call [] "g" [] .empty]


/-- The frame of a run of `main`. -/
private def mainFrame : Frame := ⟨mainBody, none, [], [], "main"⟩

/-- The entry of a run of `main`, with no postconditions. -/
private def mainEntry : Entry := ⟨mainFrame, []⟩

/-- The heap the runs start from: every field of every reference holds 0. -/
private def heap₀ : SemValue := ⟨carrier, .tcons "Heap" [], fun (_ : Option Int) => (0 : Int)⟩

/-- The initial environment: only `$entryHeap` is bound, to `heap₀`, and the factory is the
model's. -/
private noncomputable def env₀ : Imperative.Env Core.Expression :=
  ⟨fun x => if x = entryHeapVar then some heap₀ else none, fac⟩

/-- The initial-environment well-formedness `CortexInitEnvWF` holds for `main` in a program
whose composites, fields and API names the model covers, whose globals and parameters are not
named `$entryHeap`, and whose `main` has no inputs. -/
private theorem initEnvWF_of {Γ : UnorderedProgram} (params : Core.Logic.InitEnvWFParams)
    (hr : ∀ n ∈ refTagNames Γ, n ∈ "Bool.Not" :: apiNames)
    (hc : ∀ c ∈ Γ.composites, c.name = "A" ∨ c.name = "B")
    (hh : ∀ n ∈ heapApiNames Γ, n ∈ "Bool.Not" :: apiNames)
    (hf : ∀ r d, (r, d) ∈ programFields Γ → r = ⟨"Box", "v"⟩ ∧ fieldMonoTy Γ d = .int)
    (hp : ∀ p ∈ Γ.procedures, ∀ b, p.body = some b →
      (p.inputs.map Prod.fst).Nodup ∧ (p.outputs.map Prod.fst).Nodup ∧ b.checkHandlers Γ = .ok ())
    (hfree : ∀ xt, (xt ∈ Γ.globals ∨ ∃ p ∈ Γ.procedures, xt ∈ p.inputs ++ p.outputs) →
      xt.1 ≠ entryHeapVar)
    (hin : (mainFrame.procOf Γ).inputs = []) :
    CortexInitEnvWF Γ params mainFrame env₀ where
  toWellFormedSemanticEval := Core.coreEvaluator_WellFormedSemanticEval fac
    (get_funcs funcs_nodup (g := (boolNotFunc (T := Core.CoreLParams)).func) (by simp [funcs]))
  storeWellDefined x v h := by
    simp only [env₀] at h
    split at h
    · cases h
      rfl
    · cases h
  refTag := refTag hr hc (noArrays hh)
  heapApi := heapApi hh hf
  procsWF := hp
  entryHandlers := rfl
  entryReadsDefined x hx := by
    simp [mainFrame, mainBody, oneBlock, Body.used, IRCmd.exprs, IRCmd.updated,
      HasFvars.getFvars, LExpr.LExpr.getVars] at hx
  entryDeclaredUndefined x hx := by
    simp only [env₀]
    split
    · simp_all [mainFrame, mainBody, oneBlock, Body.declared, IRCmd.declared, entryHeapVar]
    · rfl
  globalsTyped xt hx v h := by simp [env₀, hfree xt (.inl hx)] at h
  paramsTyped p hp xt hx v h := by
    simp [env₀, hfree xt (.inr ⟨p, List.mem_of_find?_eq_some hp, hx⟩)] at h
  inputsBound xt hx := by simp [hin] at hx
  entryHeap := ⟨heap₀, by simp [env₀], ⟨rfl, rfl⟩,
    fun _ ho ha => absurd ha (not_holds_of_fails (allocated_fails ⟨rfl, rfl⟩ ho))⟩
  entryRefsBound p _ hin x hx := by
    simp only [mainFrame, List.map_eq_nil_iff] at hin
    simp [refInputs, hin] at hx
  reservedFresh n hn h := by
    simp [env₀, hn] at h


/-! ## The program -/

/-- The receiver `r`. -/
private def rVar : Core.Expression.Ident := ⟨"r", ()⟩

/-- The method `n` of the class `c`, with the input `this : c`, returning at once. -/
private def method (n c : String) : Procedure :=
  { name := n, inputs := [(⟨"this", ()⟩, .forAll [] (tcon c))], outputs := [], throws := none,
    body := some (oneBlock []) }

/-- The body of `g`: `init r : A`, then the virtual call `r.m()` of `A`'s method `m`. -/
private def gBody : Body :=
  oneBlock [.cmd (.init rVar (.forAll [] (tcon "A")) .nondet .empty),
    .virtualCall [] "A" "m" [.fvar Core.coreLoc rVar none] .empty]

/-- The classes `A` and `B extends A`, their methods `A$m` and `B$m`, `g` and `main`. -/
private def twoClasses : UnorderedProgram :=
  { composites := [{ name := "A", extending := [], fields := [] },
      { name := "B", extending := ["A"], fields := [] }],
    procedures := [method "A$m" "A", method "B$m" "B",
      { name := "g", inputs := [], outputs := [], throws := none, body := some gBody },
      { name := "main", inputs := [], outputs := [], throws := none, body := some mainBody }] }

/-- The virtual call of `g` may run `B$m`, on the objects of `B`. -/
private theorem targets : twoClasses.dispatchTargets "A" "m" = [("B", "B$m")] := by
  have ht : (twoClasses.composites.filterMap fun c =>
      (c.selects.lookup (implName "A" "m")).map (c.name, ·)) = [] := by decide
  have ho : ((twoClasses.composites.filter fun c =>
      c.name != "A" && (twoClasses.ancestors c.name).contains "A" &&
        (twoClasses.findProcedure? (implName c.name "m")).isSome).map (·.name)) = ["B"] := by
    decide
  unfold UnorderedProgram.dispatchTargets UnorderedProgram.overriders
  simp only [ht, ho, List.mergeSort_nil, List.mergeSort_singleton]
  rfl

/-- No label of the bodies of `twoClasses` has the prefix `$dispatch`. -/
private theorem labelsFree (b : Body) (h : b = oneBlock [] ∨ b = gBody ∨ b = mainBody) :
    LabelsFree b := by
  rcases h with rfl | rfl | rfl <;>
    exact ⟨by simp [oneBlock, gBody, mainBody, labelPfx], by simp [oneBlock, gBody, mainBody]⟩

/-- **The premises of `lowerDispatch_overapproximates` hold together.** On `twoClasses`: the
pass succeeds and lowers the virtual call of `g`, which then declares the test variable of the
dispatch; the facts `SimCtx` hold; the entry of `main` satisfies `FramePre`; and the initial
environment is well formed. The theorem then gives that the initial environment is well formed
for the output. -/
theorem lowerDispatch_nonvacuous (params : Core.Logic.InitEnvWFParams) :
    ∃ Γ', run twoClasses = .ok Γ' ∧
      (lowerBody twoClasses gBody).declared = testId :: gBody.declared ∧
      SimCtx twoClasses ∧ FramePre twoClasses mainEntry ∧
      (EventLang.cortex (.unordered twoClasses)).initEnvWF (params.extend [testVar]) mainEntry
        env₀ ∧
      (EventLang.cortex (.unordered Γ')).initEnvWF params
        { mainEntry with frame := { mainFrame with body := lowerBody twoClasses mainFrame.body } }
        env₀ := by
  obtain ⟨Γ', hrun⟩ : ∃ Γ', run twoClasses = .ok Γ' := ⟨_, rfl⟩
  have hbody : ∀ p ∈ twoClasses.procedures, ∀ b, p.body = some b →
      b = oneBlock [] ∨ b = gBody ∨ b = mainBody := by
    intro p hp b hb
    simp only [twoClasses, method, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> cases hb <;> simp
  have hc : SimCtx twoClasses := by
    refine ⟨?_, fun p hp b hb => labelsFree b (hbody p hp b hb), ?_, ?_, ⟨nofun, ?_⟩,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hk => nomatch hk⟩
    · intro p hp b hb lb hlb lhs owner meth args md hcmd dq hdq
      rcases hbody p hp b hb with rfl | rfl | rfl <;>
        simp only [oneBlock, gBody, mainBody, List.mem_cons, List.not_mem_nil, or_false] at hlb <;>
        subst hlb <;>
        simp only [List.mem_cons, reduceCtorEq, IRCmd.virtualCall.injEq, List.not_mem_nil,
          or_false, false_or] at hcmd
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hcmd
      rw [targets, List.mem_singleton] at hdq
      subst hdq
      exact ⟨by decide, by decide⟩
    · intro p hp b hb lb hlb lhs owner meth args md hcmd
      rcases hbody p hp b hb with rfl | rfl | rfl <;>
        simp only [oneBlock, gBody, mainBody, List.mem_cons, List.not_mem_nil, or_false] at hlb <;>
        subst hlb <;>
        simp only [List.mem_cons, reduceCtorEq, IRCmd.virtualCall.injEq, List.not_mem_nil,
          or_false, false_or] at hcmd
      obtain ⟨-, -, -, rfl, -⟩ := hcmd
      exact List.cons_ne_nil _ _
    · decide +kernel
    · simp [Program.ctx, eraseMono, eraseRefs, eraseRefsList, constrainedValueTy, constrainedBase,
        isRefName, twoClasses, UnorderedProgram.findComposite?, LMonoTy.bool]
  have hpre : FramePre twoClasses mainEntry := ⟨⟨_, rfl, rfl⟩, nofun⟩
  have hwf : CortexInitEnvWF (Program.unordered twoClasses).ctx (params.extend [testVar])
      mainFrame env₀ :=
    initEnvWF_of _ (by decide) (by decide) (by decide) (by simp [programFields, Program.ctx,
      twoClasses]) (fun p hp b hb => by
        simp only [Program.ctx, twoClasses, method, List.mem_cons, List.not_mem_nil,
          or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl <;> cases hb <;> exact ⟨by simp, .nil, rfl⟩)
      (by simp [Program.ctx, twoClasses, method, entryHeapVar]) rfl
  exact ⟨Γ', hrun, lowerBody_declared (by decide) (labelsFree _ (by simp)), hc, hpre, hwf,
    (lowerDispatch_overapproximates hrun hc params mainEntry _ rfl hpre env₀ env₀ rfl
      hwf).2.2.2⟩

end Cortex.LowerDispatch.Examples
