/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import all Strata.Languages.Cortex.SafeRefsProps
import Strata.Languages.Cortex.HeapExplicitCorrect
import all Strata.Languages.Cortex.HeapExplicit
import Strata.Languages.Core.InstWellFormedSemanticsEval
import Strata.Languages.Core.FactoryOpsEvalProps.IntEvalProps
import Strata.DL.Imperative.CmdSemanticsProps
import all StrataTest.Languages.Cortex.HeapModelHelpers
import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalProps
import all Strata.DL.Lambda.Denote.LExprDenote
import all Strata.DL.Lambda.Denote.LExprDenoteCompute
import all Strata.DL.Lambda.DenoteEval.LExprDenoteEval
import all Strata.DL.Lambda.IntBoolFactory
import all Strata.DL.Lambda.Factory
import all Strata.Languages.Cortex.Semantics
import all Strata.Languages.Cortex.LangDef
import all Strata.Languages.Cortex.Module
import all Strata.Languages.Cortex.AST

/-! # A lawful heap model in which objects are allocated, and a run that allocates

The heap laws `HeapApiModel` and `RefTagModel` do not say that allocation is possible. This
file gives a lawful model of both in which it is, and derives a run of the relation that
allocates an object and reads its fields.

The model: an object, of the sort `Composite`, is an integer `a`, and a reference is `none` (`Null`)
or `some a`, the reference `Ref.ofComposite(a)` of the object `a`; `Ref.ofComposite` is an
isomorphism of the objects onto the references other than `Null` (`CompositeIso`). A tag is a
string: a tag constant is its name, so the arrays of distinct element types have distinct tags,
and every reference has the tag `Box$Tag`. A heap is an allocation counter `n` with one total map
per field. The allocated references are the `Ref.ofComposite(a)` with `0 ≤ a < n`. A location
set is a set of pairs of a reference and a field identity; `Heap.onlyModifies` compares the field
maps only, so an allocation, which changes only the counter, modifies no location. The model
declares no `Array.elem`, so it serves only programs without array types, for which the laws of
elements and lengths hold vacuously.

The program has one composite, `Box { v : int, next : Ref }`, a constrained type `Box` over
`Ref` by which the class `Box` erases to `Ref`, as after `ExposeRef`, and one procedure, `main`,
whose body declares `x : Ref`, `y : int` and `z : Ref`, then runs `x := new Box(v := 0, next := Null)`,
`y := x#v` and `z := x#next`.

## Key results

- `heapApi`, `refTag`: the model satisfies the heap laws and the reference laws of every
  program whose fields are among `Box.v : int` and `Box.next : Ref`.
- `newObj_model`, `newObj_exists`: in every heap of the model, `new Box` can allocate the
  reference `Ref.ofComposite(n)` of the counter `n`.
- `initEnvWF_alloc`: `CortexInitEnvWF` holds for `main`.
- `alloc_run`: from that environment, the execution of `main` runs to its end in
  `EventLang.cortex`, and ends with `x` the new reference, `y = 0` and `z = Null`.
- `alloc_nonvacuous`: the premise holds and a run through `new` and `readField` reaches the
  end.
- `safeStart_alloc`: the runs of `main` start with safe references.
- `heapExplicit_nonvacuous`: the premises of `heapExplicit_overapproximates` hold together on
  `boxProg`, and the theorem gives the output of `HeapExplicit` a run of `main` that reaches the
  end.
- `heapExplicit_premises_noConstr`: the premises of `heapExplicit_overapproximates` hold
  together on `holderProg`, whose body reads a reference out of a datatype value, in `fac`,
  whose factory declares no constructor.
- `boxTest_eval`: the type test `x instanceof Box` that `ExposeRef` builds has a value at
  every reference.
-/

namespace Cortex.Sem.AllocModelExamples

open Imperative Lambda HeapModel

/-! ## The model -/

/-- A heap of the model: the allocation counter and the values of the fields `v` and `next`
of every reference. -/
private structure HeapV where
  count : Nat
  v : Option Int → Int
  next : Option Int → Option Int

/-- A reference is allocated in `h` when it is `Ref.ofComposite(a)` with `0 ≤ a < h.count`. -/
private def HeapV.alloc (h : HeapV) : Option Int → Bool
  | none => false
  | some a => decide (0 ≤ a ∧ a < h.count)

/-- The carriers of the sorts the model interprets: references, heaps, location sets and
field identities. -/
private def carrier : String → List LSort → Type
  | "Ref", [] => Option Int
  | "Heap", [] => HeapV
  | "Locs", [] => Option Int → Bool → Bool
  | "FieldId", [] => Bool
  | "Composite", [] => Int
  | "Tag", [] => String
  | _, _ => Unit

private instance carrier_inhabited : TyConstrInterp.AllInhabited carrier where
  inhabited name args := by
    unfold carrier
    split
    · exact ⟨none⟩
    · exact ⟨⟨0, fun _ => 0, fun _ => none⟩⟩
    · exact ⟨fun _ _ => false⟩
    · exact ⟨false⟩
    · exact ⟨0⟩
    · exact ⟨""⟩
    · exact ⟨()⟩

/-- The interpretation of the operators. The field identity of `Box.v` is `false` and that
of `Box.next` is `true`. -/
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
  | "Locs.none", .tcons "Locs" [] => fun (_ : Option Int) (_ : Bool) => false
  | "Heap.read", .tcons "arrow" [.tcons "Heap" [], .tcons "arrow" [.tcons "Ref" [],
      .tcons "arrow" [.tcons "Field" [.tcons "int" []], .tcons "int" []]]] =>
    fun (h : HeapV) (o : Option Int) (_ : Unit) => h.v o
  | "Heap.read", .tcons "arrow" [.tcons "Heap" [], .tcons "arrow" [.tcons "Ref" [],
      .tcons "arrow" [.tcons "Field" [.tcons "Ref" []], .tcons "Ref" []]]] =>
    fun (h : HeapV) (o : Option Int) (_ : Unit) => h.next o
  | "Heap.write", .tcons "arrow" [.tcons "Heap" [], .tcons "arrow" [.tcons "Ref" [],
      .tcons "arrow" [.tcons "Field" [.tcons "int" []], .tcons "arrow" [.tcons "int" [],
      .tcons "Heap" []]]]] =>
    fun (h : HeapV) (o : Option Int) (_ : Unit) (w : Int) =>
      ({ h with v := fun p => if p = o then w else h.v p } : HeapV)
  | "Heap.write", .tcons "arrow" [.tcons "Heap" [], .tcons "arrow" [.tcons "Ref" [],
      .tcons "arrow" [.tcons "Field" [.tcons "Ref" []], .tcons "arrow" [.tcons "Ref" [],
      .tcons "Heap" []]]]] =>
    fun (h : HeapV) (o : Option Int) (_ : Unit) (w : Option Int) =>
      ({ h with next := fun p => if p = o then w else h.next p } : HeapV)
  | "Heap.allocated", .tcons "arrow" [.tcons "Heap" [], .tcons "arrow" [.tcons "Ref" [],
      .tcons "bool" []]] => fun (h : HeapV) (o : Option Int) => h.alloc o
  | "Heap.closed", .tcons "arrow" [.tcons "Heap" [], .tcons "bool" []] => fun (h : HeapV) =>
    @decide (∀ o, h.next o = none ∨ h.alloc (h.next o) = true) (Classical.propDecidable _)
  | "Heap.grows", .tcons "arrow" [.tcons "Heap" [], .tcons "arrow" [.tcons "Heap" [],
      .tcons "bool" []]] => fun (h h' : HeapV) =>
    @decide (∀ o, h.alloc o = true → h'.alloc o = true) (Classical.propDecidable _)
  | "Heap.onlyModifies", .tcons "arrow" [.tcons "Heap" [], .tcons "arrow" [.tcons "Heap" [],
      .tcons "arrow" [.tcons "Locs" [], .tcons "bool" []]]] =>
    fun (h h' : HeapV) (l : Option Int → Bool → Bool) =>
      @decide (∀ o, (l o false = false → h'.v o = h.v o) ∧
        (l o true = false → h'.next o = h.next o))
        (Classical.propDecidable _)
  | "Field.id", .tcons "arrow" [.tcons "Field" [.tcons "int" []], .tcons "FieldId" []] =>
    fun (_ : Unit) => false
  | "Field.id", .tcons "arrow" [.tcons "Field" [.tcons "Ref" []], .tcons "FieldId" []] =>
    fun (_ : Unit) => true
  | "Locs.mem", .tcons "arrow" [.tcons "Locs" [], .tcons "arrow" [.tcons "Ref" [],
      .tcons "arrow" [.tcons "FieldId" [], .tcons "bool" []]]] =>
    fun (l : Option Int → Bool → Bool) (o : Option Int) (k : Bool) => l o k
  | "Locs.at", .tcons "arrow" [.tcons "Ref" [], .tcons "arrow" [.tcons "FieldId" [],
      .tcons "Locs" []]] =>
    fun (p : Option Int) (j : Bool) (o : Option Int) (k : Bool) => decide (o = p ∧ k = j)
  | "Locs.object", .tcons "arrow" [.tcons "Ref" [], .tcons "Locs" []] =>
    fun (p : Option Int) (o : Option Int) (_ : Bool) => decide (o = p)
  | "Ref.ofComposite", .tcons "arrow" [.tcons "Composite" [], .tcons "Ref" []] =>
    fun (a : Int) => (some a : Option Int)
  | "Ref.composite", .tcons "arrow" [.tcons "Ref" [], .tcons "Composite" []] =>
    fun (o : Option Int) => o.getD 0
  | name, .tcons "Tag" [] => name
  | _, s => @default _ (SortDenote.inhabited carrier carrier_inhabited.inhabited s)


/-! ## The factory -/

/-- The names of the reference, tag and heap-API functions of the program. -/
private def apiNames : List String :=
  ["Null", "Ref.ofComposite", "Ref.composite", "Ref.tag", "Box$Tag", "Locs.none", "Heap.read",
    "Heap.write", "Heap.allocated", "Heap.closed", "Heap.grows", "Heap.onlyModifies", "Field.id",
    "Locs.mem", "Locs.at", "Locs.object", "Box.v", "Box.next"]

/-- The functions of the factory have distinct names. -/
private theorem funcs_nodup : ((funcs apiNames).toList.map (·.name.name)).Nodup := by decide

/-- The modeled factory of the program's runs. -/
private noncomputable abbrev fac : Core.Expression.Factory := HeapModel.fac apiNames carrier opI rfl

/-- A Boolean value of the model holds exactly when its Boolean is `true`. -/
private theorem holds {b : Bool} :
    (some ⟨carrier, .bool, b⟩ : Option SemValue) = some (HasBool.ttVal (P := Core.Expression) fac)
      ↔ b = true :=
  holds_iff

/-! ## The laws -/

/-- The tag of the arrays of `t` is the name `arrayTagName t`. -/
private theorem arrayTag_eval (t : LMonoTy) :
    apiEval fac [] (arrayTagT t) =
      some ⟨carrier, tagTy.substTyVars fun _ => .bool, (arrayTagName t : String)⟩ :=
  apiEval_of_Denotes (fun x hx => by simp [arrayTagT, LExpr.LExpr.getVars] at hx)
    (LExpr.typeCheck_to_HasTypeA rfl) rfl Denotes.op_ann

/-- The model satisfies the reference laws of a program whose composites are all `Box`. -/
private theorem refTag {Γ : UnorderedProgram} (hn : ∀ n ∈ refTagNames Γ, n ∈ "Bool.Not" :: apiNames)
    (hc : ∀ c ∈ Γ.composites, c.name = "Box") (ha : arrayTys Γ = []) : RefTagModel Γ fac where
  declared n h := name_mem funcs_nodup (hn n h)
  tagsDistinct c hc' d hd hne := absurd ((hc c hc').trans (hc d hd).symm) hne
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


/-- A reference of the model. -/
private abbrev RefV := Option Int
/-- A location set of the model. -/
private abbrev LocsV := Option Int → Bool → Bool

/-- A value of the model at the sort of `t`. -/
private abbrev sv (t : LMonoTy) (x : SortDenote carrier (t.substTyVars fun _ => .bool)) :
    SemValue :=
  ⟨carrier, _, x⟩

/-- The binding of the variable `n` to the value `x` of the sort of `t`. -/
private abbrev bnd (n : String) (t : LMonoTy)
    (x : SortDenote carrier (t.substTyVars fun _ => .bool)) : String × SemValue :=
  (n, sv t x)

/-- `Heap.allocated(h, o)` is the allocation of `o` in `h`. -/
private theorem allocated_eval (x : HeapV) (y : RefV) :
    apiEval fac [bnd "$h" heapTy x, bnd "$o" refTy y] (allocatedT (apiVar "$h") (apiVar "$o")) =
      some ⟨carrier, .bool, x.alloc y⟩ := by
  api_eval
  rfl

/-- `Heap.closed(h)` holds when every `next` of `h` is `Null` or allocated in `h`. -/
private theorem closed_eval (x : HeapV) :
    apiEval fac [bnd "$h" heapTy x] (closedT (apiVar "$h")) =
      some ⟨carrier, .bool, @decide (∀ o, x.next o = none ∨ x.alloc (x.next o) = true)
        (Classical.propDecidable _)⟩ := by
  api_eval
  rfl

/-- `o == Null` holds when `o` is `none`. -/
private theorem null_eval (y : RefV) :
    apiEval fac [bnd "$o" refTy y] (.eq Core.coreLoc (apiVar "$o") nullRef) =
      some ⟨carrier, .bool, @decide (y = none) (Classical.propDecidable _)⟩ := by
  api_eval
  rfl

/-- `Heap.grows(h, h')` holds when every reference allocated in `h` is allocated in `h'`. -/
private theorem grows_eval (x y : HeapV) :
    apiEval fac [bnd "$h" heapTy x, bnd "$h'" heapTy y] (growsT (apiVar "$h") (apiVar "$h'")) =
      some ⟨carrier, .bool,
        @decide (∀ o, x.alloc o = true → y.alloc o = true) (Classical.propDecidable _)⟩ := by
  api_eval
  rfl

/-- `Heap.onlyModifies(h, h', L)` holds when `h'` agrees with `h` on every field outside
`L`. -/
private theorem onlyMod_eval (a b : HeapV) (c : LocsV) :
    apiEval fac [bnd "$h" heapTy a, bnd "$h'" heapTy b, bnd "$L" locsTy c]
      (onlyModifiesT (apiVar "$h") (apiVar "$h'") (apiVar "$L")) =
    some ⟨carrier, .bool, @decide (∀ o, (c o false = false → b.v o = a.v o) ∧
      (c o true = false → b.next o = a.next o)) (Classical.propDecidable _)⟩ := by
  api_eval
  rfl

/-- `Locs.mem(L, o, k)` is the membership of `(o, k)` in `L`. -/
private theorem mem_eval (c : LocsV) (o : RefV) (k : Bool) :
    apiEval fac [bnd "$L" locsTy c, bnd "$o" refTy o, bnd "$k" fieldIdTy k]
      (locsMemT (apiVar "$L") (apiVar "$o") (apiVar "$k")) = some ⟨carrier, .bool, c o k⟩ := by
  api_eval
  rfl

/-- The field `Box.v`. -/
private abbrev fv : FieldRef := ⟨"Box", "v"⟩
/-- The field `Box.next`. -/
private abbrev fn : FieldRef := ⟨"Box", "next"⟩

/-- `Heap.read(h, o, Box.v)` is the value of `v` at `o` in `h`. -/
private theorem readV_eval (x : HeapV) (y : RefV) :
    apiEval fac [bnd "$h" heapTy x, bnd "$o" refTy y]
      (readT .int (apiVar "$h") (apiVar "$o") (fieldConst fv .int)) =
    some ⟨carrier, LMonoTy.int.substTyVars fun _ => .bool, x.v y⟩ := by
  api_eval
  rfl

/-- `Heap.read(h, o, Box.next)` is the value of `next` at `o` in `h`. -/
private theorem readN_eval (x : HeapV) (y : RefV) :
    apiEval fac [bnd "$h" heapTy x, bnd "$o" refTy y]
      (readT refTy (apiVar "$h") (apiVar "$o") (fieldConst fn refTy)) =
    some ⟨carrier, refTy.substTyVars fun _ => .bool, x.next y⟩ := by
  api_eval
  rfl

/-- `Heap.write(h, o, Box.v, w)` gives `v` the value `w` at `o`. -/
private theorem writeV_eval (x : HeapV) (y : RefV) (z : Int) :
    apiEval fac [bnd "$h" heapTy x, bnd "$o" refTy y, bnd "$w" .int z]
      (writeT .int (apiVar "$h") (apiVar "$o") (fieldConst fv .int) (apiVar "$w")) =
    some ⟨carrier, heapTy.substTyVars fun _ => .bool,
      ({ x with v := fun p => if p = y then z else x.v p } : HeapV)⟩ := by
  api_eval
  rfl

/-- `Heap.write(h, o, Box.next, w)` gives `next` the value `w` at `o`. -/
private theorem writeN_eval (x : HeapV) (y z : RefV) :
    apiEval fac [bnd "$h" heapTy x, bnd "$o" refTy y, bnd "$w" refTy z]
      (writeT refTy (apiVar "$h") (apiVar "$o") (fieldConst fn refTy) (apiVar "$w")) =
    some ⟨carrier, heapTy.substTyVars fun _ => .bool,
      ({ x with next := fun p => if p = y then z else x.next p } : HeapV)⟩ := by
  api_eval
  rfl

/-- `Locs.mem(L, o, Field.id(Box.v))` is the membership of `(o, false)` in `L`. -/
private theorem memV_eval (c : LocsV) (o : RefV) :
    apiEval fac [bnd "$L" locsTy c, bnd "$o" refTy o]
      (locsMemT (apiVar "$L") (apiVar "$o") (fieldIdT .int (fieldConst fv .int))) =
    some ⟨carrier, .bool, c o false⟩ := by
  api_eval
  rfl

/-- `Locs.mem(L, o, Field.id(Box.next))` is the membership of `(o, true)` in `L`. -/
private theorem memN_eval (c : LocsV) (o : RefV) :
    apiEval fac [bnd "$L" locsTy c, bnd "$o" refTy o]
      (locsMemT (apiVar "$L") (apiVar "$o") (fieldIdT refTy (fieldConst fn refTy))) =
    some ⟨carrier, .bool, c o true⟩ := by
  api_eval
  rfl

/-- A write of `Box.v` at `o` modifies only the location of `o` and `Box.v`. -/
private theorem writeOnlyModV_holds (x : HeapV) (y : RefV) (z : Int) :
    apiHolds fac [bnd "$h" heapTy x,
        bnd "$h'" heapTy ({ x with v := fun p => if p = y then z else x.v p } : HeapV),
        bnd "$o" refTy y]
      (onlyModifiesT (apiVar "$h") (apiVar "$h'")
        (locsAtT (apiVar "$o") (fieldIdT .int (fieldConst fv .int)))) := by
  api_eval
  refine some_bool (@decide_eq_true _ (Classical.propDecidable _)
    fun p => ⟨fun hp => ?_, fun _ => rfl⟩)
  have hp' : decide (p = y ∧ false = false) = false := hp
  exact ite_eq_right fun h => by simp [h] at hp'

/-- A write of `Box.next` at `o` modifies only the location of `o` and `Box.next`. -/
private theorem writeOnlyModN_holds (x : HeapV) (y z : RefV) :
    apiHolds fac [bnd "$h" heapTy x,
        bnd "$h'" heapTy ({ x with next := fun p => if p = y then z else x.next p } : HeapV),
        bnd "$o" refTy y]
      (onlyModifiesT (apiVar "$h") (apiVar "$h'")
        (locsAtT (apiVar "$o") (fieldIdT refTy (fieldConst fn refTy)))) := by
  api_eval
  refine some_bool (@decide_eq_true _ (Classical.propDecidable _)
    fun p => ⟨fun _ => rfl, fun hp => ?_⟩)
  have hp' : decide (p = y ∧ true = true) = false := hp
  exact ite_eq_right fun h => by simp [h] at hp'

/-- The fields `Box.v : int` and `Box.next : Ref` that the model interprets. -/
private def ModelFields (Γ : UnorderedProgram) : Prop :=
  ∀ r d, (r, d) ∈ programFields Γ →
    (r = fv ∧ fieldMonoTy Γ d = .int) ∨ (r = fn ∧ fieldMonoTy Γ d = refTy)

/-- `Locs.mem(Locs.at(p, j), o, k)` holds exactly when `o == p` and `k == j`. -/
private theorem memAt_law : ∀ p j o k, IsOfTy fac p refTy → IsOfTy fac j fieldIdTy →
    IsOfTy fac o refTy → IsOfTy fac k fieldIdTy →
    (apiHolds fac [("$p", p), ("$j", j), ("$o", o), ("$k", k)]
        (locsMemT (locsAtT (apiVar "$p") (apiVar "$j")) (apiVar "$o") (apiVar "$k")) ↔
      apiHolds fac [("$p", p), ("$o", o)] (.eq Core.coreLoc (apiVar "$o") (apiVar "$p")) ∧
        apiHolds fac [("$j", j), ("$k", k)] (.eq Core.coreLoc (apiVar "$k") (apiVar "$j"))) := by
  intro p j o k hp hj ho hk
  obtain ⟨yp, rfl⟩ := ofTy hp
  obtain ⟨yj, rfl⟩ := ofTy hj
  obtain ⟨yo, rfl⟩ := ofTy ho
  obtain ⟨yk, rfl⟩ := ofTy hk
  change RefV at yp yo
  change Bool at yj yk
  have e1 : apiEval fac [bnd "$p" refTy yp, bnd "$j" fieldIdTy yj, bnd "$o" refTy yo,
      bnd "$k" fieldIdTy yk]
      (locsMemT (locsAtT (apiVar "$p") (apiVar "$j")) (apiVar "$o") (apiVar "$k")) =
      some ⟨carrier, .bool, decide (yo = yp ∧ yk = yj)⟩ := by
    api_eval
    rfl
  have e2 : apiEval fac [bnd "$p" refTy yp, bnd "$o" refTy yo]
      (.eq Core.coreLoc (apiVar "$o") (apiVar "$p")) =
      some ⟨carrier, .bool, @decide (yo = yp) (Classical.propDecidable _)⟩ := by
    api_eval
    rfl
  have e3 : apiEval fac [bnd "$j" fieldIdTy yj, bnd "$k" fieldIdTy yk]
      (.eq Core.coreLoc (apiVar "$k") (apiVar "$j")) =
      some ⟨carrier, .bool, @decide (yk = yj) (Classical.propDecidable _)⟩ := by
    api_eval
    rfl
  simp only [apiHolds, e1, e2, e3]
  rw [holds, holds, holds]
  simp only [decide_eq_true_eq]

/-- `Locs.mem(Locs.object(p), o, k)` holds exactly when `o == p`. -/
private theorem memObject_law : ∀ p o k, IsOfTy fac p refTy → IsOfTy fac o refTy →
    IsOfTy fac k fieldIdTy →
    (apiHolds fac [("$p", p), ("$o", o), ("$k", k)]
        (locsMemT (locsObjectT (apiVar "$p")) (apiVar "$o") (apiVar "$k")) ↔
      apiHolds fac [("$p", p), ("$o", o)] (.eq Core.coreLoc (apiVar "$o") (apiVar "$p"))) := by
  intro p o k hp ho hk
  obtain ⟨yp, rfl⟩ := ofTy hp
  obtain ⟨yo, rfl⟩ := ofTy ho
  obtain ⟨yk, rfl⟩ := ofTy hk
  change RefV at yp yo
  have e1 : apiEval fac [bnd "$p" refTy yp, bnd "$o" refTy yo, bnd "$k" fieldIdTy yk]
      (locsMemT (locsObjectT (apiVar "$p")) (apiVar "$o") (apiVar "$k")) =
      some ⟨carrier, .bool, decide (yo = yp)⟩ := by
    api_eval
    rfl
  have e2 : apiEval fac [bnd "$p" refTy yp, bnd "$o" refTy yo]
      (.eq Core.coreLoc (apiVar "$o") (apiVar "$p")) =
      some ⟨carrier, .bool, @decide (yo = yp) (Classical.propDecidable _)⟩ := by
    api_eval
    rfl
  simp only [apiHolds, e1, e2]
  rw [holds, holds]
  simp only [decide_eq_true_eq]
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

/-- The model satisfies the heap laws of a program whose fields are among `Box.v : int` and
`Box.next : Ref`. -/
private theorem heapApi {Γ : UnorderedProgram}
    (hn : ∀ n ∈ heapApiNames Γ, n ∈ "Bool.Not" :: apiNames) (hf : ModelFields Γ)
    (hnext : ∃ d, Γ.findField? fn = some d ∧ fieldMonoTy Γ d = refTy) :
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
    obtain ⟨x, rfl⟩ := ofTy hh0
    obtain ⟨y, rfl⟩ := ofTy hh1
    refine ((iff_of_eq (congrArg (· = _) (grows_eval x y))).trans holds_iff).trans
      ((@decide_eq_true_iff _ (Classical.propDecidable _)).trans ?_)
    refine ⟨fun h o ho ha => ?_, fun h o ha => ?_⟩
    · obtain ⟨q, rfl⟩ := ofTy ho
      exact (allocated_eval y q).trans (holds_iff.mpr (h q (holds_iff.mp
        ((allocated_eval x q).symm.trans ha))))
    · exact holds_iff.mp ((allocated_eval y o).symm.trans (h (bnd "$o" refTy o).2 ⟨rfl, rfl⟩
        ((allocated_eval x o).trans (holds_iff.mpr ha))))
  onlyModifiesRefl h L hh hL := by
    obtain ⟨x, rfl⟩ := ofTy hh
    obtain ⟨l, rfl⟩ := ofTy hL
    api_eval
    exact some_bool (@decide_eq_true _ (Classical.propDecidable _)
      fun _ => ⟨fun _ => rfl, fun _ => rfl⟩)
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
    have hsub' (q : RefV) (k : Bool) (hq : (l : LocsV) q k = false) : (m : LocsV) q k = false :=
      Bool.eq_false_iff.mpr fun hm => by
        simp [bool_inj ((mem_eval l q k).symm.trans (hsub (bnd "$o" refTy q).2
          (bnd "$k" fieldIdTy k).2 ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
          ((mem_eval m q k).trans (holds_iff.mpr hm))))] at hq
    refine (onlyMod_eval x0 x2 l).trans
      (some_bool (@decide_eq_true _ (Classical.propDecidable _)
        fun q => ⟨fun hq => ?_, fun hq => ?_⟩))
    · exact ((h12' q).1 (hsub' q false hq)).trans ((h01' q).1 hq)
    · exact ((h12' q).2 (hsub' q true hq)).trans ((h01' q).2 hq)
  memAt := memAt_law
  memObject := memObject_law
  fieldIdsDistinct r d hrd r' d' hrd' hne := by
    rcases hf r d hrd with ⟨rfl, hft⟩ | ⟨rfl, hft⟩ <;>
      rcases hf r' d' hrd' with ⟨rfl, hft'⟩ | ⟨rfl, hft'⟩
    all_goals first | exact absurd rfl hne | rw [hft, hft']
    all_goals api_eval
    all_goals exact some_bool (@decide_eq_false _ (Classical.propDecidable _) nofun)
  frame r d hrd h0 h1 L o hh0 hh1 hL ho hmod hnot := by
    obtain ⟨x0, rfl⟩ := ofTy hh0
    obtain ⟨x1, rfl⟩ := ofTy hh1
    obtain ⟨l, rfl⟩ := ofTy hL
    obtain ⟨y, rfl⟩ := ofTy ho
    have hm := @of_decide_eq_true _ (Classical.propDecidable _)
      (bool_inj ((onlyMod_eval x0 x1 l).symm.trans hmod))
    rcases hf r d hrd with ⟨rfl, hft⟩ | ⟨rfl, hft⟩ <;> rw [hft] at hnot ⊢
    · rw [readV_eval x1 y, readV_eval x0 y, (hm y).1 (bool_inj ((memV_eval l y).symm.trans hnot))]
    · rw [readN_eval x1 y, readN_eval x0 y, (hm y).2 (bool_inj ((memN_eval l y).symm.trans hnot))]
  readWriteSame r d hrd h o w h' hh ho hw hwr := by
    obtain ⟨x, rfl⟩ := ofTy hh
    obtain ⟨y, rfl⟩ := ofTy ho
    rcases hf r d hrd with ⟨rfl, hft⟩ | ⟨rfl, hft⟩ <;> rw [hft] at hw hwr ⊢ <;>
      obtain ⟨z, rfl⟩ := ofTy hw
    · cases (writeV_eval x y z).symm.trans hwr
      exact (readV_eval _ y).trans (congrArg (fun v => (some ⟨carrier, _, v⟩ : Option SemValue))
        (ite_eq_left rfl))
    · cases (writeN_eval x y z).symm.trans hwr
      exact (readN_eval _ y).trans (congrArg (fun v => (some ⟨carrier, _, v⟩ : Option SemValue))
        (ite_eq_left rfl))
  writeOnlyModifies r d hrd h o w h' hh ho hw hwr := by
    obtain ⟨x, rfl⟩ := ofTy hh
    obtain ⟨y, rfl⟩ := ofTy ho
    change RefV at y
    rcases hf r d hrd with ⟨rfl, hft⟩ | ⟨rfl, hft⟩ <;> rw [hft] at hw hwr ⊢ <;>
      obtain ⟨z, rfl⟩ := ofTy hw
    · cases (writeV_eval x y z).symm.trans hwr
      exact writeOnlyModV_holds x y z
    · cases (writeN_eval x y z).symm.trans hwr
      exact writeOnlyModN_holds x y z
  writeKeepsAllocated r d hrd h o w h' p hh ho hw hp hwr := by
    obtain ⟨x, rfl⟩ := ofTy hh
    obtain ⟨y, rfl⟩ := ofTy ho
    obtain ⟨q, rfl⟩ := ofTy hp
    rcases hf r d hrd with ⟨rfl, hft⟩ | ⟨rfl, hft⟩ <;> rw [hft] at hw hwr <;>
      obtain ⟨z, rfl⟩ := ofTy hw
    · cases (writeV_eval x y z).symm.trans hwr
      exact (allocated_eval _ q).trans (allocated_eval x q).symm
    · cases (writeN_eval x y z).symm.trans hwr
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
    obtain ⟨dn, hdn, hdnt⟩ := hnext
    constructor
    · intro hc
      refine ⟨fun r d hd o w ho hr => ?_, fun t ht => absurd ht (noElems hn)⟩
      have hall := @of_decide_eq_true _ (Classical.propDecidable _)
        (holds_iff.mp ((closed_eval x).symm.trans hc))
      obtain ⟨y, rfl⟩ := ofTy ho
      rcases hf r d (findField?_mem hd) with ⟨rfl, hft⟩ | ⟨rfl, hft⟩ <;> rw [hft] at hr
      · cases (readV_eval x y).symm.trans hr
        exact safeRef_of_isOfTy (t := .int) ⟨rfl, rfl⟩ (by decide) (by decide) (by decide)
      · cases (readN_eval x y).symm.trans hr
        refine safeRef_of_ref ⟨rfl, rfl⟩ ?_
        rcases hall y with h0 | h1
        · exact .inl ((null_eval _).trans
            (holds_iff.mpr (@decide_eq_true _ (Classical.propDecidable _) h0)))
        · exact .inr ((allocated_eval x _).trans (holds_iff.mpr h1))
    · rintro ⟨hc, -⟩
      refine (closed_eval x).trans
        (holds_iff.mpr (@decide_eq_true _ (Classical.propDecidable _) fun y => ?_))
      have hr : apiEval fac [bnd "$h" heapTy x, bnd "$o" refTy y]
          (readT (fieldMonoTy Γ dn) (apiVar "$h") (apiVar "$o") (fieldConst fn (fieldMonoTy Γ dn)))
          = some (sv refTy (x.next y)) := by
        rw [hdnt]
        exact readN_eval x y
      rcases (hc fn dn hdn (sv refTy y) _ ⟨rfl, rfl⟩ hr).self ⟨rfl, rfl⟩ with h0 | h1
      · exact .inl (@of_decide_eq_true _ (Classical.propDecidable _)
          (holds_iff.mp ((null_eval _).symm.trans h0)))
      · exact .inr (holds_iff.mp ((allocated_eval x _).symm.trans h1))

/-! ## Allocation -/

/-- Every reference has the tag of `Box`: the model maps every reference to `Box$Tag`. -/
private theorem tag_box (o : SemValue) (ho : IsOfTy fac o refTy) :
    apiHolds fac [("$o", o)] (.eq Core.coreLoc (tagOfT (apiVar "$o")) (tagConst "Box")) := by
  obtain ⟨y, rfl⟩ := ofTy ho
  api_eval
  exact some_bool (@decide_eq_true _ (Classical.propDecidable _) rfl)

/-- `Null` is `Null`: the null reference is a safe reference. -/
private theorem null_safe (h : SemValue) : SafeRef fac h (sv refTy none) :=
  safeRef_of_ref ⟨rfl, rfl⟩ (.inl (by
    api_eval
    exact some_bool (@decide_eq_true _ (Classical.propDecidable _) rfl)))

/-- In every heap of the model, `new Box` can allocate `Ref.ofComposite(n)` for the counter `n`:
the successor heap only increments the counter. -/
theorem newObj_model (h : HeapV) :
    NewObj fac (sv heapTy h) "Box" (sv refTy (some (h.count : Int)))
      (sv refTy (some (h.count : Int))) (sv heapTy { h with count := h.count + 1 }) := by
  refine ⟨.inr ⟨⟨rfl, rfl⟩, rfl⟩, (allocated_eval _ _).trans (some_bool (by simp [HeapV.alloc])),
    (allocated_eval _ _).trans (some_bool (by simp [HeapV.alloc, Int.lt_add_one_iff])),
    tag_box _ ⟨rfl, rfl⟩,
    fun o ho ha => ?_, ?_, ?_⟩
  · obtain ⟨q, rfl⟩ := ofTy ho
    have hq := bool_inj ((allocated_eval _ q).symm.trans ha)
    rcases q with _ | a
    · cases hq
    · simp only [HeapV.alloc, decide_eq_true_eq] at hq
      rcases Int.lt_or_eq_of_le (Int.lt_add_one_iff.mp (by simpa using hq.2)) with hlt | rfl
      · exact .inl ((allocated_eval _ _).trans (some_bool (by simp [HeapV.alloc, hq.1, hlt])))
      · exact .inr rfl
  · refine (grows_eval _ _).trans (some_bool (@decide_eq_true _ (Classical.propDecidable _) ?_))
    rintro (_ | a) ha
    · cases ha
    · simp only [HeapV.alloc, decide_eq_true_eq] at ha ⊢
      omega
  · api_eval
    exact some_bool (@decide_eq_true _ (Classical.propDecidable _)
      fun _ => ⟨fun _ => rfl, fun _ => rfl⟩)

/-! ## The type test -/

/-- The test `x instanceof Box` as `ExposeRef` lowers it (`ExposeRef.typeTest`, pinned in
`HeapExplicitRefusals.lean`): `x` is not `Null` and its tag is `Box$Tag`. -/
private def boxTest : Expr :=
  andT (notT (.eq Core.coreLoc (apiVar "$o") nullRef))
    (.eq Core.coreLoc (tagOfT (apiVar "$o")) (tagConst "Box"))

/-- The lowered type test has a value at every reference: the relation has a run past the
command that assigns it. The model leaves `Bool.And` uninterpreted, so the value is the model's
choice. -/
theorem boxTest_eval (y : RefV) : ∃ b, apiEval fac [bnd "$o" refTy y] boxTest =
    some ⟨carrier, .bool, b⟩ := by
  refine ⟨?w, ?h⟩
  case h =>
    unfold boxTest andT notT
    api_eval
    rfl

/-! ## The program -/

/-- A body of one block, `b0`, running `cmds` and returning. -/
private def oneBlock (cmds : List IRCmd) : Body :=
  { cfg := { entry := "b0", blocks := [("b0", { cmds, transfer := .finish .empty })] },
    handlers := [] }

/-- The variable `n`. -/
private abbrev var (n : String) : Core.Expression.Ident := ⟨n, ()⟩

/-- The initializers of the `new` of `main`: `v := 0`, `next := Null`. -/
private def boxInits : List (FieldRef × Expr) :=
  [(fv, .const Core.coreLoc (.intConst 0)), (fn, nullRef)]

/-- The body of `main`: it declares `x : Ref`, `y : int` and `z : Ref`, then runs
`x := new Box(v := 0, next := Null)`, `y := x#v` and `z := x#next`. The references are of type `Ref`, as the classes
are after `ExposeRef`. -/
private def allocBody : Body :=
  oneBlock [.cmd (.init (var "x") (.forAll [] refTy) .nondet .empty),
    .cmd (.init (var "y") (.forAll [] .int) .nondet .empty),
    .cmd (.init (var "z") (.forAll [] refTy) .nondet .empty),
    .new (var "x") "Box" boxInits .empty,
    .readField (var "y") (mkFvar "x") fv .empty,
    .readField (var "z") (mkFvar "x") fn .empty]

/-- The program: the composite `Box` with the fields `v : int` and `next : Ref`, the constrained
type `Box` over `Ref` with the constraint `true`, by which the class `Box` erases to `Ref`, as
after `ExposeRef`, and the procedure `main`. -/
private def boxProg : UnorderedProgram :=
  { composites := [
      { name := "Box", extending := [],
        fields := [{ name := "v", ty := .forAll [] .int },
          { name := "next", ty := .forAll [] refTy }] }],
    constrained := [
      { name := "Box", base := .forAll [] refTy, binder := ⟨"o", ()⟩,
        constraint := .const Core.coreLoc (.boolConst true), free := true }],
    procedures := [
      { name := "main", inputs := [], outputs := [], throws := none, body := some allocBody }] }

/-- The program context of the runs. -/
private abbrev Γ₀ : UnorderedProgram := (Program.unordered boxProg).ctx

/-- The frame of a run of `main`. -/
private def allocFrame : Frame := ⟨allocBody, none, [], [], "main"⟩

/-- The entry of a run of `main`: its frame, and its postconditions, which are none. -/
private def allocEntry : Entry := ⟨allocFrame, []⟩

/-- The heap the runs start from: nothing is allocated, every `v` is 0 and every `next` is
`Null`. -/
private def heap₀ : HeapV := ⟨0, fun _ => 0, fun _ => none⟩

/-- The initial environment: only `$entryHeap` is bound, to `heap₀`, and the factory is the
model's. -/
private noncomputable def env₀ : Imperative.Env Core.Expression :=
  ⟨fun x => if x = entryHeapVar then some (sv heapTy heap₀) else none, fac⟩

/-- The type `int` reads as itself. -/
private theorem eraseMono_int : eraseMono Γ₀ .int = .int := by
  simp [eraseMono, eraseRefs, eraseRefsList, constrainedValueTy, constrainedBase, isRefName,
    arrayElem?, UnorderedProgram.findComposite?, boxProg, Program.ctx, LMonoTy.int]

/-- The composite type `Box` reads as `Ref`. -/
private theorem eraseMono_box : eraseMono Γ₀ (tcon "Box") = refTy := by
  simp [eraseMono, eraseRefs, eraseRefsList, constrainedValueTy, constrainedBase, isRefName,
    arrayElem?, UnorderedProgram.findComposite?, boxProg, Program.ctx, refTy, tcon]

/-- A variable declared `int` holds an integer. -/
private theorem eraseTy_int : eraseTy Γ₀ (.forAll [] .int) = .forAll [] .int :=
  congrArg _ eraseMono_int

/-- The type `Ref` reads as itself. -/
private theorem eraseMono_ref : eraseMono Γ₀ refTy = refTy := by
  simp [eraseMono, eraseRefs, eraseRefsList, constrainedValueTy, constrainedBase, isRefName,
    arrayElem?, UnorderedProgram.findComposite?, boxProg, Program.ctx, refTy]

/-- A variable declared `Ref` holds a reference. -/
private theorem eraseTy_ref : eraseTy Γ₀ (.forAll [] refTy) = .forAll [] refTy :=
  congrArg _ eraseMono_ref

/-- The field `v` of `Box` has type `int`. -/
private theorem fieldMonoTy_v : fieldMonoTy Γ₀ ⟨"v", .forAll [] .int⟩ = .int := eraseMono_int

/-- The field `next` of `Box` has type `Ref`. -/
private theorem fieldMonoTy_next : fieldMonoTy Γ₀ ⟨"next", .forAll [] refTy⟩ = refTy :=
  eraseMono_ref

/-- The initial-environment well-formedness `CortexInitEnvWF` holds for `main`. -/
theorem initEnvWF_alloc (params : Core.Logic.InitEnvWFParams) :
    CortexInitEnvWF Γ₀ params allocFrame env₀ where
  toWellFormedSemanticEval := Core.coreEvaluator_WellFormedSemanticEval fac
    (get_funcs funcs_nodup (g := (boolNotFunc (T := Core.CoreLParams)).func) (by simp [funcs]))
  storeWellDefined x v h := by
    simp only [env₀] at h
    split at h
    · cases h
      rfl
    · cases h
  refTag := refTag (by decide) (by decide) (by decide)
  heapApi := heapApi (by decide) (hnext := ⟨_, rfl, fieldMonoTy_next⟩) fun r d h => by
    simp only [programFields, boxProg, Program.ctx, List.flatMap_cons, List.flatMap_nil,
      List.map_cons, List.map_nil, List.append_nil, List.mem_cons, List.not_mem_nil,
      or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨rfl, fieldMonoTy_v⟩
    · exact .inr ⟨rfl, fieldMonoTy_next⟩
  procsWF p hp b hb := by
    simp only [boxProg, Program.ctx, List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    cases hb
    exact ⟨.nil, .nil, rfl⟩
  entryHandlers := rfl
  entryReadsDefined x hx hnd := by
    simp_all [allocFrame, allocBody, oneBlock, Body.used, Body.declared, IRCmd.declared,
      IRCmd.exprs, IRCmd.updated, HasFvars.getFvars, LExpr.LExpr.getVars, mkFvar, boxInits, nullRef]
  entryDeclaredUndefined x hx := by
    simp only [env₀]
    split
    · simp_all [allocFrame, allocBody, oneBlock, Body.declared, IRCmd.declared, entryHeapVar]
    · rfl
  globalsTyped xt hx := by simp [boxProg, Program.ctx] at hx
  paramsTyped p hp xt hx := by
    cases hp
    simp at hx
  inputsBound xt hx := by simp [show (allocFrame.procOf Γ₀).inputs = [] from rfl] at hx
  entryHeap := ⟨sv heapTy heap₀, by simp [env₀], ⟨rfl, rfl⟩,
    fun o ho _ => .inl ⟨_, List.mem_singleton_self _, tag_box o ho⟩⟩
  entryRefsBound p _ hin x hx := by
    simp only [allocFrame, List.map_eq_nil_iff] at hin
    simp [refInputs, hin] at hx
  reservedFresh n hn h := by
    simp [env₀, hn] at h

/-- The runs of `main` from the initial environment start with safe references: the store binds
only the heap, the field `v` holds integers and the field `next` holds `Null`. -/
theorem safeStart_alloc : SafeStart (.unordered boxProg) allocFrame env₀ where
  storeSafe x v hx h := by simp [env₀, hx] at h
  heapClosed := by
    refine ⟨fun r d hd o w ho hr => ?_, fun t ht => by
      rw [show elemTys (Program.unordered boxProg).ctx = [] by decide] at ht; cases ht⟩
    have he : entryHeap env₀.factory env₀.store = sv heapTy heap₀ := by
      simp [entryHeap, env₀, entryHeapVar]
    rw [he] at hr ⊢
    obtain ⟨y, rfl⟩ := ofTy ho
    have h := findField?_mem hd
    simp only [programFields, boxProg, Program.ctx, List.flatMap_cons, List.flatMap_nil,
      List.map_cons, List.map_nil, List.append_nil, List.mem_cons, List.not_mem_nil,
      or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [fieldMonoTy_v] at hr
      cases (readV_eval heap₀ y).symm.trans hr
      exact safeRef_of_isOfTy (t := .int) ⟨rfl, rfl⟩ (by decide) (by decide) (by decide)
    · rw [fieldMonoTy_next] at hr
      cases (readN_eval heap₀ y).symm.trans hr
      exact null_safe _

/-! ## The run -/

/-- The store after `main` declares `x`, `y` and `z` with the values `Null`, 0 and `Null`. -/
private noncomputable def σ₃ : Store :=
  ((env₀.store.update (var "x") (sv refTy none)).update (var "y") (sv .int (0 : Int))).update
    (var "z") (sv refTy none)

/-- The heap after `x := new Box(v := 0, next := Null)`: the counter is 1, and the new reference `Ref.ofComposite(0)` has
the default values of its fields, `v = 0` and `next = Null`. -/
private def heap₁ : HeapV :=
  { count := 1, v := fun p => if p = some 0 then 0 else 0,
    next := fun p => if p = some 0 then none else none }

/-- The store after `main` reads `y := x#v`: `x` is the new object and `y` its `v`. -/
private noncomputable def σ₅ : Store :=
  (σ₃.update (var "x") (sv refTy (some 0))).update (var "y") (sv .int (0 : Int))

/-- The store at the end of `main`: `x` is the new object, `y` its `v` and `z` its `next`. -/
private noncomputable def σ₆ : Store := σ₅.update (var "z") (sv refTy none)

/-- A step that emits nothing, followed by a run, is a run with the run's events. -/
private theorem step_nil {x y z : CConfig} {τ : Trace Core.Expression}
    (h : StepCortex Γ₀ (EvalIRCmd Γ₀) x [] y)
    (t : ReflTransTrace (StepCortex Γ₀ (EvalIRCmd Γ₀)) y τ z) :
    ReflTransTrace (StepCortex Γ₀ (EvalIRCmd Γ₀)) x τ z :=
  .step _ _ _ _ _ h t

/-- The field `v` of `Box` is declared `int`. -/
private theorem findField_v : Γ₀.findField? fv = some ⟨"v", .forAll [] .int⟩ := rfl

/-- The field `next` of `Box` is declared `Ref`. -/
private theorem findField_n : Γ₀.findField? fn = some ⟨"next", .forAll [] refTy⟩ := rfl

/-- The events of the checks `cs`, each in the store it runs in: the store `σ`, with `$heap`
bound to the heap `h` where `σ` does not bind it (`heapStore`) for a check that reads `$heap`. -/
private noncomputable def chkEvents (cs : List (Cmd Core.Expression)) (f : Fac) (σ : Store)
    (h : SemValue) : Trace Core.Expression :=
  cs.flatMap fun c => Cmd.emittedEvents (P := Core.Expression) (eraseCmd Γ₀ c) f
    (if c.readsHeap then heapStore σ h else σ)

/-- The checks of a constrained type on `e` (`checkOf`) step from every configuration of `main`
that runs them in a state without exception, emitting their events (`chkEvents`): they are
assumptions. -/
private theorem checkOf_steps {cfg : CFG Label IBlock} {l : Label} {cs : List IRCmd}
    {tr : DetTransferCmd Label Core.Expression} {s : CState} (t : String) (e : Expr)
    {τ : Trace Core.Expression} {z : CConfig}
    (h : ReflTransTrace (StepCortex Γ₀ (EvalIRCmd Γ₀)) (.inBlock cfg l cs tr s) τ z)
    (hn : s.exn = none) :
    ReflTransTrace (StepCortex Γ₀ (EvalIRCmd Γ₀))
      (.inBlock cfg l ((checkOf Γ₀ false t e .empty).map .cmd ++ cs) tr s)
      (chkEvents (checkOf Γ₀ false t e .empty) s.env.factory s.env.store s.heap ++ τ) z := by
  unfold checkOf
  split
  · exact h
  · rename_i p hp
    simp only [Bool.false_eq_true, ↓reduceIte, chkEvents, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
    cases hr : (Cmd.assume (P := Core.Expression) s!"constraint_{t}" p .empty).readsHeap
    · exact .step _ _ _ _ _ (stepCmd (EvalIRCmd.base (σ' := s.env.store) .eval_assume
        (fun _ _ h' hne => absurd h' hne) hr) rfl hn) h
    · exact .step _ _ _ _ _ (stepCmd (.check hr .eval_assume) rfl hn) h

/-- The fields of a new `Box`: `v`, then `next`. -/
private theorem newFields_box :
    newFields Γ₀ "Box" = [(fv, ⟨"v", .forAll [] .int⟩), (fn, ⟨"next", .forAll [] refTy⟩)] :=
  rfl

/-- The initializer of `v` is `0`. -/
private theorem initExpr_v : boxInits.lookup fv = some (.const Core.coreLoc (.intConst 0)) := rfl

/-- The initializer of `next` is `Null`. -/
private theorem initExpr_next : boxInits.lookup fn = some nullRef := rfl

/-- The `new` of `main` lists both fields of `Box`. -/
private theorem listedFields_box : listedFields Γ₀ "Box" boxInits = newFields Γ₀ "Box" := rfl

/-- The writes of `new Box(v := 0, next := Null)` give the new reference `Ref.ofComposite(0)` the
values of its initializers: `v = 0` and `next = Null`. -/
private theorem newWrites_box :
    NewWrites Γ₀ fac σ₃ (sv heapTy heap₀) (sv refTy (some 0)) boxInits (listedFields Γ₀ "Box" boxInits)
      (sv heapTy { heap₀ with count := heap₀.count + 1 }) (sv heapTy heap₁) := by
  rw [listedFields_box, newFields_box]
  refine ⟨.const Core.coreLoc (.intConst 0), sv .int (0 : Int), _, findField_v,
    initExpr_v,
    by exact Core.eval_intConst fac σ₃ 0,
    safeRef_of_isOfTy (t := .int) ⟨rfl, rfl⟩ (by decide) (by decide) (by decide),
    by rw [fieldMonoTy_v]; exact ⟨rfl, rfl⟩,
    (congrArg (fun t => apiEval fac _ (writeT t _ _ (fieldConst fv t) _)) fieldMonoTy_v).trans
      (writeV_eval _ _ _), nullRef, sv refTy none, _, findField_n,
    initExpr_next,
    by
      show Core.Expression.eval fac σ₃ (eraseExpr Γ₀ nullRef) = _
      rw [show eraseExpr Γ₀ nullRef = nullRef by
        simp [eraseExpr, nullRef, LExpr.replaceUserProvidedType, eraseMono_ref]]
      exact Core.eval_op (m := Core.coreLoc) (a := refTy) "Null" (by decide) σ₃,
    null_safe _,
    by rw [fieldMonoTy_next]; exact ⟨rfl, rfl⟩,
    (congrArg (fun t => apiEval fac _ (writeT t _ _ (fieldConst fn t) _)) fieldMonoTy_next).trans
      (writeN_eval _ _ _), rfl⟩

/-- The events of the reads `y := x#v` and `z := x#next`: for each, the events of the read
(`readEvents`: for `next`, of a reference type, the assumption that the value read is `Null` or
allocated), then those of the assumption of the constraint of the field's declared type on the
value read (`checkOf`), if that type names a constrained type. -/
private noncomputable def runEvents : Trace Core.Expression :=
  readEvents Γ₀ fac (sv heapTy heap₁) (sv refTy (some 0)) fv ⟨"v", .forAll [] .int⟩ .empty ++
    (chkEvents (checkOf Γ₀ false (mangle .int) (mkFvar "y") .empty) fac σ₅ (sv heapTy heap₁) ++
      (readEvents Γ₀ fac (sv heapTy heap₁) (sv refTy (some 0)) fn ⟨"next", .forAll [] refTy⟩
          .empty ++
        chkEvents (checkOf Γ₀ false (mangle refTy) (mkFvar "z") .empty) fac σ₆
          (sv heapTy heap₁)))

/-- From the initial environment, the execution of `main` runs to its end, emitting the events
of its field reads (`runEvents`), and ends with `x` the reference `Ref.ofComposite(0)` that
`new Box` allocates, `y` the value 0 of its field `v` and `z` the value `Null` of its field
`next`. -/
theorem alloc_run :
    (EventLang.cortex (.unordered boxProg)).traceStar
      ((EventLang.cortex (.unordered boxProg)).stmtCfg allocEntry env₀) runEvents
      (.done { env₀ with store := σ₆ }) ∧
    σ₆ (var "x") = some (sv refTy (some 0)) ∧ σ₆ (var "y") = some (sv .int (0 : Int)) ∧
    σ₆ (var "z") = some (sv refTy none) := by
  have hwf := Core.coreEvaluator_WellFormedSemanticEvalVar fac
  refine ⟨?_, by simp [σ₆, σ₅, SemanticStore.update], by simp [σ₆, σ₅, SemanticStore.update],
    by simp [σ₆, SemanticStore.update]⟩
  have he : entryHeap env₀.factory env₀.store = sv heapTy heap₀ := by
    simp [entryHeap, env₀, entryHeapVar]
  have hc : entryChecks Γ₀ (allocEntry.frame.procOf Γ₀) = [] := rfl
  simp only [EventLang.cortex, Strata.Logic.EventLang.traceStar, Frame.entryCfg, he, hc,
    List.map_nil, StepProc.run_done_iff]
  refine ⟨⟨{ env₀ with store := σ₆ }, sv heapTy heap₁, none⟩, runEvents, rfl, ?_,
    by simp [allocEntry, ensuresEvents, postEvents]⟩
  refine step_nil (stepGoto (b := true)
    ((Core.coreEvaluator_WellFormedSemanticEvalVal fac).eval_tt _) rfl) ?_
  refine step_nil (stepFetch rfl rfl) ?_
  refine step_nil (stepCmd ((EvalIRCmd.base (evs := [])
    (.eval_init_unconstrained
      (InitState.of_update (v := sv refTy none) (by simp [env₀, entryHeapVar]))
      (by rw [eraseTy_ref]; exact ⟨rfl, rfl⟩) hwf)
    (safe_writes_update (v := sv refTy none) (null_safe _)) rfl)) rfl rfl) ?_
  refine step_nil (stepCmd ((EvalIRCmd.base (evs := [])
    (.eval_init_unconstrained (InitState.of_update (v := sv .int (0 : Int))
      (by simp [env₀, entryHeapVar, SemanticStore.update]))
      (by rw [eraseTy_int]; exact ⟨rfl, rfl⟩) hwf)
    (safe_writes_update (safeRef_of_isOfTy (t := .int) ⟨rfl, rfl⟩ (by decide) (by decide)
      (by decide))) rfl)) rfl rfl) ?_
  refine step_nil (stepCmd ((EvalIRCmd.base (evs := [])
    (.eval_init_unconstrained (InitState.of_update (v := sv refTy none)
      (by simp [env₀, entryHeapVar, SemanticStore.update]))
      (by rw [eraseTy_ref]; exact ⟨rfl, rfl⟩) hwf)
    (safe_writes_update (v := sv refTy none) (null_safe _)) rfl)) rfl rfl) ?_
  refine step_nil (stepCmd ((EvalIRCmd.new rfl (newObj_model heap₀) newWrites_box
    ⟨sv refTy none, .forAll [] refTy, by simp [SemanticStore.update], ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    (UpdateState.of_update (old := sv refTy none) (by simp [SemanticStore.update])))) rfl rfl) ?_
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_eq,
    List.nil_append, List.append_nil, checkedCmd, findField_v, findField_n,
    checkVar, fieldDeclTy, List.map_append, List.append_assoc, List.cons_append]
  refine .step _ _ _ _ _ (stepCmd (EvalIRCmd.readField
      (Core.eval_fvar fac (by simp [SemanticStore.update, heap₀]) rfl) (.inr ⟨⟨rfl, rfl⟩, rfl⟩)
      ((allocated_eval heap₁ (some 0)).trans (some_bool rfl)) rfl
      ((congrArg (fun t => apiEval fac _ (readT t _ _ (fieldConst fv t))) fieldMonoTy_v).trans
        (readV_eval heap₁ (some 0)))
      ⟨sv .int (0 : Int), .forAll [] .int, by simp [SemanticStore.update], ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      (UpdateState.of_update (old := sv .int (0 : Int)) (by simp [SemanticStore.update]))) rfl rfl)
      (checkOf_steps _ _ ?_ rfl)
  refine .step _ _ _ _ _ (stepCmd (EvalIRCmd.readField
      (Core.eval_fvar fac (by simp [SemanticStore.update, heap₀]) rfl) (.inr ⟨⟨rfl, rfl⟩, rfl⟩)
      ((allocated_eval heap₁ (some 0)).trans (some_bool rfl)) rfl
      ((congrArg (fun t => apiEval fac _ (readT t _ _ (fieldConst fn t))) fieldMonoTy_next).trans
        (readN_eval heap₁ (some 0)))
      ⟨sv refTy none, .forAll [] refTy, by simp [SemanticStore.update], ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      (UpdateState.of_update (old := sv refTy none) (by simp [SemanticStore.update]))) rfl rfl) ?_
  rw [← List.append_nil (chkEvents _ _ _ _)]
  exact checkOf_steps _ _ (step_nil (stepFinish rfl) (.refl _)) rfl

/-! ## No vacuous premise for the object commands -/

/-- Allocation is possible in every heap of the model: for every heap `h`, `new Box` has an
object, its reference and a successor heap that the postconditions of `Heap.new` allow. -/
theorem newObj_exists (h : SemValue) (hh : IsOfTy fac h heapTy) :
    ∃ v r h', NewObj fac h "Box" v r h' := by
  obtain ⟨x, rfl⟩ := ofTy hh
  exact ⟨_, _, _, newObj_model x⟩

/-- The premise `CortexInitEnvWF` of the Cortex trace-inclusion theorems holds for a program
that allocates an object and reads its fields, and from that environment the run reaches
the end of the program, through steps of `new` and `readField`. -/
theorem alloc_nonvacuous (params : Core.Logic.InitEnvWFParams) :
    ∃ ρ ρ' τ, (EventLang.cortex (.unordered boxProg)).initEnvWF params allocEntry ρ ∧
      (EventLang.cortex (.unordered boxProg)).traceStar
        ((EventLang.cortex (.unordered boxProg)).stmtCfg allocEntry ρ) τ
        ((EventLang.cortex (.unordered boxProg)).terminalCfg ρ') :=
  ⟨env₀, _, _, initEnvWF_alloc params, alloc_run.1⟩

/-! ## The heap made explicit on the run -/

/-- `$heap` is not a prefix of a string whose characters do not start with those of `$heap`. -/
private theorem heap_off {s : String} (h : "$heap".toList.isPrefixOf s.toList = false) :
    "$heap".isPrefixOf s = false :=
  Bool.eq_false_iff.2 fun h' => Bool.false_ne_true (h.symm.trans (HeapExplicit.pfx_toList h'))

open HeapExplicit in
/-- The body of `main` lowers, whatever its reference inputs and parameters. -/
private theorem lowerBody_alloc (ri rp : List Core.Expression.Ident) :
    ∃ b', lowerBody boxProg ri rp allocBody = .ok b' := by
  have hf : listedFields boxProg "Box" boxInits =
      [(fv, ⟨"v", .forAll [] .int⟩), (fn, ⟨"next", .forAll [] refTy⟩)] := rfl
  have hv : boxProg.findField? fv = some ⟨"v", .forAll [] .int⟩ := rfl
  have hn : boxProg.findField? fn = some ⟨"next", .forAll [] refTy⟩ := rfl
  simp only [lowerBody, allocBody, oneBlock, lowerCmd, List.flatMapM_cons,
    List.flatMapM_nil, List.mapM_cons, hf, initExpr_v, initExpr_next, hv, hn]
  simp [boxProg, refTy, LMonoTy.int,
    Bind.bind, Except.bind, Pure.pure, Except.pure]

open HeapExplicit in
/-- No field of `boxProg` has a type that erases to `Composite`. -/
private theorem fieldsNoComposite_box : fieldsNoComposite boxProg = true := by
  simp [fieldsNoComposite, programFields, fieldMonoTy, eraseMono, eraseRefs, eraseRefsList,
    constrainedValueTy, constrainedBase, arrayElem?, isRefName, UnorderedProgram.findComposite?,
    boxProg, refTy, compositeTy, LMonoTy.int]

open HeapExplicit in
/-- The class `Box` of `boxProg` erases to `Ref`, and no class is named `Ref`. -/
private theorem classesRef_box : classesRef boxProg = true := by
  simp [classesRef, eraseMono, eraseRefs, eraseRefsList, constrainedValueTy, constrainedBase,
    arrayElem?, isRefName, UnorderedProgram.findComposite?, boxProg, refTy]

open HeapExplicit in
/-- `HeapExplicit` accepts `boxProg`. -/
private theorem heapExplicit_ok : (HeapExplicit.run boxProg).isOk = true := by
  have ha : arrayFuncs boxProg = [] := by simp [arrayFuncs, show arrayTys boxProg = [] by decide]
  have hd : (declaredNames boxProg).find? (programNames boxProg).contains = none := by
    simp only [declaredNames, ha]
    simp [programNames, apiTypes, apiFuncs, fieldConsts, opaqueFunc, programFields,
      boxProg, fieldConstName, heapNewName, LFunc.mk, toString]
  have hr : (programNames boxProg ++ boxProg.procedures.flatMap procVarNames ++
      constraintVarNames boxProg).find? reservedName = none := by
    simp [programNames, procVarNames, constraintVarNames, boxProg, reservedName, heap_off,
      List.isPrefixOf, pfx, allocBody, oneBlock, Body.used, Body.declared, IRCmd.declared,
      IRCmd.exprs, IRCmd.updated, HasFvars.getFvars, LExpr.LExpr.getVars, mkFvar, heapVar,
      readHeapVar, Core.CoreIdent.mkOld, Core.CoreIdent.oldStr, boxInits, nullRef]
  have he : erasureStable boxProg = true := by
    simp [erasureStable, eraseMono, eraseRefs, eraseRefsList, constrainedValueTy, constrainedBase,
      arrayElem?, isRefName, UnorderedProgram.findComposite?, boxProg, refTy, tagTy, 
      fieldMonoTy, LMonoTy.int, LMonoTy.bool]
  have hb : (boxProg.procedures.all fun p => p.body.all fun b =>
      refVarsTyped boxProg p b && namesTyped boxProg p b && callsTyped boxProg p b) = true := by
    simp [boxProg, refVarsTyped, namesTyped, callsTyped, bodyRefVars, refParams, refLocals,
      isRefTy, declAgrees, declTyOf, allocBody, oneBlock, eraseTy, eraseMono, eraseRefs,
      eraseRefsList, arrayElem?, constrainedValueTy, constrainedBase, isRefName,
      UnorderedProgram.findComposite?, refTy, LMonoTy.int]
  have hie : inputError? boxProg = none := by
    simp only [inputError?, show badInit? boxProg = none by decide +kernel, fieldsNoComposite_box]
    simp +decide [boxProg, allocBody, oneBlock, heapCmdTyped, newInitsOff, newCanon, canonInits,
      newFields, List.lookup,
      programFields, UnorderedProgram.isSubtypeTy, UnorderedProgram.isSubtypeTy.go, arrayDepth,
      UnorderedProgram.isSubtype, UnorderedProgram.isSubtype.go,
      refTyped, declAnn, declTyOf, eraseTy, eraseMono, eraseRefs, eraseRefsList,
      constrainedValueTy, constrainedBase, arrayElem?, isRefName, UnorderedProgram.findComposite?,
      refTy, tcon, LMonoTy.int, boxInits, eraseExpr, mkFvar,
      LExpr.replaceUserProvidedType, HasFvars.getFvars, LExpr.LExpr.getVars, LTy.toMonoType?,
      pfx, nullRef, LExpr.annotateFvars, fv, fn]
    rfl
  unfold run
  dsimp only
  rw [hd, hr, he, show heapNewClean boxProg = true by decide +kernel, hb,
    show (paramsOldClean boxProg && paramsDistinct boxProg && fieldsDotFree boxProg &&
      constraintsClosed boxProg) = true by decide +kernel, classesRef_box, hie]
  obtain ⟨p, hp, hm⟩ : ∃ p, boxProg.procedures = [p] ∧ p.body = some allocBody := ⟨_, rfl, rfl⟩
  obtain ⟨b', hl⟩ := lowerBody_alloc (entryRefInputs boxProg p) (refParams boxProg p)
  rw [hp]
  simp only [List.mapM_cons, List.mapM_nil, hm, Option.mapM_some, hl]
  rfl

/-- The premises of `heapExplicit_overapproximates` hold together on `boxProg` and the run of
`main` from `env₀`: `HeapExplicit` accepts the program, the entry lowers, it names nothing
with the prefix `$heap` and its frame's body is the body of `main` (`EntryPre`), the input's initial environment
`env₀` and the output's, `env₀` with its entry heap in `$heap`, are related by `heapRin` with the
input's starting safe (`heapRinSafe`), and `CortexInitEnvWF` holds for `env₀`. The theorem then
gives the output program a run of the lowered `main` from the output's initial environment that
reaches the end, the image of the run of `alloc_run`. -/
theorem heapExplicit_nonvacuous (params : Core.Logic.InitEnvWFParams)
    (hheap : ∀ p ∈ params.prefixIdents, ¬ p.toList.isPrefixOf HeapExplicit.heapVar.toList) :
    ∃ Γ' st' ρ₀', HeapExplicit.run boxProg = .ok Γ' ∧
      HeapExplicit.lowerEntry boxProg allocEntry = some st' ∧
      HeapExplicit.EntryPre boxProg allocEntry ∧ HeapExplicit.heapRinSafe boxProg env₀ ρ₀' ∧
      (EventLang.cortex (.unordered boxProg)).initEnvWF (params.extend [HeapExplicit.pfx])
        allocEntry env₀ ∧
      ∃ ρ' τ, (EventLang.cortex (.unordered Γ')).traceStar
        ((EventLang.cortex (.unordered Γ')).stmtCfg st' ρ₀') τ
        ((EventLang.cortex (.unordered Γ')).terminalCfg ρ') := by
  obtain ⟨Γ', hrun⟩ : ∃ Γ', HeapExplicit.run boxProg = .ok Γ' := by
    have hok := heapExplicit_ok
    revert hok
    cases HeapExplicit.run boxProg with
    | ok Γ' => exact fun _ => ⟨Γ', rfl⟩
    | error e => exact nofun
  obtain ⟨st', hlow⟩ : ∃ st', HeapExplicit.lowerEntry boxProg allocEntry = some st' := by
    obtain ⟨b', hl⟩ := lowerBody_alloc (HeapExplicit.frameRefInputs boxProg allocFrame)
      (HeapExplicit.frameRefParams boxProg allocFrame)
    refine ⟨{ allocEntry with frame := { allocFrame with body := b' } }, ?_⟩
    unfold HeapExplicit.lowerEntry HeapExplicit.lowerFrame
    rw [show allocEntry.frame = allocFrame from rfl, show allocFrame.body = allocBody from rfl,
      hl]
    rfl
  have hfr : HeapExplicit.EntryPre boxProg allocEntry := by
    refine ⟨⟨?_, by simp [allocEntry]⟩, _, rfl, rfl⟩
    simp [HeapExplicit.FrameFresh, allocEntry, allocFrame, allocBody, oneBlock, Body.used,
      Body.declared, IRCmd.declared, IRCmd.exprs,
      IRCmd.updated, HasFvars.getFvars, LExpr.LExpr.getVars, mkFvar, HeapExplicit.pfx, heap_off,
      List.isPrefixOf, boxInits, nullRef]
  have hρ : HeapExplicit.heapRinSafe boxProg env₀
      ⟨env₀.store.update (HeapExplicit.ident HeapExplicit.heapVar) (entryHeap fac env₀.store),
        fac⟩ :=
    ⟨⟨rfl, rfl⟩, safeStart_alloc.storeSafe, safeStart_alloc.heapClosed⟩
  have hwf := initEnvWF_alloc (params.extend [HeapExplicit.pfx])
  obtain ⟨-, hterm, -⟩ := HeapExplicit.heapExplicit_overapproximates hrun params hheap
    allocEntry st' hlow hfr env₀ _ hρ hwf
  obtain ⟨ρ', τ, ht, -⟩ := hterm _ _ alloc_run.1
  exact ⟨Γ', st', _, hrun, hlow, hfr, hρ, hwf, ρ', τ, ht⟩

/-! ## A program that reads a reference out of a datatype value -/

/-- The type `Holder`. -/
private def holderTy : LMonoTy := .tcons "Holder" []

/-- The datatype `Holder` with one constructor `Holder.mk (n : Ref)`. -/
private def holderDt : LDatatype Unit :=
  { name := "Holder", typeArgs := [],
    constrs := [{ name := ⟨"Holder.mk", ()⟩, args := [(⟨"n", ()⟩, refTy)] }],
    constrs_ne := rfl }

/-- The body of a `main` that declares `x : Ref`, puts it in a `Holder` with
`h := Holder.mk(x)` and reads it back with `y := Holder..n(h)`. -/
private def holderBody : Body :=
  oneBlock [.cmd (.init (var "x") (.forAll [] refTy) .nondet .empty),
    .cmd (.init (var "h") (.forAll [] holderTy)
      (.det (apiCall "Holder.mk" [refTy] holderTy [mkFvar "x"])) .empty),
    .cmd (.init (var "y") (.forAll [] refTy)
      (.det (apiCall "Holder..n" [holderTy] refTy [mkFvar "h"])) .empty)]

/-- `boxProg` with the datatype `Holder` and the `main` of `holderBody`. -/
private def holderProg : UnorderedProgram :=
  { boxProg with
    datatypes := [holderDt]
    procedures := [
      { name := "main", inputs := [], outputs := [], throws := none, body := some holderBody }] }

/-- The frame of a run of the `main` of `holderProg`. -/
private def holderFrame : Frame := ⟨holderBody, none, [], [], "main"⟩

/-- The entry of a run of `main` of `holderProg`: its frame, and its postconditions, which are
none. -/
private def holderEntry : Entry := ⟨holderFrame, []⟩

open HeapExplicit in
/-- `HeapExplicit` accepts `holderProg`. -/
private theorem heapExplicit_holder_ok : (HeapExplicit.run holderProg).isOk = true := by
  have ha : arrayFuncs holderProg = [] := by
    simp [arrayFuncs, show arrayTys holderProg = [] by decide]
  have hd : (declaredNames holderProg).find? (programNames holderProg).contains = none := by
    simp only [declaredNames, ha]
    simp [programNames, apiTypes, apiFuncs, fieldConsts, opaqueFunc, programFields,
      holderProg, boxProg, holderDt, fieldConstName, heapNewName, LFunc.mk, toString]
  have hr : (programNames holderProg ++ holderProg.procedures.flatMap procVarNames ++
      constraintVarNames holderProg).find? reservedName = none := by
    simp [programNames, procVarNames, constraintVarNames, holderProg, boxProg, holderDt,
      reservedName, heap_off, List.isPrefixOf, pfx, holderBody, oneBlock, Body.used,
      Body.declared, IRCmd.declared, IRCmd.exprs, IRCmd.updated, HasFvars.getFvars,
      LExpr.LExpr.getVars, mkFvar, apiCall, mkApp, heapVar, readHeapVar, Core.CoreIdent.mkOld,
      Core.CoreIdent.oldStr]
  have he : erasureStable holderProg = true := by
    simp [erasureStable, eraseMono, eraseRefs, eraseRefsList, constrainedValueTy, constrainedBase,
      arrayElem?, isRefName, UnorderedProgram.findComposite?, holderProg, boxProg, refTy, tagTy,
      fieldMonoTy, LMonoTy.int, LMonoTy.bool]
  have hb : (holderProg.procedures.all fun p => p.body.all fun b =>
      refVarsTyped holderProg p b && namesTyped holderProg p b &&
        callsTyped holderProg p b) = true := by
    simp [holderProg, refVarsTyped, namesTyped, callsTyped, bodyRefVars, refParams, refLocals,
      isRefTy, declAgrees, declTyOf, holderBody, oneBlock, eraseTy, eraseMono, eraseRefs,
      eraseRefsList, arrayElem?, constrainedValueTy, constrainedBase, isRefName,
      UnorderedProgram.findComposite?, boxProg, refTy, holderTy, LMonoTy.int]
  have hie : inputError? holderProg = none := by
    simp only [inputError?, show badInit? holderProg = none by decide +kernel,
      show fieldsNoComposite holderProg = true from fieldsNoComposite_box]
    simp [holderProg, holderBody, oneBlock, heapCmdTyped, newInitsOff, newCanon,
      boxProg, refTy, holderTy]
  unfold run
  dsimp only
  rw [hd, hr, he, show heapNewClean holderProg = true by decide +kernel, hb,
    show (paramsOldClean holderProg && paramsDistinct holderProg && fieldsDotFree holderProg &&
      constraintsClosed holderProg) = true by decide +kernel,
    show classesRef holderProg = true from classesRef_box, hie]
  decide +kernel

/-- The heap the runs start from is closed in `holderProg`, which has the composites of
`boxProg`. -/
private theorem heapClosed_holder :
    HeapClosed (Program.unordered holderProg).ctx env₀.factory
      (entryHeap env₀.factory env₀.store) :=
  HeapExplicit.heapClosed_congr (Γ₁ := (Program.unordered boxProg).ctx)
    (Γ₂ := (Program.unordered holderProg).ctx) rfl rfl (by decide) safeStart_alloc.heapClosed

/-- `CortexInitEnvWF` holds for the `main` of `holderProg` from `env₀`. -/
private theorem initEnvWF_holder (params : Core.Logic.InitEnvWFParams) :
    CortexInitEnvWF (Program.unordered holderProg).ctx params holderFrame env₀ where
  toWellFormedSemanticEval := (initEnvWF_alloc params).toWellFormedSemanticEval
  storeWellDefined := (initEnvWF_alloc params).storeWellDefined
  refTag := refTag (by decide) (by decide) (by decide)
  heapApi := heapApi (by decide) (hnext := ⟨_, rfl, fieldMonoTy_next⟩) fun r d h => by
    simp only [programFields, holderProg, boxProg, Program.ctx, List.flatMap_cons,
      List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil, List.mem_cons,
      List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨rfl, fieldMonoTy_v⟩
    · exact .inr ⟨rfl, fieldMonoTy_next⟩
  procsWF p hp b hb := by
    simp only [holderProg, Program.ctx, List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    cases hb
    exact ⟨.nil, .nil, rfl⟩
  entryHandlers := rfl
  entryReadsDefined x hx hnd := by
    simp_all [holderFrame, holderBody, oneBlock, Body.used, Body.declared, IRCmd.declared,
      IRCmd.exprs, IRCmd.updated, HasFvars.getFvars, LExpr.LExpr.getVars, mkFvar, apiCall, mkApp]
  entryDeclaredUndefined x hx := by
    simp only [env₀]
    split
    · simp_all [holderFrame, holderBody, oneBlock, Body.declared, IRCmd.declared, entryHeapVar]
    · rfl
  globalsTyped xt hx := by simp [holderProg, boxProg, Program.ctx] at hx
  paramsTyped p hp xt hx := by
    cases hp
    simp at hx
  inputsBound xt hx := by
    simp [show (holderFrame.procOf (Program.unordered holderProg).ctx).inputs = [] from rfl] at hx
  entryHeap := (initEnvWF_alloc params).entryHeap
  entryRefsBound p _ hin x hx := by
    simp only [holderFrame, List.map_eq_nil_iff] at hin
    simp [refInputs, hin] at hx
  reservedFresh := (initEnvWF_alloc params).reservedFresh

/-- The premises of `heapExplicit_overapproximates` hold together on `holderProg`, whose body
reads a reference out of a datatype value with the destructor `Holder..n`, in the model `fac`,
whose factory declares no constructor: `HeapExplicit` accepts the program, the entry lowers, it
names nothing with the prefix `$heap` and its frame's body is the body of `main` (`EntryPre`), the
input's initial environment `env₀` and the output's are related by `heapRin` with the input's
starting safe (`heapRinSafe`), and `CortexInitEnvWF` holds for `env₀`. In `fac` no value is a
constructor application, so every `Holder` value is safe by `SafeRef.atom`: the example covers
the premises only, not the deep case of `SafeRef` nor a run of the output. -/
theorem heapExplicit_premises_noConstr (params : Core.Logic.InitEnvWFParams) :
    ∃ Γ' st' ρ₀', HeapExplicit.run holderProg = .ok Γ' ∧
      HeapExplicit.lowerEntry holderProg holderEntry = some st' ∧
      HeapExplicit.EntryPre holderProg holderEntry ∧
      HeapExplicit.heapRinSafe holderProg env₀ ρ₀' ∧
      (EventLang.cortex (.unordered holderProg)).initEnvWF (params.extend [HeapExplicit.pfx])
        holderEntry env₀ := by
  obtain ⟨Γ', hrun⟩ : ∃ Γ', HeapExplicit.run holderProg = .ok Γ' := by
    have hok := heapExplicit_holder_ok
    revert hok
    cases HeapExplicit.run holderProg with
    | ok Γ' => exact fun _ => ⟨Γ', rfl⟩
    | error e => exact nofun
  obtain ⟨st', hlow⟩ : ∃ st', HeapExplicit.lowerEntry holderProg holderEntry = some st' := by
    have hp : HeapExplicit.frameProc holderProg holderFrame = holderProg.procedures.head? := by
      simp [HeapExplicit.frameProc, UnorderedProgram.findProcedure?, holderProg, holderFrame]
    apply Option.isSome_iff_exists.1
    simp only [HeapExplicit.lowerEntry, holderEntry, HeapExplicit.lowerFrame,
      HeapExplicit.frameRefInputs, HeapExplicit.frameRefParams, hp]
    decide +kernel
  refine ⟨Γ', st', ⟨env₀.store.update (HeapExplicit.ident HeapExplicit.heapVar)
      (entryHeap fac env₀.store), fac⟩, hrun, hlow,
    ⟨⟨?_, by simp [holderEntry]⟩, _, rfl, rfl⟩,
    ⟨⟨rfl, rfl⟩, safeStart_alloc.storeSafe, heapClosed_holder⟩,
    initEnvWF_holder (params.extend [HeapExplicit.pfx])⟩
  simp [HeapExplicit.FrameFresh, holderEntry, holderFrame, holderBody, oneBlock, Body.used, Body.declared,
    IRCmd.declared, IRCmd.exprs, IRCmd.updated, HasFvars.getFvars, LExpr.LExpr.getVars, mkFvar,
    apiCall, mkApp, HeapExplicit.pfx, heap_off, List.isPrefixOf]

end Cortex.Sem.AllocModelExamples
