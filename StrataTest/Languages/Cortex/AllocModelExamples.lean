/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import all Strata.Languages.Cortex.SafeRefsProps
import Strata.Languages.Cortex.HeapExplicit.HeapExplicitCorrect
import all Strata.Languages.Cortex.HeapExplicit.HeapExplicit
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
import all Strata.Languages.Cortex.Location

set_option allowUnsafeReducibility true

attribute [local semireducible] Lambda.LExpr.typeCheck

attribute [local semireducible]
  Lambda.LExpr.LExpr.getVars Lambda.LExpr.getOps Lambda.LExpr.getConsts
  Lambda.LExpr.collectFvarNames Lambda.LExpr.hasAbs Lambda.LExpr.hasBVar Lambda.LExpr.size
  Lambda.LExpr.eraseTypes Lambda.LExpr.freeVars Lambda.LExpr.substK Lambda.LExpr.liftBVars
  Lambda.LExpr.betaReduceK Lambda.LExpr.bvarUsed Lambda.LExpr.maxBvarMultiplicity
  Lambda.LExpr.noBetaRedex Lambda.LExpr.fullyAnnotated Lambda.LExpr.varClose
  Lambda.LExpr.lcAt Lambda.LExpr.substFvar Lambda.LExpr.substFvarLifting
  Lambda.LExpr.substFvars.substFvarsAux Lambda.LExpr.substFvarsBy
  Lambda.LExpr.substOps.substOpsAux Lambda.LExpr.substFvarsLifting.go
  Lambda.LExpr.replaceUserProvidedType Lambda.LExpr.allUserProvidedTypes
  Lambda.LExpr.binderAnnotations Lambda.LExpr.fvarAnnotations Lambda.LExpr.annotateFvars
  Lambda.LExpr.mapFvarNames Lambda.LExpr.opAnnots

/-! # A lawful heap model in which objects are allocated, and a run that allocates

The heap laws `HeapApiModel` and `RefTagModel` do not say that allocation is possible. This
file gives a lawful model of both in which it is, and derives a run of the relation that
allocates an object and reads its fields.

The model: an object, of the sort `$Composite`, is an integer `a`, and a nullable reference, of
the sort `NullableRef<$Composite>`, is `none` (`Null`) or `some a`. A tag is a string: a tag
constant is its name, so the arrays of distinct element types have distinct tags, and every
object has the tag `Box$Tag`. A heap is an allocation counter `n` with one total map per field.
The allocated objects are the `a` with `0 ≤ a < n`. A location set is a set of pairs of an object
and a field identity; `Heap.onlyModifies` compares the field maps only, so an allocation, which
changes only the counter, modifies no location. The model declares no `Array$length`, so it
serves only programs without array types, for which the laws of elements and lengths hold
vacuously.

The program has one composite, `Box { v : int, next : NullableRef<Box> }`, and one procedure,
`main`, whose body declares `x : Box`, `y : int` and `z : NullableRef<Box>`, then runs
`x := new Box(v := 0, next := Null)`, `y := x#v` and `z := x#next`. The heap the runs start from
holds one object, which the declaration of `x` chooses.

## Key results

- `heapApi`, `refTag`: the model satisfies the heap laws and the laws of the tags of every
  program whose fields are among `Box.v : int` and `Box.next : NullableRef<$Composite>`.
- `newObj_model`, `newObj_exists`: in every heap of the model, `new Box` can allocate the
  object `n` of the counter `n`.
- `initEnvWF_alloc`: `CortexInitEnvWF` holds for `main`.
- `alloc_run`: from that environment, the execution of `main` runs to its end in
  `EventLang.cortex`, and ends with `x` the new object, `y = 0` and `z = Null`.
- `alloc_nonvacuous`: the premise holds and a run through `new` and `readField` reaches the
  end.
- `safeStart_alloc`: the runs of `main` start with safe values.
- `heapExplicit_nonvacuous`: the premises of `heapExplicit_overapproximates` hold together on
  `boxProg`, and the theorem gives the output of `HeapExplicit` a run of `main` that reaches the
  end.
- `heapExplicit_premises_noConstr`: the premises of `heapExplicit_overapproximates` hold
  together on `holderProg`, whose body reads an object out of a datatype value, in `fac`,
  whose factory declares no constructor.
-/

namespace Cortex.Sem.AllocModelExamples

open Imperative Lambda HeapModel

/-! ## The model -/

/-- A heap of the model: the allocation counter and the values of the fields `v` and `next`
of every object. -/
private structure HeapV where
  count : Nat
  v : Int → Int
  next : Int → Option Int

/-- An object is allocated in `h` when it is an `a` with `0 ≤ a < h.count`. -/
private def HeapV.alloc (h : HeapV) (a : Int) : Bool := decide (0 ≤ a ∧ a < h.count)

/-- The carriers of the sorts the model interprets: objects, nullable references, heaps,
location sets and field identities. -/
private def carrier : String → List LSort → Type
  | "$Composite", [] => Int
  | "NullableRef", [.tcons "$Composite" []] => Option Int
  | "Heap", [] => HeapV
  | "Locs", [] => Int → Bool → Bool
  | "FieldId", [] => Bool
  | "Tag", [] => String
  | _, _ => Unit

private instance carrier_inhabited : TyConstrInterp.AllInhabited carrier where
  inhabited name args := by
    unfold carrier
    split
    · exact ⟨0⟩
    · exact ⟨none⟩
    · exact ⟨⟨0, fun _ => 0, fun _ => none⟩⟩
    · exact ⟨fun _ _ => false⟩
    · exact ⟨false⟩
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
  | "Null", .tcons "NullableRef" [.tcons "$Composite" []] => (none : Option Int)
  | "NullableRef..isNull", .tcons "arrow" [.tcons "NullableRef" [.tcons "$Composite" []],
      .tcons "bool" []] => fun (o : Option Int) => o.isNone
  | "NullableRef..value!", .tcons "arrow" [.tcons "NullableRef" [.tcons "$Composite" []],
      .tcons "$Composite" []] => fun (o : Option Int) => o.getD 0
  | "Composite.tag", .tcons "arrow" [.tcons "$Composite" [], .tcons "Tag" []] =>
    fun (_ : Int) => "Box$Tag"
  | "Locs.none", .tcons "Locs" [] => fun (_ : Int) (_ : Bool) => false
  | "Heap.read", .tcons "arrow" [.tcons "Heap" [], .tcons "arrow" [.tcons "$Composite" [],
      .tcons "arrow" [.tcons "Field" [.tcons "int" []], .tcons "int" []]]] =>
    fun (h : HeapV) (o : Int) (_ : Unit) => h.v o
  | "Heap.read", .tcons "arrow" [.tcons "Heap" [], .tcons "arrow" [.tcons "$Composite" [],
      .tcons "arrow" [.tcons "Field" [.tcons "NullableRef" [.tcons "$Composite" []]],
      .tcons "NullableRef" [.tcons "$Composite" []]]]] =>
    fun (h : HeapV) (o : Int) (_ : Unit) => h.next o
  | "Heap.write", .tcons "arrow" [.tcons "Heap" [], .tcons "arrow" [.tcons "$Composite" [],
      .tcons "arrow" [.tcons "Field" [.tcons "int" []], .tcons "arrow" [.tcons "int" [],
      .tcons "Heap" []]]]] =>
    fun (h : HeapV) (o : Int) (_ : Unit) (w : Int) =>
      ({ h with v := fun p => if p = o then w else h.v p } : HeapV)
  | "Heap.write", .tcons "arrow" [.tcons "Heap" [], .tcons "arrow" [.tcons "$Composite" [],
      .tcons "arrow" [.tcons "Field" [.tcons "NullableRef" [.tcons "$Composite" []]],
      .tcons "arrow" [.tcons "NullableRef" [.tcons "$Composite" []], .tcons "Heap" []]]]] =>
    fun (h : HeapV) (o : Int) (_ : Unit) (w : Option Int) =>
      ({ h with next := fun p => if p = o then w else h.next p } : HeapV)
  | "Heap.allocated", .tcons "arrow" [.tcons "Heap" [], .tcons "arrow" [.tcons "$Composite" [],
      .tcons "bool" []]] => fun (h : HeapV) (o : Int) => h.alloc o
  | "$Heap.closed", .tcons "arrow" [.tcons "Heap" [], .tcons "bool" []] => fun (h : HeapV) =>
    @decide (∀ o, (h.next o).isNone ∨ h.alloc ((h.next o).getD 0) = true)
      (Classical.propDecidable _)
  | "Heap.grows", .tcons "arrow" [.tcons "Heap" [], .tcons "arrow" [.tcons "Heap" [],
      .tcons "bool" []]] => fun (h h' : HeapV) =>
    @decide (∀ o, h.alloc o = true → h'.alloc o = true) (Classical.propDecidable _)
  | "Heap.onlyModifies", .tcons "arrow" [.tcons "Heap" [], .tcons "arrow" [.tcons "Heap" [],
      .tcons "arrow" [.tcons "Locs" [], .tcons "bool" []]]] =>
    fun (h h' : HeapV) (l : Int → Bool → Bool) =>
      @decide (∀ o, (l o false = false → h'.v o = h.v o) ∧
        (l o true = false → h'.next o = h.next o))
        (Classical.propDecidable _)
  | "Field.id", .tcons "arrow" [.tcons "Field" [.tcons "int" []], .tcons "FieldId" []] =>
    fun (_ : Unit) => false
  | "Field.id", .tcons "arrow" [.tcons "Field" [.tcons "NullableRef" [.tcons "$Composite" []]],
      .tcons "FieldId" []] =>
    fun (_ : Unit) => true
  | "Locs.mem", .tcons "arrow" [.tcons "Locs" [], .tcons "arrow" [.tcons "$Composite" [],
      .tcons "arrow" [.tcons "FieldId" [], .tcons "bool" []]]] =>
    fun (l : Int → Bool → Bool) (o : Int) (k : Bool) => l o k
  | "Locs.at", .tcons "arrow" [.tcons "$Composite" [], .tcons "arrow" [.tcons "FieldId" [],
      .tcons "Locs" []]] =>
    fun (p : Int) (j : Bool) (o : Int) (k : Bool) => decide (o = p ∧ k = j)
  | "Locs.object", .tcons "arrow" [.tcons "$Composite" [], .tcons "Locs" []] =>
    fun (p : Int) (o : Int) (_ : Bool) => decide (o = p)
  | name, .tcons "Tag" [] => name
  | _, s => @default _ (SortDenote.inhabited carrier carrier_inhabited.inhabited s)


/-! ## The factory -/

/-- The names of the tag and heap-API functions of the program. -/
private def apiNames : List String :=
  ["Composite.tag", "Box$Tag", "Locs.none", "Heap.read", "Heap.write", "Heap.allocated",
    "$Heap.closed", "Heap.grows", "Heap.onlyModifies", "Field.id", "Locs.mem", "Locs.at",
    "Locs.object", "Box.v", "Box.next"]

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
  apiEval_of_Denotes (fun x hx => by simp [arrayTagT] at hx)
    (LExpr.typeCheck_to_HasTypeA rfl) rfl Denotes.op_ann

/-- The model satisfies the laws of the tags of a program whose composites are all `Box`. -/
private theorem refTag {Γ : UnorderedProgram} (hn : ∀ n ∈ refTagNames Γ, n ∈ "Bool.Not" :: apiNames)
    (hc : ∀ c ∈ Γ.composites, c.name = "Box") (ha : arrayTys Γ = []) : RefTagModel Γ fac where
  declared n h := name_mem funcs_nodup (hn n h)
  tagsDistinct c hc' d hd hne := absurd ((hc c hc').trans (hc d hd).symm) hne
  arrayTagsDistinct t t' hne := LExpr.denoteEval_eq_false (arrayTag_eval t) (arrayTag_eval t')
    rfl fun h => hne (arrayTagName_inj (eq_of_heq (SemValue.mk.inj h).2.2))
  arrayTagsNotClass h := absurd ha h

/-- An object of the model. -/
private abbrev ObjV := Int
/-- A nullable reference of the model. -/
private abbrev NV := Option Int
/-- A location set of the model. -/
private abbrev LocsV := Int → Bool → Bool

/-- The erased nullable type `NullableRef<$Composite>`. -/
private abbrev nTy : LMonoTy := .tcons nullableName [compositeTy]

/-- A value of the model at the sort of `t`. -/
private abbrev sv (t : LMonoTy) (x : SortDenote carrier (t.substTyVars fun _ => .bool)) :
    SemValue :=
  ⟨carrier, _, x⟩

/-- The binding of the variable `n` to the value `x` of the sort of `t`. -/
private abbrev bnd (n : String) (t : LMonoTy)
    (x : SortDenote carrier (t.substTyVars fun _ => .bool)) : String × SemValue :=
  (n, sv t x)

/-- `Heap.allocated(h, o)` is the allocation of `o` in `h`. -/
private theorem allocated_eval (x : HeapV) (y : ObjV) :
    apiEval fac [bnd "$h" heapTy x, bnd "$o" compositeTy y]
      (allocatedT (apiVar "$h") (apiVar "$o")) = some ⟨carrier, .bool, x.alloc y⟩ := by
  api_eval
  rfl

/-- `$Heap.closed(h)` holds when every `next` of `h` is `Null` or holds an object allocated in
`h`. -/
private theorem closed_eval (x : HeapV) :
    apiEval fac [bnd "$h" heapTy x] (closedT (apiVar "$h")) =
      some ⟨carrier, .bool, @decide (∀ o, (x.next o).isNone ∨ x.alloc ((x.next o).getD 0) = true)
        (Classical.propDecidable _)⟩ := by
  api_eval
  rfl

/-- `isNull(o)` holds when `o` is `none`. -/
private theorem isNull_eval (y : NV) :
    apiEval fac [bnd "$o" nTy y] (isNullT nTy (apiVar "$o")) = some ⟨carrier, .bool, y.isNone⟩ := by
  unfold isNullT nullableName
  api_eval
  rfl

/-- `value!(o)` is the object `o` holds, `0` for `Null`. -/
private theorem value_eval (y : NV) :
    apiEval fac [bnd "$o" nTy y] (nullableValueT nTy (apiVar "$o")) =
      some (sv compositeTy (y.getD 0)) := by
  unfold nullableValueT nullableName
  api_eval
  rfl

/-- `Heap.grows(h, h')` holds when every object allocated in `h` is allocated in `h'`. -/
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
private theorem mem_eval (c : LocsV) (o : ObjV) (k : Bool) :
    apiEval fac [bnd "$L" locsTy c, bnd "$o" compositeTy o, bnd "$k" fieldIdTy k]
      (locsMemT (apiVar "$L") (apiVar "$o") (apiVar "$k")) = some ⟨carrier, .bool, c o k⟩ := by
  api_eval
  rfl

/-- The field `Box.v`. -/
private abbrev fv : FieldRef := ⟨"Box", "v"⟩
/-- The field `Box.next`. -/
private abbrev fn : FieldRef := ⟨"Box", "next"⟩

/-- `Heap.read(h, o, Box.v)` is the value of `v` at `o` in `h`. -/
private theorem readV_eval (x : HeapV) (y : ObjV) :
    apiEval fac [bnd "$h" heapTy x, bnd "$o" compositeTy y]
      (readT .int (apiVar "$h") (apiVar "$o") (fieldConst fv .int)) =
    some ⟨carrier, LMonoTy.int.substTyVars fun _ => .bool, x.v y⟩ := by
  api_eval
  rfl

/-- `Heap.read(h, o, Box.next)` is the value of `next` at `o` in `h`. -/
private theorem readN_eval (x : HeapV) (y : ObjV) :
    apiEval fac [bnd "$h" heapTy x, bnd "$o" compositeTy y]
      (readT nTy (apiVar "$h") (apiVar "$o") (fieldConst fn nTy)) =
    some ⟨carrier, nTy.substTyVars fun _ => .bool, x.next y⟩ := by
  api_eval
  rfl

/-- `Heap.write(h, o, Box.v, w)` gives `v` the value `w` at `o`. -/
private theorem writeV_eval (x : HeapV) (y : ObjV) (z : Int) :
    apiEval fac [bnd "$h" heapTy x, bnd "$o" compositeTy y, bnd "$w" .int z]
      (writeT .int (apiVar "$h") (apiVar "$o") (fieldConst fv .int) (apiVar "$w")) =
    some ⟨carrier, heapTy.substTyVars fun _ => .bool,
      ({ x with v := fun p => if p = y then z else x.v p } : HeapV)⟩ := by
  api_eval
  rfl

/-- `Heap.write(h, o, Box.next, w)` gives `next` the value `w` at `o`. -/
private theorem writeN_eval (x : HeapV) (y : ObjV) (z : NV) :
    apiEval fac [bnd "$h" heapTy x, bnd "$o" compositeTy y, bnd "$w" nTy z]
      (writeT nTy (apiVar "$h") (apiVar "$o") (fieldConst fn nTy) (apiVar "$w")) =
    some ⟨carrier, heapTy.substTyVars fun _ => .bool,
      ({ x with next := fun p => if p = y then z else x.next p } : HeapV)⟩ := by
  api_eval
  rfl

/-- `Locs.mem(L, o, Field.id(Box.v))` is the membership of `(o, false)` in `L`. -/
private theorem memV_eval (c : LocsV) (o : ObjV) :
    apiEval fac [bnd "$L" locsTy c, bnd "$o" compositeTy o]
      (locsMemT (apiVar "$L") (apiVar "$o") (fieldIdT .int (fieldConst fv .int))) =
    some ⟨carrier, .bool, c o false⟩ := by
  api_eval
  rfl

/-- `Locs.mem(L, o, Field.id(Box.next))` is the membership of `(o, true)` in `L`. -/
private theorem memN_eval (c : LocsV) (o : ObjV) :
    apiEval fac [bnd "$L" locsTy c, bnd "$o" compositeTy o]
      (locsMemT (apiVar "$L") (apiVar "$o") (fieldIdT nTy (fieldConst fn nTy))) =
    some ⟨carrier, .bool, c o true⟩ := by
  api_eval
  rfl

/-- A write of `Box.v` at `o` modifies only the location of `o` and `Box.v`. -/
private theorem writeOnlyModV_holds (x : HeapV) (y : ObjV) (z : Int) :
    apiHolds fac [bnd "$h" heapTy x,
        bnd "$h'" heapTy ({ x with v := fun p => if p = y then z else x.v p } : HeapV),
        bnd "$o" compositeTy y]
      (onlyModifiesT (apiVar "$h") (apiVar "$h'")
        (locsAtT (apiVar "$o") (fieldIdT .int (fieldConst fv .int)))) := by
  api_eval
  refine some_bool (@decide_eq_true _ (Classical.propDecidable _)
    fun p => ⟨fun hp => ?_, fun _ => rfl⟩)
  have hp' : decide (p = y ∧ false = false) = false := hp
  exact ite_eq_right fun h => by simp [h] at hp'

/-- A write of `Box.next` at `o` modifies only the location of `o` and `Box.next`. -/
private theorem writeOnlyModN_holds (x : HeapV) (y : ObjV) (z : NV) :
    apiHolds fac [bnd "$h" heapTy x,
        bnd "$h'" heapTy ({ x with next := fun p => if p = y then z else x.next p } : HeapV),
        bnd "$o" compositeTy y]
      (onlyModifiesT (apiVar "$h") (apiVar "$h'")
        (locsAtT (apiVar "$o") (fieldIdT nTy (fieldConst fn nTy)))) := by
  api_eval
  refine some_bool (@decide_eq_true _ (Classical.propDecidable _)
    fun p => ⟨fun _ => rfl, fun hp => ?_⟩)
  have hp' : decide (p = y ∧ true = true) = false := hp
  exact ite_eq_right fun h => by simp [h] at hp'

/-- The fields `Box.v : int` and `Box.next : NullableRef<$Composite>` that the model
interprets. -/
private def ModelFields (Γ : UnorderedProgram) : Prop :=
  ∀ r d, (r, d) ∈ programFields Γ →
    (r = fv ∧ fieldMonoTy Γ d = .int) ∨ (r = fn ∧ fieldMonoTy Γ d = nTy)

/-- `Locs.mem(Locs.at(p, j), o, k)` holds exactly when `o == p` and `k == j`. -/
private theorem memAt_law : ∀ p j o k, IsOfTy fac p compositeTy → IsOfTy fac j fieldIdTy →
    IsOfTy fac o compositeTy → IsOfTy fac k fieldIdTy →
    (apiHolds fac [("$p", p), ("$j", j), ("$o", o), ("$k", k)]
        (locsMemT (locsAtT (apiVar "$p") (apiVar "$j")) (apiVar "$o") (apiVar "$k")) ↔
      apiHolds fac [("$p", p), ("$o", o)] (.eq Core.coreLoc (apiVar "$o") (apiVar "$p")) ∧
        apiHolds fac [("$j", j), ("$k", k)] (.eq Core.coreLoc (apiVar "$k") (apiVar "$j"))) := by
  intro p j o k hp hj ho hk
  obtain ⟨yp, rfl⟩ := ofTy hp
  obtain ⟨yj, rfl⟩ := ofTy hj
  obtain ⟨yo, rfl⟩ := ofTy ho
  obtain ⟨yk, rfl⟩ := ofTy hk
  change ObjV at yp yo
  change Bool at yj yk
  have e1 : apiEval fac [bnd "$p" compositeTy yp, bnd "$j" fieldIdTy yj, bnd "$o" compositeTy yo,
      bnd "$k" fieldIdTy yk]
      (locsMemT (locsAtT (apiVar "$p") (apiVar "$j")) (apiVar "$o") (apiVar "$k")) =
      some ⟨carrier, .bool, decide (yo = yp ∧ yk = yj)⟩ := by
    api_eval
    rfl
  have e2 : apiEval fac [bnd "$p" compositeTy yp, bnd "$o" compositeTy yo]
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
private theorem memObject_law : ∀ p o k, IsOfTy fac p compositeTy → IsOfTy fac o compositeTy →
    IsOfTy fac k fieldIdTy →
    (apiHolds fac [("$p", p), ("$o", o), ("$k", k)]
        (locsMemT (locsObjectT (apiVar "$p")) (apiVar "$o") (apiVar "$k")) ↔
      apiHolds fac [("$p", p), ("$o", o)] (.eq Core.coreLoc (apiVar "$o") (apiVar "$p"))) := by
  intro p o k hp ho hk
  obtain ⟨yp, rfl⟩ := ofTy hp
  obtain ⟨yo, rfl⟩ := ofTy ho
  obtain ⟨yk, rfl⟩ := ofTy hk
  change ObjV at yp yo
  have e1 : apiEval fac [bnd "$p" compositeTy yp, bnd "$o" compositeTy yo, bnd "$k" fieldIdTy yk]
      (locsMemT (locsObjectT (apiVar "$p")) (apiVar "$o") (apiVar "$k")) =
      some ⟨carrier, .bool, decide (yo = yp)⟩ := by
    api_eval
    rfl
  have e2 : apiEval fac [bnd "$p" compositeTy yp, bnd "$o" compositeTy yo]
      (.eq Core.coreLoc (apiVar "$o") (apiVar "$p")) =
      some ⟨carrier, .bool, @decide (yo = yp) (Classical.propDecidable _)⟩ := by
    api_eval
    rfl
  simp only [apiHolds, e1, e2]
  rw [holds, holds]
  simp only [decide_eq_true_eq]
/-- A program whose heap API names the model declares has no array types: the model declares
no `Array$length`. -/
private theorem noArrays {Γ : UnorderedProgram}
    (hn : ∀ n ∈ heapApiNames Γ, n ∈ "Bool.Not" :: apiNames) : arrayTys Γ = [] :=
  Classical.byContradiction fun h =>
    absurd (hn lengthName (by simp [heapApiNames, h])) (by decide)

/-- A program whose heap API names the model declares has no element types. -/
private theorem noElems {Γ : UnorderedProgram}
    (hn : ∀ n ∈ heapApiNames Γ, n ∈ "Bool.Not" :: apiNames) {t : LMonoTy} : t ∉ elemTys Γ := by
  simp [elemTys, noArrays hn]

/-- The model satisfies the heap laws of a program whose fields are among `Box.v : int` and
`Box.next : NullableRef<$Composite>`. -/
private theorem heapApi {Γ : UnorderedProgram}
    (hn : ∀ n ∈ heapApiNames Γ, n ∈ "Bool.Not" :: apiNames) (hf : ModelFields Γ)
    (hnext : ∃ d, Γ.findField? fn = some d ∧ fieldMonoTy Γ d = nTy) :
    HeapApiModel Γ fac where
  declared n h := name_mem funcs_nodup (hn n h)
  memNone o k ho hk := by
    obtain ⟨y, rfl⟩ := ofTy ho
    obtain ⟨z, rfl⟩ := ofTy hk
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
    · exact holds_iff.mp ((allocated_eval y o).symm.trans (h (bnd "$o" compositeTy o).2
        ⟨rfl, rfl⟩ ((allocated_eval x o).trans (holds_iff.mpr ha))))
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
    have hsub' (q : ObjV) (k : Bool) (hq : (l : LocsV) q k = false) : (m : LocsV) q k = false :=
      Bool.eq_false_iff.mpr fun hm => by
        simp [bool_inj ((mem_eval l q k).symm.trans (hsub (bnd "$o" compositeTy q).2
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
    change ObjV at y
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
  elemReadWriteOther t ht := absurd ht (noElems hn)
  elemWriteOnlyModifies t ht := absurd ht (noElems hn)
  elemWriteKeepsAllocated t ht := absurd ht (noElems hn)
  elemIdsDistinct t ht := absurd ht (noElems hn)
  elemFieldIdsDistinct t ht := absurd ht (noElems hn)
  boolNot _ := rfl
  boolOr _ _ := rfl
  boolImplies _ _ := rfl
  closed h hh hcl := by
    obtain ⟨x, rfl⟩ := ofTy hh
    obtain ⟨dn, hdn, hdnt⟩ := hnext
    obtain ⟨hc, -⟩ := hcl
    refine (closed_eval x).trans
      (holds_iff.mpr (@decide_eq_true _ (Classical.propDecidable _) fun y => ?_))
    have hr : apiEval fac [bnd "$h" heapTy x, bnd "$o" compositeTy y]
        (readT (fieldMonoTy Γ dn) (apiVar "$h") (apiVar "$o") (fieldConst fn (fieldMonoTy Γ dn)))
        = some (sv nTy (x.next y)) := by
      rw [hdnt]
      exact readN_eval x y
    rcases (hc fn dn hdn (sv compositeTy y) _ ⟨rfl, rfl⟩ hr).nullable (t := nTy) rfl ⟨rfl, rfl⟩
      with h0 | ⟨o, ho, h1⟩
    · exact .inl (holds_iff.mp ((isNull_eval _).symm.trans h0))
    · cases (value_eval _).symm.trans ho
      exact .inr (holds_iff.mp ((allocated_eval x _).symm.trans h1))

/-! ## Allocation -/

/-- Every object has the tag of `Box`: the model maps every object to `Box$Tag`. -/
private theorem tag_box (o : SemValue) (ho : IsOfTy fac o compositeTy) :
    apiHolds fac [("$o", o)] (.eq Core.coreLoc (tagOfT (apiVar "$o")) (tagConst "Box")) := by
  obtain ⟨y, rfl⟩ := ofTy ho
  api_eval
  exact some_bool (@decide_eq_true _ (Classical.propDecidable _) rfl)

/-- `Null` is safe: it is no constructor application, no object, and `isNull` holds of it. -/
private theorem null_safe (h : SemValue) : SafeRef fac h (sv nTy none) := by
  refine .atom (fun as hc => ?_) (fun ho => absurd ho.2 (by decide)) fun t ht hv => .inl ?_
  · rcases hc with ⟨-, c, hc, hcon, -⟩ | ⟨c, hc, hcon, -⟩ <;>
      simp [(funcs_shape (mem_funcs hc)).1] at hcon
  · rcases isNullableTy_cases ht with rfl | rfl
    · exact absurd hv.2 (by decide)
    · exact (isNull_eval none).trans (some_bool rfl)

/-- An object the heap `h` allocates is one of `0, …, count - 1`. -/
private theorem model_alloc_mem (h : HeapV) (a : Int) (ha : h.alloc a = true) :
    sv compositeTy a ∈ (List.range h.count).map fun (i : Nat) => sv compositeTy (i : Int) := by
  obtain ⟨h0, h1⟩ := of_decide_eq_true ha
  refine List.mem_map.mpr ⟨a.toNat, List.mem_range.mpr (by omega), ?_⟩
  rw [Int.toNat_of_nonneg h0]

/-- Every heap of the model allocates finitely many objects (`FiniteAlloc`): the objects
`0, …, count - 1`. The model allocates by a counter, as the routes to Core that make the heap
concrete do, so the law excludes none of its heaps. -/
private theorem finiteAlloc_model (h : HeapV) : FiniteAlloc fac (sv heapTy h) := by
  refine ⟨(List.range h.count).map fun (i : Nat) => sv compositeTy (i : Int), fun o ho ha => ?_⟩
  obtain ⟨a, rfl⟩ := ofTy ho
  exact model_alloc_mem h a (bool_inj ((allocated_eval _ a).symm.trans ha))

/-- In every heap of the model, `new Box` can allocate the object `n` of the counter `n`: the
successor heap only increments the counter. -/
theorem newObj_model (h : HeapV) :
    NewObj fac (sv heapTy h) "Box" (sv compositeTy (h.count : Int))
      (sv heapTy { h with count := h.count + 1 }) := by
  refine ⟨(allocated_eval _ _).trans (some_bool (by simp [HeapV.alloc])),
    (allocated_eval _ _).trans (some_bool (by simp [HeapV.alloc, Int.lt_add_one_iff])),
    tag_box _ ⟨rfl, rfl⟩, fun o ho ha => ?_, ?_, ?_⟩
  · obtain ⟨a, rfl⟩ := ofTy ho
    have hq := bool_inj ((allocated_eval _ a).symm.trans ha)
    simp only [HeapV.alloc, decide_eq_true_eq] at hq
    rcases Int.lt_or_eq_of_le (Int.lt_add_one_iff.mp (by simpa using hq.2)) with hlt | rfl
    · exact .inl ((allocated_eval _ _).trans (some_bool (by simp [HeapV.alloc, hq.1, hlt])))
    · exact .inr rfl
  · refine (grows_eval _ _).trans (some_bool (@decide_eq_true _ (Classical.propDecidable _) ?_))
    intro a ha
    simp only [HeapV.alloc, decide_eq_true_eq] at ha ⊢
    omega
  · api_eval
    exact some_bool (@decide_eq_true _ (Classical.propDecidable _)
      fun _ => ⟨fun _ => rfl, fun _ => rfl⟩)

/-! ## The program -/

/-- A body of one block, `b0`, running `cmds` and returning. -/
private def oneBlock (cmds : List IRCmd) : Body :=
  { cfg := { entry := "b0", blocks := [("b0", { cmds, transfer := .finish .empty })] },
    handlers := [] }

/-- The variable `n`. -/
private abbrev var (n : String) : Core.Expression.Ident := ⟨n, ()⟩

/-- The type `NullableRef<Box>`. -/
private abbrev boxN : LMonoTy := .tcons nullableName [tcon "Box"]

/-- `Null` at the type `NullableRef<Box>`. -/
private def nullE : Expr := .op Core.coreLoc ⟨"Null", ()⟩ (some boxN)

/-- The initializers of the `new` of `main`: `v := 0`, `next := Null`. -/
private def boxInits : List (FieldRef × Expr) :=
  [(fv, .const Core.coreLoc (.intConst 0)), (fn, nullE)]

/-- The body of `main`: it declares `x : Box`, `y : int` and `z : NullableRef<Box>`, then runs
`x := new Box(v := 0, next := Null)`, `y := x#v` and `z := x#next`. -/
private def allocBody : Body :=
  oneBlock [.cmd (.init (var "x") (.forAll [] (tcon "Box")) .nondet .empty),
    .cmd (.init (var "y") (.forAll [] .int) .nondet .empty),
    .cmd (.init (var "z") (.forAll [] boxN) .nondet .empty),
    .new (var "x") "Box" boxInits .empty,
    .readField (var "y") (mkFvar "x") fv .empty,
    .readField (var "z") (mkFvar "x") fn .empty]

/-- The program: the composite `Box` with the fields `v : int` and `next : NullableRef<Box>`,
and the procedure `main`. -/
private def boxProg : UnorderedProgram :=
  { composites := [
      { name := "Box", extending := [],
        fields := [{ name := "v", ty := .forAll [] .int },
          { name := "next", ty := .forAll [] boxN }] }],
    procedures := [
      { name := "main", inputs := [], outputs := [], throws := none, body := some allocBody }] }

/-- The program context of the runs. -/
private abbrev Γ₀ : UnorderedProgram := (Program.unordered boxProg).ctx

/-- The frame of a run of `main`. -/
private def allocFrame : Frame := ⟨allocBody, none, [], [], "main"⟩

/-- The entry of a run of `main`: its frame, and its postconditions, which are none. -/
private def allocEntry : Entry := ⟨allocFrame, []⟩

/-- The heap the runs start from: the object `0` is allocated, every `v` is 0 and every `next`
is `Null`. -/
private def heap₀ : HeapV := ⟨1, fun _ => 0, fun _ => none⟩

/-- The initial environment: only `$entryHeap` is bound, to `heap₀`, and the factory is the
model's. -/
private noncomputable def env₀ : Imperative.Env Core.Expression :=
  ⟨fun x => if x = entryHeapVar then some (sv heapTy heap₀) else none, fac⟩

/-- The type `int` reads as itself. -/
private theorem eraseMono_int : eraseMono Γ₀ .int = .int := by
  simp [eraseMono, eraseRefs, eraseRefsList, constrainedValueTy, constrainedBase, isRefName,
    arrayElem?, UnorderedProgram.findComposite?, boxProg, Program.ctx, LMonoTy.int]

/-- The composite type `Box` reads as `$Composite`. -/
private theorem eraseMono_box : eraseMono Γ₀ (tcon "Box") = compositeTy := by
  simp [eraseMono, eraseRefs, constrainedValueTy, constrainedBase, isRefName,
    arrayElem?, UnorderedProgram.findComposite?, boxProg, Program.ctx, compositeTy, tcon]

/-- The type `NullableRef<Box>` reads as `NullableRef<$Composite>`. -/
private theorem eraseMono_boxN : eraseMono Γ₀ boxN = nTy := by
  simp [eraseMono, eraseRefs, eraseRefsList, constrainedValueTy, constrainedValueTyList,
    constrainedBase, isRefName, arrayElem?, UnorderedProgram.findComposite?, boxProg, Program.ctx,
    compositeTy, tcon, nullableName]

/-- A variable declared `int` holds an integer. -/
private theorem eraseTy_int : eraseTy Γ₀ (.forAll [] .int) = .forAll [] .int :=
  congrArg _ eraseMono_int

/-- A variable declared `Box` holds an object. -/
private theorem eraseTy_box : eraseTy Γ₀ (.forAll [] (tcon "Box")) = .forAll [] compositeTy :=
  congrArg _ eraseMono_box

/-- A variable declared `NullableRef<Box>` holds a nullable reference. -/
private theorem eraseTy_boxN : eraseTy Γ₀ (.forAll [] boxN) = .forAll [] nTy :=
  congrArg _ eraseMono_boxN

/-- The field `v` of `Box` has type `int`. -/
private theorem fieldMonoTy_v : fieldMonoTy Γ₀ ⟨"v", .forAll [] .int⟩ = .int := eraseMono_int

/-- The field `next` of `Box` has type `NullableRef<$Composite>`. -/
private theorem fieldMonoTy_next : fieldMonoTy Γ₀ ⟨"next", .forAll [] boxN⟩ = nTy :=
  eraseMono_boxN

/-- The object `0` is allocated in `heap₀`. -/
private theorem alloc₀ :
    apiHolds fac [("$h", sv heapTy heap₀), ("$o", sv compositeTy (0 : Int))]
      (allocatedT (apiVar "$h") (apiVar "$o")) :=
  (allocated_eval heap₀ 0).trans (some_bool rfl)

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
    simp_all [allocFrame, allocBody, IRCmd.readField, mkFvar, nullE, oneBlock, LocExpr.hfvs,
      LocExpr.fvs, Location.exprs, Location.assigned, Body.used, IRCmd.usedVars, Body.declared,
      IRCmd.declared, IRCmd.exprs, IRCmd.updated, boxInits]
  entryDeclaredUndefined x hx := by
    simp only [env₀]
    split
    · simp_all [allocFrame, allocBody, IRCmd.readField, mkFvar, oneBlock, Body.declared,
        IRCmd.declared, entryHeapVar]
    · rfl
  globalsTyped xt hx := by simp [boxProg, Program.ctx] at hx
  paramsTyped p hp xt hx := by
    cases hp
    simp at hx
  inputsBound xt hx := by simp [show (allocFrame.procOf Γ₀).inputs = [] from rfl] at hx
  entryHeap := ⟨sv heapTy heap₀, by simp [env₀], ⟨rfl, rfl⟩,
    fun o ho _ => .inl ⟨_, List.mem_singleton_self _, tag_box o ho⟩,
    finiteAlloc_model heap₀⟩
  entryRefsBound p _ hin x hx := by
    simp only [allocFrame, List.map_eq_nil_iff] at hin
    simp [refInputs, hin] at hx
  reservedFresh n hn h := by
    simp [env₀, hn] at h

/-- The runs of `main` from the initial environment start with safe values: the store binds
only the heap, the field `v` holds integers and the field `next` holds `Null`. -/
theorem safeStart_alloc : SafeStart (.unordered boxProg) allocFrame env₀ where
  storeSafe x v hx h := by simp [env₀, hx] at h
  heapConstrained := heapConstrained_of_nil (by decide) _ _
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

/-- The store after `main` declares `x`, `y` and `z` with the values `0`, 0 and `Null`. -/
private noncomputable def σ₃ : Store :=
  ((env₀.store.update (var "x") (sv compositeTy (0 : Int))).update (var "y")
    (sv .int (0 : Int))).update (var "z") (sv nTy none)

/-- The heap after `x := new Box(v := 0, next := Null)`: the counter is 2, and the new object
`1` has the default values of its fields, `v = 0` and `next = Null`. -/
private def heap₁ : HeapV :=
  { count := 2, v := fun p => if p = 1 then 0 else 0,
    next := fun p => if p = 1 then none else none }

/-- The store after `x := new Box(…)`: `x` is the new object. -/
private noncomputable def σ₄ : Store := σ₃.update (var "x") (sv compositeTy (1 : Int))

/-- The store after `main` reads `y := x#v`: `x` is the new object and `y` its `v`. -/
private noncomputable def σ₅ : Store := σ₄.update (var "y") (sv .int (0 : Int))

/-- The store at the end of `main`: `x` is the new object, `y` its `v` and `z` its `next`. -/
private noncomputable def σ₆ : Store := σ₅.update (var "z") (sv nTy none)

/-- A step that emits nothing, followed by a run, is a run with the run's events. -/
private theorem step_nil {x y z : CConfig} {τ : Trace Core.Expression}
    (h : StepCortex Γ₀ (EvalIRCmd Γ₀) x [] y)
    (t : ReflTransTrace (StepCortex Γ₀ (EvalIRCmd Γ₀)) y τ z) :
    ReflTransTrace (StepCortex Γ₀ (EvalIRCmd Γ₀)) x τ z :=
  .step _ _ _ _ _ h t

/-- The field `v` of `Box` is declared `int`. -/
private theorem findField_v : Γ₀.findField? fv = some ⟨"v", .forAll [] .int⟩ := rfl

/-- The field `next` of `Box` is declared `NullableRef<Box>`. -/
private theorem findField_n : Γ₀.findField? fn = some ⟨"next", .forAll [] boxN⟩ := rfl

/-- `Heap.read($heap, x, Box.v)`, with the variables of the erasure of the read `x.v`, is the value
of `v` at `x` in the heap. -/
private theorem readV_evalAt (x : HeapV) (y : ObjV) :
    apiEval fac [bnd "$heap" heapTy x, bnd "x" compositeTy y]
      (readT .int (apiVar "$heap") (apiVar "x") (fieldConst fv .int)) =
    some ⟨carrier, LMonoTy.int.substTyVars fun _ => .bool, x.v y⟩ := by
  api_eval
  rfl

/-- `Heap.read($heap, x, Box.next)`, with the variables of the erasure of the read `x.next`, is
the value of `next` at `x` in the heap. -/
private theorem readN_evalAt (x : HeapV) (y : ObjV) :
    apiEval fac [bnd "$heap" heapTy x, bnd "x" compositeTy y]
      (readT nTy (apiVar "$heap") (apiVar "x") (fieldConst fn nTy)) =
    some ⟨carrier, nTy.substTyVars fun _ => .bool, x.next y⟩ := by
  api_eval
  rfl

/-- A read `y := x.r` of a field `r` steps by `baseHeap` from a state whose store does not bind
`$heap`: its erasure `y := Heap.read($heap, x, C.r)` runs in the view of the state, which binds
`$heap` to the heap, and the store after it gives `y` the value read. -/
private theorem read_step {s : CState} {y : Core.Expression.Ident} {r : FieldRef} {d : FieldDecl}
    {o v : SemValue} (hd : Γ₀.findField? r = some d) (hf : s.env.factory = fac)
    (hy : y ≠ heapIdent) (hh : s.env.store heapIdent = none) (hx : s.env.store (var "x") = some o)
    (hv : apiEval fac [("$heap", s.heap), ("x", o)] (readT (fieldMonoTy Γ₀ d) (apiVar "$heap")
      (apiVar "x") (fieldConst r (fieldMonoTy Γ₀ d))) = some v)
    (hty : HasVal.valueOfStoredTy (P := Core.Expression) s.env.factory s.view y v)
    (hsafe : SafeRef s.env.factory s.heap v) :
    EvalIRCmd Γ₀ s (.readField y (mkFvar "x") r .empty)
      { s with env := { s.env with store := s.env.store.update y v } } [] := by
  obtain ⟨old, ty, hold, hto, htv⟩ := hty
  have hu : s.unview (s.view.update y v) = s.env.store.update y v := by
    funext z
    by_cases hz : z = heapIdent
    · subst hz; simp [CState.unview, SemanticStore.update, Ne.symm hy]
    · simp [CState.unview, CState.view, SemanticStore.update, hz]
  rw [← hu]
  refine .baseHeap rfl hh ?_ (fun z u hz hne => ?_) (NoLocWrite.setVar _ _ _) rfl
  · simp only [eraseCmd, eraseRhs, eraseExpr, LocExpr.lower, Location.lower, hd,
      mkFvar, Option.map_none]
    refine EvalCmdE.eval_set ?_ (UpdateState.of_update hold) ⟨old, ty, hold, hto, htv⟩
      (Core.coreEvaluator_WellFormedSemanticEvalVar _)
    rw [hf, ← hv]
    refine LExpr.denoteEval_congr _ fun z ty hz => ?_
    simp only [readT, apiCall, LExpr.mkApp, List.foldr_cons, List.foldr_nil, fieldConst,
      LExpr.freeVars_app, LExpr.freeVars_op, LExpr.freeVars_read, LocShape.toVar?_identifier,
      Option.toList_some, List.map_cons, List.map_nil, LExpr.freeVars,
      LocShape.children_identifier, List.attach_nil, List.flatMap_nil, List.append_nil,
      List.append_assoc, List.nil_append, List.cons_append, List.mem_cons, Prod.mk.injEq,
      List.not_mem_nil, or_false] at hz
    rcases hz with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · simp [CState.view, bindStore, heapIdent]
    · simp [CState.view, bindStore, heapIdent, hx, List.lookup]
  · by_cases hzy : z = y
    · subst hzy
      simp only [SemanticStore.update, ↓reduceIte, Option.some.injEq] at hz
      exact hz ▸ hsafe
    · simp only [SemanticStore.update, hzy, ↓reduceIte] at hz
      exact absurd hz hne

/-- The events of the checks `cs`, each in the store it runs in: the store `σ`, with `$heap`
bound to the heap `h` where `σ` does not bind it (`heapStore`) for a check whose erasure reads
`$heap`. -/
private noncomputable def chkEvents (cs : List (Cmd CortexExpression)) (f : Fac) (σ : Store)
    (h : SemValue) : Trace Core.Expression :=
  cs.flatMap fun c => Cmd.emittedEvents (P := Core.Expression) (eraseCmd Γ₀ c) f
    (if (eraseCmd Γ₀ c).readsHeap then heapStore σ h else σ)

/-- The checks of a constrained type on `e` (`checkOf`) step from every configuration of `main`
that runs them in a state without exception, emitting their events (`chkEvents`): `boxProg`
declares no constrained type, so there are none. -/
private theorem checkOf_steps {cfg : CFG Label IBlock} {l : Label} {cs : List IRCmd}
    {tr : TransferCmd Label CortexExpression} {s : CState} (t : String) (e : Expr)
    {τ : Trace Core.Expression} {z : CConfig}
    (h : ReflTransTrace (StepCortex Γ₀ (EvalIRCmd Γ₀)) (.inBlock cfg l cs tr s) τ z)
    (_hn : s.exn = none) :
    ReflTransTrace (StepCortex Γ₀ (EvalIRCmd Γ₀))
      (.inBlock cfg l ((checkOf Γ₀ false t e .empty).map .cmd ++ cs) tr s)
      (chkEvents (checkOf Γ₀ false t e .empty) s.env.factory s.env.store s.heap ++ τ) z := by
  have hc : checkOf Γ₀ false t e .empty = [] := rfl
  simpa [hc, chkEvents] using h

/-- The fields of a new `Box`: `v`, then `next`. -/
private theorem newFields_box :
    newFields Γ₀ "Box" = [(fv, ⟨"v", .forAll [] .int⟩), (fn, ⟨"next", .forAll [] boxN⟩)] :=
  rfl

/-- The initializer of `v` is `0`. -/
private theorem initExpr_v : boxInits.lookup fv = some (.const Core.coreLoc (.intConst 0)) := rfl

/-- The initializer of `next` is `Null`. -/
private theorem initExpr_next : boxInits.lookup fn = some nullE := rfl

/-- The `new` of `main` lists both fields of `Box`. -/
private theorem listedFields_box : listedFields Γ₀ "Box" boxInits = newFields Γ₀ "Box" := rfl

/-- The writes of `new Box(v := 0, next := Null)` give the new object `1` the values of its
initializers: `v = 0` and `next = Null`. -/
private theorem newWrites_box :
    NewWrites Γ₀ fac σ₃ (sv heapTy heap₀) (sv compositeTy (1 : Int)) boxInits
      (listedFields Γ₀ "Box" boxInits) (sv heapTy { heap₀ with count := heap₀.count + 1 })
      (sv heapTy heap₁) := by
  rw [listedFields_box, newFields_box]
  refine ⟨.const Core.coreLoc (.intConst 0), sv .int (0 : Int), _, findField_v,
    initExpr_v,
    by exact Core.eval_intConst fac σ₃ 0,
    safeRef_of_isOfTy (t := .int) ⟨rfl, rfl⟩ (by decide) (by decide) (by decide),
    by rw [fieldMonoTy_v]; exact ⟨rfl, rfl⟩,
    (congrArg (fun t => apiEval fac _ (writeT t _ _ (fieldConst fv t) _)) fieldMonoTy_v).trans
      (writeV_eval _ _ _), nullE, sv nTy none, _, findField_n,
    initExpr_next,
    by
      show Core.Expression.eval fac σ₃ (eraseExpr Γ₀ nullE) = _
      rw [show eraseExpr Γ₀ nullE = .op Core.coreLoc ⟨"Null", ()⟩ (some nTy) by
        simp [eraseExpr, nullE, LocExpr.lower, eraseMono_boxN,
          UnorderedProgram.findStateFunc?_eq_none (p := Γ₀) rfl]]
      exact Core.eval_op (m := Core.coreLoc) (a := nTy) "Null" (by decide) σ₃,
    null_safe _,
    by rw [fieldMonoTy_next]; exact ⟨rfl, rfl⟩,
    (congrArg (fun t => apiEval fac _ (writeT t _ _ (fieldConst fn t) _)) fieldMonoTy_next).trans
      (writeN_eval _ _ _), rfl⟩

/-- The events of the reads `y := x#v` and `z := x#next`: for each, those of the assumption of
the constraint of the field's declared type on the value read (`checkOf`), if that type names a
constrained type; the read itself emits none. -/
private noncomputable def runEvents : Trace Core.Expression :=
  chkEvents (checkOf Γ₀ false (mangle .int) (mkFvar "y") .empty) fac σ₅ (sv heapTy heap₁) ++
    chkEvents (checkOf Γ₀ false (mangle boxN) (mkFvar "z") .empty) fac σ₆ (sv heapTy heap₁)

/-- From the initial environment, the execution of `main` runs to its end, emitting the events
of its field reads (`runEvents`), and ends with `x` the object `1` that `new Box` allocates, `y`
the value 0 of its field `v` and `z` the value `Null` of its field `next`. -/
theorem alloc_run :
    (EventLang.cortex (.unordered boxProg)).traceStar
      ((EventLang.cortex (.unordered boxProg)).stmtCfg allocEntry env₀) runEvents
      (.done { env₀ with store := σ₆ }) ∧
    σ₆ (var "x") = some (sv compositeTy (1 : Int)) ∧ σ₆ (var "y") = some (sv .int (0 : Int)) ∧
    σ₆ (var "z") = some (sv nTy none) := by
  have hwf := Core.coreEvaluator_WellFormedSemanticEvalVar fac
  refine ⟨?_, by simp [σ₆, σ₅, σ₄, SemanticStore.update], by simp [σ₆, σ₅, SemanticStore.update],
    by simp [σ₆, SemanticStore.update]⟩
  have he : entryHeap env₀.factory env₀.store = sv heapTy heap₀ := by
    simp [entryHeap, env₀, entryHeapVar]
  have hc : entryChecks Γ₀ (allocEntry.frame.procOf Γ₀) = [] := rfl
  simp only [EventLang.cortex, Strata.Logic.EventLang.traceStar, Frame.entryCfg, he, hc,
    List.map_nil, StepProc.run_done_iff, CState.init]
  refine ⟨⟨{ env₀ with store := σ₆ }, sv heapTy heap₁, none, .init env₀.store (sv heapTy heap₀)⟩,
    runEvents, rfl, ?_, by simp [allocEntry, ensuresEvents, postEventsAt]⟩
  refine step_nil (stepGoto (b := true)
    ((Core.coreEvaluator_WellFormedSemanticEvalVal fac).eval_tt _) rfl) ?_
  refine step_nil (stepFetch rfl rfl) ?_
  refine step_nil (stepCmd ((EvalIRCmd.base (evs := [])
    (.eval_init_unconstrained
      (InitState.of_update (v := sv compositeTy (0 : Int)) (by simp [env₀, entryHeapVar]))
      (by rw [eraseTy_box]; exact ⟨rfl, rfl⟩) hwf)
    (safe_writes_update (v := sv compositeTy (0 : Int)) (safeRef_of_obj ⟨rfl, rfl⟩ alloc₀))
    (fun _ _ _ h => nomatch h) rfl))
    rfl rfl) ?_
  refine step_nil (stepCmd ((EvalIRCmd.base (evs := [])
    (.eval_init_unconstrained (InitState.of_update (v := sv .int (0 : Int))
      (by simp [env₀, entryHeapVar, SemanticStore.update]))
      (by rw [eraseTy_int]; exact ⟨rfl, rfl⟩) hwf)
    (safe_writes_update (safeRef_of_isOfTy (t := .int) ⟨rfl, rfl⟩ (by decide) (by decide)
      (by decide))) (fun _ _ _ h => nomatch h) rfl)) rfl rfl) ?_
  refine step_nil (stepCmd ((EvalIRCmd.base (evs := [])
    (.eval_init_unconstrained (InitState.of_update (v := sv nTy none)
      (by simp [env₀, entryHeapVar, SemanticStore.update]))
      (by rw [eraseTy_boxN]; exact ⟨rfl, rfl⟩) hwf)
    (safe_writes_update (v := sv nTy none) (null_safe _)) (fun _ _ _ h => nomatch h) rfl)) rfl rfl)
    ?_
  refine step_nil (stepCmd ((EvalIRCmd.new rfl (newObj_model heap₀) newWrites_box
    ⟨sv compositeTy (0 : Int), .forAll [] compositeTy, by simp [SemanticStore.update],
      ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    (UpdateState.of_update (old := sv compositeTy (0 : Int))
      (by simp [SemanticStore.update])) (objConstrained_of_nil (by decide) _ _ _))) rfl rfl) ?_
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_eq,
    List.nil_append, List.append_nil, IRCmd.readField, checkedCmd, findField_v, findField_n,
    checkVar, fieldDeclTy, List.map_append, List.append_assoc, List.cons_append]
  refine step_nil (stepCmd (read_step findField_v rfl (by simp [heapIdent])
      (by simp [SemanticStore.update, env₀, heapIdent, entryHeapVar])
      (by simp [SemanticStore.update, heap₀])
      ((congrArg (fun t => apiEval fac _ (readT t _ _ (fieldConst fv t))) fieldMonoTy_v).trans
        (readV_evalAt heap₁ 1))
      ⟨sv .int (0 : Int), .forAll [] .int, by simp [CState.view, SemanticStore.update, heapIdent],
        ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      (safeRef_of_isOfTy (t := .int) ⟨rfl, rfl⟩ (by decide) (by decide) (by decide))) rfl rfl)
      (checkOf_steps _ _ ?_ rfl)
  refine step_nil (stepCmd (read_step findField_n rfl (by simp [heapIdent])
      (by simp [SemanticStore.update, env₀, heapIdent, entryHeapVar])
      (by simp [SemanticStore.update, heap₀])
      ((congrArg (fun t => apiEval fac _ (readT t _ _ (fieldConst fn t))) fieldMonoTy_next).trans
        (readN_evalAt heap₁ 1))
      ⟨sv nTy none, .forAll [] nTy, by simp [CState.view, SemanticStore.update, heapIdent],
        ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      (null_safe _)) rfl rfl) ?_
  rw [← List.append_nil (chkEvents _ _ _ _)]
  exact checkOf_steps _ _ (step_nil (stepFinish rfl) (.refl _)) rfl

/-! ## No vacuous premise for the object commands -/

/-- Allocation is possible in every heap of the model: for every heap `h`, `new Box` has an
object and a successor heap that the postconditions of `Heap.new` allow. -/
theorem newObj_exists (h : SemValue) (hh : IsOfTy fac h heapTy) :
    ∃ v h', NewObj fac h "Box" v h' := by
  obtain ⟨x, rfl⟩ := ofTy hh
  exact ⟨_, _, newObj_model x⟩

/-- The premise `CortexInitEnvWF` of the Cortex trace-inclusion theorems holds for a program
that allocates an object and reads its fields, and from that environment the run reaches
the end of the program, through steps of `new` and of field reads. -/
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
private theorem lowerBody_alloc (ri rp : List (Core.Expression.Ident × LMonoTy)) :
    ∃ b', lowerBody boxProg ri rp allocBody = .ok b' := by
  have hf : listedFields boxProg "Box" boxInits =
      [(fv, ⟨"v", .forAll [] .int⟩), (fn, ⟨"next", .forAll [] boxN⟩)] := rfl
  have hv : boxProg.findField? fv = some ⟨"v", .forAll [] .int⟩ := rfl
  have hn : boxProg.findField? fn = some ⟨"next", .forAll [] boxN⟩ := rfl
  simp only [lowerBody, allocBody, IRCmd.readField, mkFvar, nullE, oneBlock, lowerCmd,
      List.flatMapM_cons,
    List.flatMapM_nil, List.mapM_cons, hf, initExpr_v, initExpr_next, hv, hn]
  simp [boxProg, LMonoTy.int, Bind.bind, Except.bind, Pure.pure, Except.pure]

open HeapExplicit in
/-- The class `Box` of `boxProg` erases to `$Composite`, and no procedure has an output
`$thrown`. -/
private theorem classesRef_box : classesRef boxProg = true := by
  simp [classesRef, eraseMono, eraseRefs, eraseRefsList, constrainedValueTy, constrainedBase,
    arrayElem?, isRefName, UnorderedProgram.findComposite?, boxProg, compositeTy]

open HeapExplicit in
/-- `HeapExplicit` accepts `boxProg`. -/
private theorem heapExplicit_ok : (HeapExplicit.run boxProg).isOk = true := by
  have ha : arrayFuncs boxProg = [] := by simp [arrayFuncs, show arrayTys boxProg = [] by decide]
  have hp : arrayProcs boxProg = [] := by
    simp [arrayProcs, show arrayTys boxProg = [] by decide]
  have hel : elemTys boxProg = [] := by simp [elemTys, show arrayTys boxProg = [] by decide]
  have hd : (declaredNames boxProg).find? (programNames boxProg).contains = none := by
    simp only [declaredNames, ha, hp]
    simp [programNames, closedName, apiTypes, apiFuncs, fieldConsts, opaqueFunc, programFields,
      boxProg, fieldConstName, heapNewName, LFuncG.mk, toString]
  have hr : (programNames boxProg ++ boxProg.procedures.flatMap procVarNames ++
      constraintVarNames boxProg ++
      boxProg.stateFunctions.flatMap (·.globals.map (·.1.name))).find? reservedName = none := by
    simp [programNames, procVarNames, constraintVarNames, boxProg, reservedName, heap_off,
      List.isPrefixOf, pfx, allocBody, IRCmd.readField, mkFvar, nullE, oneBlock, LocExpr.hfvs,
          LocExpr.fvs, Location.exprs,
      Location.assigned, Body.used, IRCmd.usedVars, Body.declared, IRCmd.declared,
      IRCmd.exprs, IRCmd.usedVars, IRCmd.updated, boxInits, Cortex.Sem.stampVar?_of_noOld,
      Cortex.Sem.old_off]
  have he : erasureStable boxProg = true := by
    simp only [erasureStable, hel, List.all_nil, Bool.and_true]
    simp [eraseMono, eraseRefs, eraseRefsList, constrainedValueTy, constrainedValueTyList,
      constrainedBase, arrayElem?, isRefName, UnorderedProgram.findComposite?, boxProg,
      compositeTy, tagTy, fieldMonoTy, LMonoTy.int, LMonoTy.bool, nullableName, tcon]
  have hb : (boxProg.procedures.all fun p => p.body.all fun b =>
      refVarsTyped boxProg p b && namesTyped boxProg p b && callsTyped boxProg p b) = true := by
    simp [boxProg, refVarsTyped, namesTyped, callsTyped, bodyRefVars, refParams, refLocals,
      declAgrees, declTyOf, allocBody, IRCmd.readField, mkFvar, oneBlock, eraseTy, eraseMono,
          eraseRefs,
      eraseRefsList, arrayElem?, constrainedValueTy, constrainedValueTyList, constrainedBase,
      isRefName, UnorderedProgram.findComposite?, compositeTy, LMonoTy.int, safeMono?, hasSafeT,
      isNullableTy, nullableName, tcon, List.lookup]
  have hie : inputError? boxProg = none := by
    simp only [inputError?, show oldLocal? boxProg = none by
        simp [oldLocal?, bodyCompVars, compVars, boxProg, allocBody, IRCmd.readField, mkFvar,
          nullE, oneBlock, IRCmd.exprs, IRCmd.updated, IRCmd.declared, LocExpr.fvs,
          Location.exprs, Location.assigned, boxInits, TransferCmd.guards, Cortex.Sem.old_off,
          List.isPrefixOf, Core.CoreIdent.oldStr],
      show badInit? boxProg = none by decide +kernel,
      show badStampName? boxProg = none by
        simp [badStampName?, stampName, boxProg, allocBody, IRCmd.readField, mkFvar, nullE,
          oneBlock, IRCmd.exprs, LocExpr.hfvs, Location.hfvs, UnorderedProgram.sfReads,
          UnorderedProgram.findStateFunc?, StateLabel.ident, heapIdent, heapVar, reservedName,
          heap_off, List.isPrefixOf, pfx, Cortex.Sem.stampVar?_of_noOld, Cortex.Sem.old_off,
          readHeapVar, Location.exprs, boxInits]]
    simp +decide [boxProg, allocBody, IRCmd.readField, mkFvar, nullE, oneBlock, heapCmdTyped,
        newInitsOff, newCanon, canonInits,
      newFields, List.lookup,
      programFields, UnorderedProgram.isSubtypeTy, UnorderedProgram.isSubtypeTy.go, arrayDepth,
      UnorderedProgram.isSubtype, UnorderedProgram.isSubtype.go,
      refTyped, declAnn, declTyOf, eraseTy, eraseMono, eraseRefs,
      constrainedValueTy, constrainedBase, arrayElem?, isRefName,
      UnorderedProgram.findComposite?, compositeTy, tcon, LMonoTy.int, boxInits, eraseExpr,
      mkFvar, HasFvars.getFvars, LExpr.LExpr.getVars,
      LTy.toMonoType?, pfx, nullE, fv, fn, LocExpr.lower, Location.lower]
    simp [show (fn == fv) = false by decide]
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
with the prefix `$heap` and its frame's body is the body of `main` (`EntryPre`), the input's
initial environment `env₀` and the output's, `env₀` with its entry heap in `$heap`, are related
by `heapRin` with the input's starting safe (`heapRinSafe`), and `CortexInitEnvWF` holds for
`env₀`. The theorem then gives the output program a run of the lowered `main` from the output's
initial environment that reaches the end, the image of the run of `alloc_run`. -/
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
    refine ⟨⟨?_, by simp [allocEntry, allocFrame]⟩, _, rfl, rfl⟩
    simp [HeapExplicit.FrameFresh, allocEntry, allocFrame, allocBody, IRCmd.readField, mkFvar,
      nullE, oneBlock, LocExpr.hfvs, LocExpr.fvs, Location.exprs, Location.assigned, Body.used,
      IRCmd.usedVars, Body.declared, IRCmd.declared, IRCmd.exprs, IRCmd.updated, HeapExplicit.pfx,
      heap_off, List.isPrefixOf, boxInits]
  have hρ : HeapExplicit.heapRinSafe boxProg env₀
      ⟨env₀.store.update (HeapExplicit.ident HeapExplicit.heapVar) (entryHeap fac env₀.store),
        fac⟩ :=
    ⟨⟨rfl, rfl⟩, safeStart_alloc.storeSafe, safeStart_alloc.heapClosed,
      safeStart_alloc.heapConstrained⟩
  have hwf := initEnvWF_alloc (params.extend [HeapExplicit.pfx])
  obtain ⟨-, hterm, -⟩ := HeapExplicit.heapExplicit_overapproximates hrun params hheap
    allocEntry st' hlow hfr env₀ _ hρ hwf
  obtain ⟨ρ', τ, ht, -⟩ := hterm _ _ alloc_run.1
  exact ⟨Γ', st', _, hrun, hlow, hfr, hρ, hwf, ρ', τ, ht⟩

/-! ## A program that reads an object out of a datatype value -/

/-- The type `Holder`. -/
private def holderTy : LMonoTy := .tcons "Holder" []

/-- The datatype `Holder` with one constructor `Holder.mk (n : Box)`. -/
private def holderDt : LDatatype Unit :=
  { name := "Holder", typeArgs := [],
    constrs := [{ name := ⟨"Holder.mk", ()⟩, args := [(⟨"n", ()⟩, tcon "Box")] }],
    constrs_ne := rfl }

/-- The body of a `main` that declares `x : Box`, puts it in a `Holder` with
`h := Holder.mk(x)` and reads it back with `y := Holder..n(h)`. -/
private def holderBody : Body :=
  oneBlock [.cmd (.init (var "x") (.forAll [] (tcon "Box")) .nondet .empty),
    .cmd (.init (var "h") (.forAll [] holderTy)
      (.det (apiCall "Holder.mk" [tcon "Box"] holderTy [mkFvar "x"])) .empty),
    .cmd (.init (var "y") (.forAll [] (tcon "Box"))
      (.det (apiCall "Holder..n" [holderTy] (tcon "Box") [mkFvar "h"])) .empty)]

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
  have hp : arrayProcs holderProg = [] := by
    simp [arrayProcs, show arrayTys holderProg = [] by decide]
  have hel : elemTys holderProg = [] := by simp [elemTys, show arrayTys holderProg = [] by decide]
  have hd : (declaredNames holderProg).find? (programNames holderProg).contains = none := by
    simp only [declaredNames, ha, hp]
    simp [programNames, closedName, apiTypes, apiFuncs, fieldConsts, opaqueFunc, programFields,
      holderProg, boxProg, holderDt, fieldConstName, heapNewName, LFuncG.mk, toString]
  have hr : (programNames holderProg ++ holderProg.procedures.flatMap procVarNames ++
      constraintVarNames holderProg ++
      holderProg.stateFunctions.flatMap (·.globals.map (·.1.name))).find? reservedName = none := by
    simp [programNames, procVarNames, constraintVarNames, holderProg, boxProg, holderDt,
      reservedName, heap_off, List.isPrefixOf, pfx, holderBody, oneBlock, Body.used,
      Body.declared, IRCmd.declared, IRCmd.exprs, IRCmd.usedVars, IRCmd.updated,
      LExpr.LExpr.getVars, mkFvar, apiCall, Lambda.LExpr.mkApp, Cortex.Sem.stampVar?_of_noOld,
      Cortex.Sem.old_off]
  have he : erasureStable holderProg = true := by
    simp only [erasureStable, hel, List.all_nil, Bool.and_true]
    simp [eraseMono, eraseRefs, eraseRefsList, constrainedValueTy, constrainedValueTyList,
      constrainedBase, arrayElem?, isRefName, UnorderedProgram.findComposite?, holderProg,
      boxProg, compositeTy, tagTy, fieldMonoTy, LMonoTy.int, LMonoTy.bool, nullableName, tcon]
  have hb : (holderProg.procedures.all fun p => p.body.all fun b =>
      refVarsTyped holderProg p b && namesTyped holderProg p b &&
        callsTyped holderProg p b) = true := by
    simp [holderProg, refVarsTyped, namesTyped, callsTyped, bodyRefVars, refParams, refLocals,
      declAgrees, declTyOf, holderBody, oneBlock, eraseTy, eraseMono, eraseRefs,
      eraseRefsList, arrayElem?, constrainedValueTy, constrainedBase, isRefName,
      UnorderedProgram.findComposite?, boxProg, compositeTy, holderTy, LMonoTy.int, safeMono?,
      hasSafeT, isNullableTy, nullableName, tcon, List.lookup]
  have hie : inputError? holderProg = none := by
    simp only [inputError?, show oldLocal? holderProg = none by
        simp [oldLocal?, bodyCompVars, compVars, holderProg, boxProg, holderBody, oneBlock,
          IRCmd.exprs, IRCmd.updated, IRCmd.declared, LExpr.LExpr.getVars, mkFvar, apiCall,
          Lambda.LExpr.mkApp, TransferCmd.guards, Cortex.Sem.old_off, List.isPrefixOf,
          Core.CoreIdent.oldStr],
      show badInit? holderProg = none by decide +kernel,
      show badStampName? holderProg = none by
        simp [badStampName?, stampName, holderProg, boxProg, holderBody, oneBlock, IRCmd.exprs,
          LocExpr.hfvs, Location.hfvs, mkFvar, apiCall, Lambda.LExpr.mkApp,
          UnorderedProgram.sfReads, UnorderedProgram.findStateFunc?, StateLabel.ident, heapIdent,
          heapVar, reservedName, heap_off, List.isPrefixOf, pfx, Cortex.Sem.stampVar?_of_noOld,
          Cortex.Sem.old_off]]
    simp [holderProg, holderBody, oneBlock, heapCmdTyped, newInitsOff, newCanon, boxProg]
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
      IRCmd.exprs, IRCmd.usedVars, IRCmd.updated, IRCmd.usedVars, LExpr.LExpr.getVars, mkFvar,
          apiCall, Lambda.LExpr.mkApp]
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
reads an object out of a datatype value with the destructor `Holder..n`, in the model `fac`,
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
    ⟨⟨?_, by simp [holderEntry, holderFrame]⟩, _, rfl, rfl⟩,
    ⟨⟨rfl, rfl⟩, safeStart_alloc.storeSafe, heapClosed_holder,
      heapConstrained_of_nil (by decide) _ _⟩,
    initEnvWF_holder (params.extend [HeapExplicit.pfx])⟩
  simp [HeapExplicit.FrameFresh, holderEntry, holderFrame, holderBody, oneBlock, Body.used,
      Body.declared,
    IRCmd.declared, IRCmd.exprs, IRCmd.updated, IRCmd.usedVars, LExpr.LExpr.getVars, mkFvar,
    apiCall, Lambda.LExpr.mkApp, HeapExplicit.pfx, heap_off, List.isPrefixOf]

end Cortex.Sem.AllocModelExamples
