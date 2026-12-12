/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import all Strata.Languages.Cortex.SafeRefsProps
import Strata.Languages.Cortex.HeapProps
import Strata.Languages.Core.InstWellFormedSemanticsEval
import Strata.DL.Lambda.DenoteEval.LExprDenoteEvalProps
import Strata.Languages.Core.FactoryOpsEvalProps.IntEvalProps
import Strata.DL.Imperative.CmdSemanticsProps
import all StrataTest.Languages.Cortex.HeapModelHelpers
import all Strata.DL.Lambda.Denote.LExprDenote
import all Strata.DL.Lambda.Denote.LExprDenoteCompute
import all Strata.DL.Lambda.DenoteEval.LExprDenoteEval
import all Strata.DL.Lambda.IntBoolFactory
import all Strata.DL.Lambda.Factory
import all Strata.Languages.Cortex.Semantics
import all Strata.Languages.Cortex.LangDef
import all Strata.Languages.Cortex.Module
import all Strata.Languages.Cortex.AST
import all Strata.Languages.Cortex.HeapExplicitProps
import all Strata.Languages.Cortex.HeapExplicit
import Strata.Languages.Cortex.HeapExplicitCorrect

/-! # A lawful heap model with arrays, and the array commands on it

The laws of the references (`RefTagModel`) and of the heap API (`HeapApiModel`) that a program
with an array type adds hold together: this file gives a model of all of them for a program
whose one array type is `int[]`, and derives the array commands on it.

The model: an object is a triple `(a, g, n)`, the address `a` with the tag `g` and the length `n`,
so a length does not depend on the heap. A reference is `none` (`Null`) or `some o`, and
`Ref.ofComposite(o)` is `some o`, so `Ref.ofComposite` is an isomorphism of the objects onto the
references that are not `Null` (`CompositeIso`). A tag is its name: the tag of the arrays of an
element type is its name `arrayTagName`, which distinct element types do not share
(`arrayTagName_inj`). A heap is an allocation counter with the tag and the length of each allocated
address and one total map of the elements; `some (a, g, n)` is allocated when `0 ≤ a < count` and
the heap gives `a` the tag `g` and the length `n`. The one field is `Array$elems$…` of the
elements at `int`, whose value is a map of the indices to the elements, and its one id is `()`; a
location set is a set of pairs of a reference and a field id. `Array$length(o)` is the length of
`o`.

An array type erases to `Composite`, so a variable of type `int[]` holds an object, and the array
commands access the reference `Ref.ofComposite(o)` of the object `o` they are given.

## Key results

- `refTag₀`, `heapApi₀`: the model satisfies the reference laws and the heap laws of `arrProg`, so
  the laws of arrays are satisfiable together.
- `newArr_model`: in every heap, `new int[n]` can allocate an array of length `n`.
- `init_then_new`: `init a : int[]; a := new int[2]` steps in a heap that holds an array: an array
  variable holds an object.
- `length_after_write`: `a := new int[2]; a[0] := 5; x := a.length` steps and gives `x = 2`.
- `negLength_fails`: `new int[-1]` steps, and its check that the length is not negative fails.
- `semDynTy_array`, `instanceOf_array`, `virtualCall_array`: a new array has the type `int[]`,
  is an instance of `int[]`, and a virtual call on it dispatches on `int[]`.
- `heapExplicit_arrays_nonvacuous`: the premises of `heapExplicit_overapproximates` hold together
  on a program with an array type.
-/

namespace Cortex.Sem.ArrayModelExamples

open Imperative Lambda HeapModel

/-! ## The model -/

/-- An object of the model: the address `a` with the tag `g` and the length `n`. -/
private abbrev CompositeA := Int × String × Int

/-- A reference of the model: `none` is `Null`, `some o` the reference of the object `o`. -/
private abbrev RefA := Option CompositeA

/-- A heap of the model: the allocation counter, the tag and the length of each object, and the
elements of every reference. -/
private structure HeapA where
  count : Nat
  tags : Int → String
  lens : Int → Int
  elems : RefA → Int → Int

/-- The reference `o` is allocated in `h`. -/
private def HeapA.alloc (h : HeapA) : RefA → Bool
  | none => false
  | some (a, g, n) => decide (0 ≤ a ∧ a < h.count ∧ h.tags a = g ∧ h.lens a = n)

/-- The length of a reference: its own, `0` for `Null`. -/
private def lenOf : RefA → Int
  | none => 0
  | some (_, _, n) => n

/-- The tag of a reference: its own, the empty name for `Null`. -/
private def tagOf : RefA → String
  | none => ""
  | some (_, g, _) => g

/-- The carriers of the sorts the model interprets. -/
private def carrier : String → List LSort → Type
  | "Ref", [] => RefA
  | "Composite", [] => CompositeA
  | "Heap", [] => HeapA
  | "Locs", [] => RefA → Unit → Bool
  | "FieldId", [] => Unit
  | "Field", [.tcons "Map" [.tcons "int" [], .tcons "int" []]] => Unit
  | "Map", [.tcons "int" [], .tcons "int" []] => Int → Int
  | "Tag", [] => String
  | _, _ => Unit

private instance carrier_inhabited : TyConstrInterp.AllInhabited carrier where
  inhabited name args := by
    unfold carrier
    split
    · exact ⟨none⟩
    · exact ⟨(0, "", 0)⟩
    · exact ⟨⟨0, fun _ => "", fun _ => 0, fun _ _ => 0⟩⟩
    · exact ⟨fun _ _ => false⟩
    · exact ⟨()⟩
    · exact ⟨()⟩
    · exact ⟨fun _ => 0⟩
    · exact ⟨""⟩
    · exact ⟨()⟩

/-- The interpretation of the operators other than the tags. -/
private noncomputable def opRest : (name : String) → (s : LSort) → SortDenote carrier s
  | "Bool.Not", .tcons "arrow" [.tcons "bool" [], .tcons "bool" []] => fun (b : Bool) => !b
  | "Bool.Or", .tcons "arrow" [.tcons "bool" [], .tcons "arrow" [.tcons "bool" [],
      .tcons "bool" []]] => fun (a b : Bool) => a || b
  | "Bool.Implies", .tcons "arrow" [.tcons "bool" [], .tcons "arrow" [.tcons "bool" [],
      .tcons "bool" []]] => fun (a b : Bool) => !a || b
  | "Ref.null", .tcons "Ref" [] => (none : RefA)
  | "Ref.ofComposite", .tcons "arrow" [.tcons "Composite" [], .tcons "Ref" []] =>
    fun (o : CompositeA) => (some o : RefA)
  | "Ref.composite", .tcons "arrow" [.tcons "Ref" [], .tcons "Composite" []] =>
    fun (r : RefA) => r.getD (0, "", 0)
  | "Ref.tag", .tcons "arrow" [.tcons "Ref" [], .tcons "Tag" []] => tagOf
  | "Composite.tag", .tcons "arrow" [.tcons "Composite" [], .tcons "Tag" []] =>
    fun (o : CompositeA) => tagOf (some o)
  | "Locs.none", .tcons "Locs" [] => fun (_ : RefA) (_ : Unit) => false
  | "Int.Le", .tcons "arrow" [.tcons "int" [], .tcons "arrow" [.tcons "int" [],
      .tcons "bool" []]] => fun (a b : Int) => decide (a ≤ b)
  | "Array$length", .tcons "arrow" [.tcons "Ref" [], .tcons "int" []] => lenOf
  | "select", .tcons "arrow" [.tcons "Map" [.tcons "int" [], .tcons "int" []],
      .tcons "arrow" [.tcons "int" [], .tcons "int" []]] => fun (m : Int → Int) (i : Int) => m i
  | "update", .tcons "arrow" [.tcons "Map" [.tcons "int" [], .tcons "int" []],
      .tcons "arrow" [.tcons "int" [], .tcons "arrow" [.tcons "int" [],
      .tcons "Map" [.tcons "int" [], .tcons "int" []]]]] =>
    fun (m : Int → Int) (i v : Int) (j : Int) => if j = i then v else m j
  | "Heap.read", .tcons "arrow" [.tcons "Heap" [], .tcons "arrow" [.tcons "Ref" [],
      .tcons "arrow" [.tcons "Field" [.tcons "Map" [.tcons "int" [], .tcons "int" []]],
      .tcons "Map" [.tcons "int" [], .tcons "int" []]]]] =>
    fun (h : HeapA) (o : RefA) (_ : Unit) => h.elems o
  | "Heap.write", .tcons "arrow" [.tcons "Heap" [], .tcons "arrow" [.tcons "Ref" [],
      .tcons "arrow" [.tcons "Field" [.tcons "Map" [.tcons "int" [], .tcons "int" []]],
      .tcons "arrow" [.tcons "Map" [.tcons "int" [], .tcons "int" []], .tcons "Heap" []]]]] =>
    fun (h : HeapA) (o : RefA) (_ : Unit) (m : Int → Int) =>
      ({ h with elems := fun p => if p = o then m else h.elems p } : HeapA)
  | "Heap.allocated", .tcons "arrow" [.tcons "Heap" [], .tcons "arrow" [.tcons "Ref" [],
      .tcons "bool" []]] => fun (h : HeapA) (o : RefA) => h.alloc o
  | "$Heap.closed", .tcons "arrow" [.tcons "Heap" [], .tcons "bool" []] => fun (_ : HeapA) => true
  | "Heap.grows", .tcons "arrow" [.tcons "Heap" [], .tcons "arrow" [.tcons "Heap" [],
      .tcons "bool" []]] => fun (h h' : HeapA) =>
    @decide (∀ o, h.alloc o = true → h'.alloc o = true) (Classical.propDecidable _)
  | "Heap.onlyModifies", .tcons "arrow" [.tcons "Heap" [], .tcons "arrow" [.tcons "Heap" [],
      .tcons "arrow" [.tcons "Locs" [], .tcons "bool" []]]] =>
    fun (h h' : HeapA) (l : RefA → Unit → Bool) =>
      @decide (∀ o, l o () = false → h'.elems o = h.elems o) (Classical.propDecidable _)
  | "Field.id", .tcons "arrow" [.tcons "Field" [.tcons "Map" [.tcons "int" [], .tcons "int" []]],
      .tcons "FieldId" []] => fun (_ : Unit) => ()
  | "Locs.mem", .tcons "arrow" [.tcons "Locs" [], .tcons "arrow" [.tcons "Ref" [],
      .tcons "arrow" [.tcons "FieldId" [], .tcons "bool" []]]] =>
    fun (l : RefA → Unit → Bool) (o : RefA) (k : Unit) => l o k
  | "Locs.at", .tcons "arrow" [.tcons "Ref" [], .tcons "arrow" [.tcons "FieldId" [],
      .tcons "Locs" []]] =>
    fun (p : RefA) (j : Unit) (o : RefA) (k : Unit) => decide (o = p ∧ k = j)
  | "Locs.object", .tcons "arrow" [.tcons "Ref" [], .tcons "Locs" []] =>
    fun (p : RefA) (o : RefA) (_ : Unit) => decide (o = p)
  | _, s => @default _ (SortDenote.inhabited carrier carrier_inhabited.inhabited s)

/-- The interpretation of the operators: a constant of sort `Tag` is its name, so that the tag
of the arrays of an element type is the name `arrayTagName` of the type. -/
private noncomputable def opI (name : String) : (s : LSort) → SortDenote carrier s
  | .tcons "Tag" [] => (name : String)
  | s => opRest name s

/-! ## The factory -/

/-- The names of the reference and heap-API functions of the program. -/
private def apiNames : List String :=
  ["Ref.null", "Ref.ofComposite", "Ref.composite", "Ref.tag", "Locs.none", "Heap.read",
    "Heap.write", "Heap.allocated", "$Heap.closed", "Heap.grows", "Heap.onlyModifies", "Field.id",
    "Locs.mem", "Locs.at", "Locs.object", "Array$length", "select", "update", elemsName .int]

/-- The functions of the factory have distinct names. -/
private theorem funcs_nodup : ((funcs apiNames).toList.map (·.name.name)).Nodup := by decide

/-- The modeled factory. -/
private noncomputable abbrev fac : Core.Expression.Factory := HeapModel.fac apiNames carrier opI rfl

/-- A Boolean value of the model holds exactly when its Boolean is `true`. -/
private theorem holds {b : Bool} :
    (some ⟨carrier, .bool, b⟩ : Option SemValue) = some (HasBool.ttVal (P := Core.Expression) fac)
      ↔ b = true :=
  holds_iff

/-- A value of the model at the sort of `t`. -/
private abbrev sv (t : LMonoTy) (x : SortDenote carrier (t.substTyVars fun _ => .bool)) :
    SemValue :=
  ⟨carrier, _, x⟩

/-- The binding of the variable `n` to the value `x` of the sort of `t`. -/
private abbrev bnd (n : String) (t : LMonoTy)
    (x : SortDenote carrier (t.substTyVars fun _ => .bool)) : String × SemValue :=
  (n, sv t x)

/-! ## The program -/

/-- The variable `n`. -/
private abbrev var (n : String) : Core.Expression.Ident := ⟨n, ()⟩

/-- `int[]`. -/
private abbrev intArr : LMonoTy := arrayTy .int

/-- A body of one block, `b0`, running `cmds` and returning. -/
private def oneBlock (cmds : List IRCmd) : Body :=
  { cfg := { entry := "b0", blocks := [("b0", { cmds, transfer := .finish .empty })] },
    handlers := [] }

/-- The body of `main`: it declares `a : int[]` and `x : int`, then runs `a := new int[2]`,
`a[0] := 5` and `x := a.length`. -/
private def arrBody : Body :=
  oneBlock [.cmd (.init (var "a") (.forAll [] intArr) .nondet .empty),
    .cmd (.init (var "x") (.forAll [] .int) .nondet .empty),
    .newArray (var "a") (.forAll [] .int) (.intConst Core.coreLoc 2) .empty,
    .writeElem (mkFvar "a") (.intConst Core.coreLoc 0) (.intConst Core.coreLoc 5) (.forAll [] .int)
      .empty,
    .arrayLength (var "x") (mkFvar "a") .empty]

/-- The program: no composite, and the procedure `main`. -/
private def arrProg : UnorderedProgram :=
  { composites := [],
    procedures := [
      { name := "main", inputs := [], outputs := [], throws := none, body := some arrBody }] }

/-- The program context of the runs. -/
private abbrev Γ₀ : UnorderedProgram := (Program.unordered arrProg).ctx

/-- `int` reads as itself. -/
private theorem eraseMono_int : eraseMono Γ₀ .int = .int := by
  simp [eraseMono, eraseRefs, eraseRefsList, constrainedValueTy, constrainedBase, isRefName,
    UnorderedProgram.findComposite?, arrayElem?, arrProg, Program.ctx, LMonoTy.int]

/-- `bool` reads as itself. -/
private theorem eraseMono_bool : eraseMono Γ₀ .bool = .bool := by
  simp [eraseMono, eraseRefs, eraseRefsList, constrainedValueTy, constrainedBase, isRefName,
    UnorderedProgram.findComposite?, arrayElem?, arrProg, Program.ctx, LMonoTy.bool]

/-- The one array type of the program is `int[]`. -/
private theorem arrayTys_eq : arrayTys Γ₀ = [intArr] := by
  simp [arrayTys, procArrayTys, bodyArrayTys, cmdArrayTys, baseArrayTys, tysArrayTys,
    monoArrayTys, monoArrayTysList, arrProg, arrBody, oneBlock, Program.ctx, arrayElem?, arrayTy,
    intArr]
  rfl

/-- The elements of the program's arrays are at `int`. -/
private theorem elemTys_eq : elemTys Γ₀ = [.int] := by
  simp only [elemTys, arrayTys_eq, intArr, arrayTy, arrayElem?, List.filterMap_cons,
    Option.map_some, List.filterMap_nil, eraseMono_int, List.eraseDups_cons, List.filter_nil,
    List.eraseDups_nil]

/-! ## The laws -/

/-- The tag of the arrays of `t` is the name `arrayTagName t`. -/
private theorem arrayTag_eval (t : LMonoTy) :
    apiEval fac [] (arrayTagT t) = some (sv tagTy (arrayTagName t)) :=
  apiEval_of_Denotes (fun x hx => by simp [arrayTagT, LExpr.LExpr.getVars] at hx)
    (LExpr.typeCheck_to_HasTypeA rfl) rfl Denotes.op_ann

/-- The model satisfies the reference laws, those of the tags of arrays included, of every
program without composites whose reference functions it declares. -/
theorem refTag {Γ : UnorderedProgram} (hn : ∀ n ∈ refTagNames Γ, n ∈ "Bool.Not" :: apiNames)
    (hc : Γ.composites = []) : RefTagModel Γ fac where
  declared n h := name_mem funcs_nodup (hn n h)
  tagsDistinct c hc' := by rw [hc] at hc'; cases hc'
  arrayTagsDistinct t t' hne := LExpr.denoteEval_eq_false (arrayTag_eval t) (arrayTag_eval t')
    rfl fun h => hne (arrayTagName_inj (eq_of_heq (SemValue.mk.inj h).2.2))
  arrayTagsNotClass _ t c hc' := by rw [hc] at hc'; cases hc'

/-- `Ref.ofComposite(o)` is `some o`. -/
private theorem ofComposite_eval (o : CompositeA) :
    CompositeRef fac (sv compositeTy o) (sv refTy (some o)) := by
  api_eval
  rfl

/-- `o == Null` fails on the reference `some o` of an object. -/
private theorem notNull_eval (o : CompositeA) :
    apiFails fac [bnd "$o" refTy (some o)] (.eq Core.coreLoc (apiVar "$o") nullRef) := by
  api_eval
  exact some_bool (@decide_eq_false _ (Classical.propDecidable _) (Option.some_ne_none o))

/-- `Ref.ofComposite` is an isomorphism of the objects onto the references `some o`. -/
private theorem compositeIso : CompositeIso fac where
  total o ho := by
    obtain ⟨a, rfl⟩ := ofTy ho
    exact ⟨_, ofComposite_eval a, ⟨rfl, rfl⟩, notNull_eval a⟩
  inj o o' r h h' := by
    obtain ⟨a, rfl⟩ := ofTy (HeapExplicit.compositeRef_isComposite h)
    obtain ⟨b, rfl⟩ := ofTy (HeapExplicit.compositeRef_isComposite h')
    have he := (ofComposite_eval a).symm.trans (h.trans (h'.symm.trans (ofComposite_eval b)))
    simp only [Option.some.injEq] at he
    cases he
    rfl
  onto r hr hn := by
    obtain ⟨y, rfl⟩ := ofTy hr
    change RefA at y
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

/-- A location set of the model. -/
private abbrev LocsV := RefA → Unit → Bool

/-- `Heap.allocated(h, o)` is the allocation of `o` in `h`. -/
private theorem allocated_eval (x : HeapA) (y : RefA) :
    apiEval fac [bnd "$h" heapTy x, bnd "$o" refTy y] (allocatedT (apiVar "$h") (apiVar "$o")) =
      some ⟨carrier, .bool, x.alloc y⟩ := by
  api_eval
  rfl

/-- `Heap.grows(h, h')` holds when every reference allocated in `h` is allocated in `h'`. -/
private theorem grows_eval (x y : HeapA) :
    apiEval fac [bnd "$h" heapTy x, bnd "$h'" heapTy y] (growsT (apiVar "$h") (apiVar "$h'")) =
      some ⟨carrier, .bool,
        @decide (∀ o, x.alloc o = true → y.alloc o = true) (Classical.propDecidable _)⟩ := by
  api_eval
  rfl

/-- `Heap.onlyModifies(h, h', L)` holds when `h'` agrees with `h` on the elements of every
reference outside `L`. -/
private theorem onlyMod_eval (a b : HeapA) (c : LocsV) :
    apiEval fac [bnd "$h" heapTy a, bnd "$h'" heapTy b, bnd "$L" locsTy c]
      (onlyModifiesT (apiVar "$h") (apiVar "$h'") (apiVar "$L")) =
    some ⟨carrier, .bool, @decide (∀ o, c o () = false → b.elems o = a.elems o)
      (Classical.propDecidable _)⟩ := by
  api_eval
  rfl

/-- `Locs.mem(L, o, k)` is the membership of `(o, k)` in `L`. -/
private theorem mem_eval (c : LocsV) (o : RefA) (k : Unit) :
    apiEval fac [bnd "$L" locsTy c, bnd "$o" refTy o, bnd "$k" fieldIdTy k]
      (locsMemT (apiVar "$L") (apiVar "$o") (apiVar "$k")) = some ⟨carrier, .bool, c o k⟩ := by
  api_eval
  rfl

/-- `Heap.read(h, o, Array$elems$…)[i]` is the element `i` of `o` in `h`. -/
private theorem readElem_eval (x : HeapA) (y : RefA) (i : Int) :
    apiEval fac [bnd "$h" heapTy x, bnd "$o" refTy y, bnd "$i" .int i] (elemReadT .int) =
      some (sv .int (x.elems y i)) := by
  api_eval
  rfl

/-- The heap `x` with the element `i` of `y` set to `w`. -/
private abbrev putA (x : HeapA) (y : RefA) (i w : Int) : HeapA :=
  { x with elems := fun p => if p = y then fun j => if j = i then w else x.elems y j
    else x.elems p }

/-- `Heap.write(h, o, Array$elems$…, Heap.read(h, o, Array$elems$…)[i := w])` gives the element
`i` of `o` the value `w`. -/
private theorem writeElem_eval (x : HeapA) (y : RefA) (i w : Int) :
    apiEval fac [bnd "$h" heapTy x, bnd "$o" refTy y, bnd "$i" .int i, bnd "$w" .int w]
      (elemWriteT .int) = some (sv heapTy (putA x y i w)) := by
  api_eval
  rfl

/-- `Array$length(o)` is the length of `o`. -/
private theorem length_eval (x : HeapA) (y : RefA) :
    apiEval fac [bnd "$h" heapTy x, bnd "$o" refTy y] lengthReadT = some (sv .int (lenOf y)) := by
  api_eval
  rfl

/-- `Locs.mem(L, o, Field.id(Array$elems$…))` is the membership of `(o, ())` in `L`. -/
private theorem memElem_eval (c : LocsV) (o : RefA) :
    apiEval fac [bnd "$L" locsTy c, bnd "$o" refTy o]
      (locsMemT (apiVar "$L") (apiVar "$o") (elemIdT .int)) = some ⟨carrier, .bool, c o ()⟩ := by
  api_eval
  rfl

/-- `$Heap.closed(h)` holds in every heap. -/
private theorem closed_eval (x : HeapA) :
    apiHolds fac [bnd "$h" heapTy x] (closedT (apiVar "$h")) := by
  api_eval
  rfl

/-- The model satisfies the heap laws, those of the elements included, of every
program without fields whose arrays have elements at `int` and whose heap API functions it
declares. -/
theorem heapApi {Γ : UnorderedProgram} (hn : ∀ n ∈ heapApiNames Γ, n ∈ "Bool.Not" :: apiNames)
    (hf : programFields Γ = []) (he : ∀ t ∈ elemTys Γ, t = .int) : HeapApiModel Γ fac where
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
    exact (onlyMod_eval x x l).trans
      (some_bool (@decide_eq_true _ (Classical.propDecidable _) fun _ _ => rfl))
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
    have hsub' (q : RefA) (k : Unit) (hq : (l : LocsV) q k = false) :
        (m : LocsV) q k = false :=
      Bool.eq_false_iff.mpr fun hm => by
        simp [bool_inj ((mem_eval l q k).symm.trans (hsub (bnd "$o" refTy q).2
          (bnd "$k" fieldIdTy k).2 ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
          ((mem_eval m q k).trans (holds_iff.mpr hm))))] at hq
    exact (onlyMod_eval x0 x2 l).trans
      (some_bool (@decide_eq_true _ (Classical.propDecidable _) fun q hq =>
        ((h12' q (hsub' q _ hq)).trans (h01' q hq))))
  memAt p j o k hp hj ho hk := by
    obtain ⟨yp, rfl⟩ := ofTy hp
    obtain ⟨yj, rfl⟩ := ofTy hj
    obtain ⟨yo, rfl⟩ := ofTy ho
    obtain ⟨yk, rfl⟩ := ofTy hk
    change RefA at yp yo
    change Unit at yj yk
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
  memObject p o k hp ho hk := by
    obtain ⟨yp, rfl⟩ := ofTy hp
    obtain ⟨yo, rfl⟩ := ofTy ho
    obtain ⟨yk, rfl⟩ := ofTy hk
    change RefA at yp yo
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
  fieldIdsDistinct r d hrd := by rw [hf] at hrd; cases hrd
  frame r d hrd := by rw [hf] at hrd; cases hrd
  readWriteSame r d hrd := by rw [hf] at hrd; cases hrd
  writeOnlyModifies r d hrd := by rw [hf] at hrd; cases hrd
  writeKeepsAllocated r d hrd := by rw [hf] at hrd; cases hrd
  elemFrame t ht h0 h1 L o i hh0 hh1 hL ho hi hmod hnot := by
    obtain rfl := he t ht
    obtain ⟨x0, rfl⟩ := ofTy hh0
    obtain ⟨x1, rfl⟩ := ofTy hh1
    obtain ⟨l, rfl⟩ := ofTy hL
    obtain ⟨y, rfl⟩ := ofTy ho
    obtain ⟨j, rfl⟩ := ofTy hi
    have hm := @of_decide_eq_true _ (Classical.propDecidable _)
      (bool_inj ((onlyMod_eval x0 x1 l).symm.trans hmod))
    rw [readElem_eval x1 y j, readElem_eval x0 y j,
      hm y (bool_inj ((memElem_eval l y).symm.trans hnot))]
  elemReadWriteSame t ht h o i w h' hh ho hi hw hwr := by
    obtain rfl := he t ht
    obtain ⟨x, rfl⟩ := ofTy hh
    obtain ⟨y, rfl⟩ := ofTy ho
    change RefA at y
    obtain ⟨j, rfl⟩ := ofTy hi
    change Int at j
    obtain ⟨z, rfl⟩ := ofTy hw
    cases (writeElem_eval x y j z).symm.trans hwr
    exact (readElem_eval _ y j).trans (by simp)
  elemReadWriteOther t ht h o i j w h' hh ho hi hj hw hne hwr := by
    obtain rfl := he t ht
    obtain ⟨x, rfl⟩ := ofTy hh
    obtain ⟨y, rfl⟩ := ofTy ho
    change RefA at y
    obtain ⟨a, rfl⟩ := ofTy hi
    obtain ⟨b, rfl⟩ := ofTy hj
    change Int at a b
    obtain ⟨z, rfl⟩ := ofTy hw
    cases (writeElem_eval x y a z).symm.trans hwr
    have hba : b ≠ a := fun e => hne (e ▸ rfl)
    rw [readElem_eval _ y b, readElem_eval x y b]
    simp [hba]
  elemWriteOnlyModifies t ht h o i w h' hh ho hi hw hwr := by
    obtain rfl := he t ht
    obtain ⟨x, rfl⟩ := ofTy hh
    obtain ⟨y, rfl⟩ := ofTy ho
    change RefA at y
    obtain ⟨j, rfl⟩ := ofTy hi
    change Int at j
    obtain ⟨z, rfl⟩ := ofTy hw
    cases (writeElem_eval x y j z).symm.trans hwr
    api_eval
    refine some_bool (@decide_eq_true _ (Classical.propDecidable _) fun p hp => ?_)
    have hp' : decide (p = y ∧ () = ()) = false := hp
    exact ite_eq_right fun h => by simp only [h, and_self, decide_true] at hp'; cases hp'
  elemWriteKeepsAllocated t ht h o i w h' p hh ho hi hw hp hwr := by
    obtain rfl := he t ht
    obtain ⟨x, rfl⟩ := ofTy hh
    obtain ⟨y, rfl⟩ := ofTy ho
    obtain ⟨j, rfl⟩ := ofTy hi
    obtain ⟨z, rfl⟩ := ofTy hw
    obtain ⟨q, rfl⟩ := ofTy hp
    cases (writeElem_eval x y j z).symm.trans hwr
    exact (allocated_eval _ q).trans (allocated_eval x q).symm
  elemIdsDistinct t ht t' ht' hne := absurd ((he t ht).trans (he t' ht').symm) hne
  elemFieldIdsDistinct t ht r d hrd := by rw [hf] at hrd; cases hrd
  boolNot _ := rfl
  boolOr _ _ := rfl
  boolImplies _ _ := rfl
  closed h hh _ := by
    obtain ⟨x, rfl⟩ := ofTy hh
    exact closed_eval x
  compositeIso := compositeIso

/-- The model satisfies the reference laws of `arrProg`. -/
theorem refTag₀ : RefTagModel Γ₀ fac := refTag (by decide) rfl

/-- The model satisfies the heap laws of `arrProg`, whose elements are at `int`. -/
theorem heapApi₀ : HeapApiModel Γ₀ fac :=
  heapApi (by rw [heapApiNames]; decide) rfl fun t ht => by
    rw [elemTys_eq, List.mem_singleton] at ht; exact ht

/-! ## Allocation -/

/-- The heap after the allocation of an array of the element type `int` and of length `n` in
`h`: the counter is incremented and the new object gets the tag of `int[]` and the length `n`;
the elements are those of `h`. -/
private def allocArr (h : HeapA) (n : Int) : HeapA :=
  { count := h.count + 1,
    tags := fun a => if a = h.count then arrayTagName .int else h.tags a,
    lens := fun a => if a = h.count then n else h.lens a,
    elems := h.elems }

/-- The object of the array that `allocArr h n` allocates. -/
private abbrev newObj (h : HeapA) (n : Int) : CompositeA := ((h.count : Int), arrayTagName .int, n)

/-- The reference of the array that `allocArr h n` allocates. -/
private abbrev newRef (h : HeapA) (n : Int) : RefA := some (newObj h n)

/-- In every heap of the model, `new int[n]` can allocate an array of length `n`: the object
`newObj h n`, its reference `newRef h n` and the heap `allocArr h n` satisfy `NewArr`. -/
theorem newArr_model (h : HeapA) (n : Int) :
    NewArr Γ₀ fac (sv heapTy h) .int (sv .int n) (sv compositeTy (newObj h n))
      (sv refTy (newRef h n)) (sv heapTy (allocArr h n)) := by
  refine ⟨.inl (ofComposite_eval _), (allocated_eval _ _).trans (some_bool (by simp [HeapA.alloc])),
    (allocated_eval _ _).trans
      (some_bool (by simp [HeapA.alloc, allocArr, Int.lt_add_one_iff])), ?_,
    fun o ho ha => ?_, ?_, ?_, length_eval _ _, ?_⟩
  · api_eval
    exact some_bool (@decide_eq_true _ (Classical.propDecidable _) rfl)
  · obtain ⟨q, rfl⟩ := ofTy ho
    have hq := bool_inj ((allocated_eval _ q).symm.trans ha)
    rcases q with _ | ⟨a, g, m⟩
    · cases hq
    · simp only [HeapA.alloc] at hq
      obtain ⟨h0, hlt, htg, hln⟩ := of_decide_eq_true hq
      simp only [allocArr, Int.natCast_add, Int.cast_ofNat_Int] at hlt
      by_cases hc : a = h.count
      · subst hc
        simp only [allocArr, ↓reduceIte] at htg hln
        exact .inr (by rw [← htg, ← hln])
      · simp only [allocArr, hc, ↓reduceIte] at htg hln
        refine .inl ((allocated_eval _ _).trans (some_bool ?_))
        simpa [HeapA.alloc] using ⟨h0, by omega, htg, hln⟩
  · refine (grows_eval _ _).trans (some_bool (@decide_eq_true _ (Classical.propDecidable _) ?_))
    rintro (_ | ⟨a, g, m⟩) ha
    · cases ha
    · have ha' : 0 ≤ a ∧ a < h.count ∧ h.tags a = g ∧ h.lens a = m := by
        simpa [HeapA.alloc] using ha
      have hne : a ≠ h.count := by omega
      simpa [HeapA.alloc, allocArr, hne] using
        ⟨ha'.1, (by show a < ((h.count + 1 : Nat) : Int); omega), ha'.2.2⟩
  · api_eval
    exact some_bool (@decide_eq_true _ (Classical.propDecidable _) fun _ _ => rfl)
  · refine ⟨fun r d hd => ?_, fun t ht o i w _ _ hr => ?_⟩
    · have hm := findField?_mem hd
      cases hm
    · rw [elemTys_eq, List.mem_singleton] at ht
      subst ht
      exact safeRef_of_isOfTy (elemRead_typed hr) (by decide) (by decide) (by decide)

/-- `int` is inhabited: it is no constrained type. -/
private theorem int_inhabited : ElemInhabited Γ₀ fac .int :=
  ⟨sv .int (0 : Int), by rw [eraseMono_int]; exact ⟨rfl, rfl⟩,
    fun _ _ hn => by simp [constrainedName?, arrProg, Program.ctx] at hn⟩

/-! ## The array commands -/

/-- The heap the examples start from: nothing is allocated. -/
private def heap₀ : HeapA := ⟨0, fun _ => "", fun _ => 0, fun _ _ => 0⟩

/-- A state of the examples: the store `σ`, the model's factory and the heap `h`. -/
private noncomputable abbrev st (σ : Store) (h : HeapA) : CState := ⟨⟨σ, fac⟩, sv heapTy h, none⟩

/-- An object that `a` holds before `a := new int[2]`. -/
private abbrev composite₀ : CompositeA := (0, "", 0)

/-- The store before `a := new int[2]`: `a` holds the object `composite₀`, `x` holds `0` and `b`
holds `false`. -/
private noncomputable def σ₀ : Store :=
  (((bindStore []).update (var "a") (sv compositeTy composite₀)).update (var "x")
    (sv .int (0 : Int))).update (var "b") (sv .bool false)

/-- The array `new int[2]` allocates in `heap₀`. -/
private abbrev arr₀ : CompositeA := newObj heap₀ 2

/-- The heap after `a := new int[2]`. -/
private abbrev heap₁ : HeapA := allocArr heap₀ 2

/-- The store after `a := new int[2]`. -/
private noncomputable def σ₁ : Store := σ₀.update (var "a") (sv compositeTy arr₀)

/-- The heap after `a[0] := 5`. -/
private abbrev heap₂ : HeapA := putA heap₁ (some arr₀) 0 5

/-- The value of `a` after `a := new int[2]` is the new array. -/
private theorem eval_a : ceval Γ₀ fac σ₁ (mkFvar "a") = some (sv compositeTy arr₀) :=
  Core.eval_fvar fac (by simp [σ₁, SemanticStore.update]) rfl

/-- The reference of `arr₀` is allocated in a heap whose allocation test accepts it. -/
private theorem alloc_arr₀ (h : HeapA) (ha : h.alloc (some arr₀) = true) :
    apiHolds fac [("$h", sv heapTy h), ("$o", sv refTy (some arr₀))]
      (allocatedT (apiVar "$h") (apiVar "$o")) :=
  (allocated_eval h (some arr₀)).trans (holds_iff.mpr ha)

/-- `int[]` is the one array type of `arrProg`. -/
private theorem intArr_mem : intArr ∈ arrayTys Γ₀ := by
  rw [arrayTys_eq]
  exact List.mem_singleton_self _

/-- **The length after a write.** `a := new int[2]`, then `a[0] := 5`, then `x := a.length`:
the three commands step in the model, and the length read is `2`. -/
theorem length_after_write :
    EvalIRCmd Γ₀ (st σ₀ heap₀) (.newArray (var "a") (.forAll [] .int) (.intConst Core.coreLoc 2)
        .empty) (st σ₁ heap₁) (negLenEvents Γ₀ fac (sv .int (2 : Int)) .empty) ∧
      (∃ evs, EvalIRCmd Γ₀ (st σ₁ heap₁) (.writeElem (mkFvar "a") (.intConst Core.coreLoc 0)
        (.intConst Core.coreLoc 5) (.forAll [] .int) .empty) (st σ₁ heap₂) evs) ∧
      EvalIRCmd Γ₀ (st σ₁ heap₂) (.arrayLength (var "x") (mkFvar "a") .empty)
        (st (σ₁.update (var "x") (sv .int (2 : Int))) heap₂) [] :=
  ⟨.newArray rfl intArr_mem int_inhabited LExpr.denoteEval_intConst ⟨rfl, rfl⟩
    (newArr_model heap₀ 2)
    ⟨sv compositeTy composite₀, .forAll [] compositeTy, by simp [σ₀, SemanticStore.update],
      ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    (UpdateState.of_update (old := sv compositeTy composite₀)
      (by simp [σ₀, SemanticStore.update])),
    ⟨_, .writeElem eval_a (.inl (ofComposite_eval _)) (alloc_arr₀ _ (by decide))
      LExpr.denoteEval_intConst ⟨rfl, rfl⟩ LExpr.denoteEval_intConst
      (safeRef_of_isOfTy (t := .int) ⟨rfl, rfl⟩ (by decide) (by decide) (by decide))
      rfl intArr_mem (by rw [eraseMono_int]; exact ⟨rfl, rfl⟩)
      (by rw [eraseMono_int]; exact writeElem_eval heap₁ (some arr₀) 0 5)⟩,
    .arrayLength eval_a (.inl (ofComposite_eval _)) (alloc_arr₀ _ (by decide))
      (length_eval heap₂ (some arr₀))
      ⟨sv .int (0 : Int), .forAll [] .int, by simp [σ₁, σ₀, SemanticStore.update], ⟨rfl, rfl⟩,
        ⟨rfl, rfl⟩⟩
      (UpdateState.of_update (old := sv .int (0 : Int))
        (by simp [σ₁, σ₀, SemanticStore.update]))⟩

/-- **An array variable holds an object.** In the heap `heap₁`, which holds the array `arr₀`,
`init a : int[]`, then `a := new int[2]`: the relation reads `int[]` as `Composite`, so the
declaration gives `a` an object whose reference is allocated, here `arr₀`, and the allocation
then writes the new array to `a`. -/
theorem init_then_new :
    EvalIRCmd Γ₀ (st (bindStore []) heap₁)
        (.cmd (.init (var "a") (.forAll [] intArr) .nondet .empty))
        (st ((bindStore []).update (var "a") (sv compositeTy arr₀)) heap₁) [] ∧
      EvalIRCmd Γ₀ (st ((bindStore []).update (var "a") (sv compositeTy arr₀)) heap₁)
        (.newArray (var "a") (.forAll [] .int) (.intConst Core.coreLoc 2) .empty)
        (st (((bindStore []).update (var "a") (sv compositeTy arr₀)).update (var "a")
          (sv compositeTy (newObj heap₁ 2))) (allocArr heap₁ 2))
        (negLenEvents Γ₀ fac (sv .int (2 : Int)) .empty) := by
  have hea : eraseTy Γ₀ (.forAll [] intArr) = .forAll [] compositeTy := by
    simp [eraseTy, eraseMono, constrainedValueTy, arrayValueTy, constrainedBase, arrayElem?, intArr,
      arrayTy, eraseRefs, eraseRefsList, compositeTy, isRefName, UnorderedProgram.findComposite?,
      Program.ctx, arrProg]
  refine ⟨EvalIRCmd.base (evs := [])
    (.eval_init_unconstrained
      (InitState.of_update (P := Core.Expression) (v := sv compositeTy arr₀) rfl)
      (hea ▸ (show HasVal.valueOfTy (P := Core.Expression) fac (sv compositeTy arr₀)
          (.forAll [] compositeTy)
        from ⟨rfl, rfl⟩)) (Core.coreEvaluator_WellFormedSemanticEvalVar fac))
    (safe_writes_update
      (safeRef_of_compositeRef (ofComposite_eval _) (alloc_arr₀ _ (by decide)))) rfl,
    .newArray rfl intArr_mem int_inhabited LExpr.denoteEval_intConst ⟨rfl, rfl⟩
      (newArr_model heap₁ 2)
      ⟨sv compositeTy arr₀, .forAll [] compositeTy, by simp [SemanticStore.update], ⟨rfl, rfl⟩,
        ⟨rfl, rfl⟩⟩
      (UpdateState.of_update (old := sv compositeTy arr₀) (by simp [SemanticStore.update]))⟩

/-- **A negative length.** `a := new int[-1]` steps: it asserts that the length is not
negative, which fails, and allocates an array of length `-1`. -/
theorem negLength_fails :
    ∃ s', EvalIRCmd Γ₀ (st σ₀ heap₀)
        (.newArray (var "a") (.forAll [] .int) (.intConst Core.coreLoc (-1)) .empty) s'
        (negLenEvents Γ₀ fac (sv .int (-1 : Int)) .empty) ∧
      ∃ e, negLenEvents Γ₀ fac (sv .int (-1 : Int)) .empty = [.assert e] ∧
        Core.Expression.eval e.factory e.store e.expr =
          some (HasBool.ffVal (P := Core.Expression) fac) := by
  refine ⟨_, .newArray rfl intArr_mem int_inhabited LExpr.denoteEval_intConst ⟨rfl, rfl⟩
    (newArr_model heap₀ (-1))
    ⟨sv compositeTy composite₀, .forAll [] compositeTy, by simp [σ₀, SemanticStore.update],
      ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    (UpdateState.of_update (old := sv compositeTy composite₀)
      (by simp [σ₀, SemanticStore.update])),
    _, rfl, ?_⟩
  have he : eraseExpr Γ₀ nonNegT = nonNegT := by
    simp [eraseExpr, nonNegT, intLeT, intLitT, apiCall, mkApp, mkFvar,
      LExpr.replaceUserProvidedType, HeapExplicit.eraseMono_arrow, eraseMono_int, eraseMono_bool]
  show Core.Expression.eval fac (bindStore [(lenVar, sv .int (-1 : Int))])
    (eraseExpr Γ₀ nonNegT) = _
  rw [he]
  show apiEval fac [bnd lenVar .int (-1 : Int)] nonNegT = _
  unfold nonNegT intLeT intLitT lenVar
  api_eval
  rfl

/-! ## The type of an array -/

/-- An object of the model is an array of the element type `t` exactly when its tag is the name
of the tag of `t`'s arrays. -/
private theorem isArrayOf_iff (o : CompositeA) (t : LMonoTy) :
    IsArrayOf fac (sv compositeTy o) t ↔ o.2.1 = arrayTagName t := by
  have e3 : apiEval fac [bnd "$o" refTy (some o)] (arrayTagT t) =
      some (sv tagTy (arrayTagName t)) :=
    (LExpr.denoteEval_congr (M := fac) _ fun _ _ h => by
      simp [arrayTagT, LExpr.freeVars] at h).trans (arrayTag_eval t)
  have e4 : apiEval fac [bnd "$o" refTy (some o)] (tagOfT (apiVar "$o")) =
      some (sv tagTy o.2.1) := by
    api_eval
    rfl
  refine ⟨fun ⟨r, hr, _, h⟩ => ?_, fun hg => ⟨_, .inl (ofComposite_eval o),
    not_holds_of_fails (notNull_eval o), LExpr.denoteEval_eq_true e4 (hg ▸ e3)⟩⟩
  rcases hr with hr | ⟨hv, -⟩
  · obtain rfl := Option.some.inj (hr.symm.trans (ofComposite_eval o))
    exact Classical.byContradiction fun hne => not_holds_of_fails
      (LExpr.denoteEval_eq_false e4 e3 rfl fun he => hne (eq_of_heq (SemValue.mk.inj he).2.2)) h
  · exact absurd (isOfTy_unique (⟨rfl, rfl⟩ : IsOfTy fac (sv compositeTy o) compositeTy) hv)
      (by decide)

/-- **The type of a new array.** The array `new int[n]` allocates has the type `int[]`: its tag is
the tag of the arrays of `int`, and of no other element type. -/
theorem semDynTy_array (h : HeapA) (n : Int) :
    semDynTy Γ₀ fac (sv compositeTy (newObj h n)) = some intArr := by
  have hex : ∃ t, IsArrayOf fac (sv compositeTy (newObj h n)) t := ⟨.int, (isArrayOf_iff ..).2 rfl⟩
  have hc : hex.choose = .int :=
    (arrayTagName_inj ((isArrayOf_iff _ _).1 hex.choose_spec).symm)
  simp only [semDynTy, semDynType, arrProg, Program.ctx, List.find?_nil, Option.map_none,
    hex, ↓reduceDIte, hc]

/-- **A type test of an array.** `b := a instanceof int[]`, with `a` the array `new int[2]`
allocates, writes `true`. -/
theorem instanceOf_array :
    EvalIRCmd Γ₀ (st σ₁ heap₁) (.instanceOf (var "b") (mkFvar "a") (.forAll [] intArr) .empty)
      (st (σ₁.update (var "b") (sv .bool true)) heap₁) [] :=
  .instanceOf (b := true) rfl eval_a ⟨intArr, semDynTy_array heap₀ 2, rfl⟩
    ⟨sv .bool false, .forAll [] .bool, by simp [σ₁, σ₀, SemanticStore.update], ⟨rfl, rfl⟩,
      ⟨rfl, rfl⟩⟩
    (UpdateState.of_update (old := sv .bool false) (by simp [σ₁, σ₀, SemanticStore.update]))

/-- **A virtual call on an array.** A virtual call whose receiver is the array `new int[2]`
allocates dispatches on the type `int[]`: it emits the checks of its arguments, then runs the
procedure `Γ.dispatch owner meth int[]`. -/
theorem virtualCall_array {lhs owner meth rs md s' evs}
    (hc : CallProc Γ₀ (st σ₁ heap₁) lhs (Γ₀.dispatch owner meth intArr) (mkFvar "a" :: rs) md s'
      evs) :
    EvalIRCmd Γ₀ (st σ₁ heap₁) (.virtualCall lhs owner meth (mkFvar "a" :: rs) md) s'
      (stateCheckEvents Γ₀ (callPreChecks Γ₀ (implName owner meth) (mkFvar "a" :: rs) md)
        (st σ₁ heap₁) ++ evs) :=
  .virtualCall eval_a (semDynTy_array heap₀ 2) hc

/-! ## The heap made explicit on a program with an array variable -/

/-- The body of `main` of `arrVarProg`: it declares `a : int[]`. -/
private def arrVarBody : Body :=
  oneBlock [.cmd (.init (var "a") (.forAll [] intArr) .nondet .empty)]

/-- A program with an array type and no array command: the procedure `main` declares
`a : int[]`. -/
private def arrVarProg : UnorderedProgram :=
  { composites := [],
    procedures := [
      { name := "main", inputs := [], outputs := [], throws := none, body := some arrVarBody }] }

/-- The program context of `arrVarProg`. -/
private abbrev Γ₁ : UnorderedProgram := (Program.unordered arrVarProg).ctx

/-- The frame of a run of `main` of `arrVarProg`. -/
private def arrVarFrame : Frame := ⟨arrVarBody, none, [], [], "main"⟩

/-- The entry of a run of `main` of `arrVarProg`, without postconditions. -/
private def arrVarEntry : Entry := ⟨arrVarFrame, []⟩

/-- The one array type of `arrVarProg` is `int[]`. -/
private theorem arrayTys₁ : arrayTys Γ₁ = [intArr] := by
  simp [arrayTys, procArrayTys, bodyArrayTys, cmdArrayTys, baseArrayTys, tysArrayTys,
    monoArrayTys, monoArrayTysList, arrVarProg, arrVarBody, oneBlock, Program.ctx, arrayElem?,
    arrayTy, intArr]
  rfl

/-- The elements of `arrVarProg`'s arrays are at `int`. -/
private theorem elemTys₁ : elemTys Γ₁ = [.int] := by
  have hi : eraseMono Γ₁ .int = .int := by
    simp [eraseMono, eraseRefs, eraseRefsList, constrainedValueTy, constrainedBase, isRefName,
      arrayElem?, UnorderedProgram.findComposite?, arrVarProg, Program.ctx, LMonoTy.int]
  simp only [elemTys, arrayTys₁, intArr, arrayTy, arrayElem?, List.filterMap_cons,
    Option.map_some, List.filterMap_nil, hi, List.eraseDups_cons, List.filter_nil,
    List.eraseDups_nil]

/-- `$heap` is not a prefix of a string whose characters do not start with those of `$heap`. -/
private theorem heap_off {s : String} (h : "$heap".toList.isPrefixOf s.toList = false) :
    "$heap".isPrefixOf s = false :=
  Bool.eq_false_iff.2 fun h' => Bool.false_ne_true (h.symm.trans (HeapExplicit.pfx_toList h'))

open HeapExplicit in
/-- `HeapExplicit` accepts `arrVarProg`: it has an array type and no array command. -/
private theorem heapExplicit_ok : (HeapExplicit.run arrVarProg).isOk = true := by
  have hel : elemTys arrVarProg = [.int] := elemTys₁
  have ha : arrayFuncs arrVarProg =
      [opaqueFunc lengthName [] [("o", refTy)] .int,
        opaqueFunc (elemsName .int) [] [] (fieldTy (elemMapTy .int))] := by
    simp [arrayFuncs, show arrayTys arrVarProg = [intArr] from arrayTys₁, hel]
  have hd : (declaredNames arrVarProg).find? (programNames arrVarProg).contains = none := by
    simp only [declaredNames, ha, arrayProcs,
      show arrayTys arrVarProg = [intArr] from arrayTys₁]
    simp only [programNames, arrVarProg, List.map_nil, List.append_nil, List.flatMap_nil,
      List.map_cons, List.nil_append, apiTypes, apiFuncs, opaqueFunc, LFunc.mk, fieldConsts,
      fieldConstName, toString, closedFunc_name, closedName, programFields, List.cons_append,
      heapNewName, intArr,
      arrayTy, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      arrayTypesProc, arrayTypesName, List.contains_eq_mem, List.mem_cons, String.reduceEq,
      List.not_mem_nil, or_self, decide_false, not_false_eq_true, List.find?_cons_of_neg,
      List.find?_eq_none, or_false, decide_eq_true_eq, forall_eq_or_imp, forall_eq, and_true]
    decide
  have hr : (programNames arrVarProg ++ arrVarProg.procedures.flatMap procVarNames ++
      constraintVarNames arrVarProg).find? reservedName = none := by
    simp [programNames, procVarNames, constraintVarNames, arrVarProg, reservedName, heap_off,
      List.isPrefixOf, pfx, arrVarBody, oneBlock, Body.used, Body.declared, IRCmd.declared,
      IRCmd.exprs, IRCmd.updated, HasFvars.getFvars, heapVar, readHeapVar, Core.CoreIdent.mkOld,
      Core.CoreIdent.oldStr]
  have he : erasureStable arrVarProg = true := by
    simp only [erasureStable, hel, List.all_cons, List.all_nil, Bool.and_true]
    simp [LMonoTy.int, eraseMono, eraseRefs, eraseRefsList, constrainedValueTy, arrayValueTy,
      constrainedBase, arrayElem?, isRefName, UnorderedProgram.findComposite?, arrVarProg, refTy,
      tagTy, fieldMonoTy, LMonoTy.bool]
  have ht (Γ : UnorderedProgram) (h₁ : Γ.constrained = []) (h₂ : Γ.composites = []) :
      eraseMono Γ intArr = compositeTy := by
    simp [eraseMono, eraseRefs, constrainedValueTy, arrayValueTy, constrainedBase, isRefName,
      UnorderedProgram.findComposite?, arrayElem?, intArr, arrayTy, compositeTy, eraseRefsList, h₁,
      h₂]
  have hc (Γ : UnorderedProgram) : isCompositeTy Γ (.forAll [] intArr) = true := by
    simp [isCompositeTy, conTyName?, isCompositeName, isArrayName, intArr, arrayTy, mangledName,
      mangledNames]
  unfold run
  dsimp only
  have hnc : elemsNoComposite arrVarProg = true := by
    simp only [elemsNoComposite, hel]; decide
  rw [hd, hr, he]
  simp only [inputError?, hnc, show elemWritesTyped arrVarProg = true by decide +kernel]
  simp (config := { decide := true }) [refVarsTyped, namesTyped, callsTyped,
    lowerBody, entryRefInputs, refParams, isRefTy, eraseTy, ht, hc, arrVarProg, arrVarBody,
    oneBlock, refLocals, bodyRefVars, declTyOf, declAgrees, declAnn, argTyped, callTyped, badInit?,
    refTyped, heapCmdTyped, newInitsOff, canonInits, newCanon, lowerCmd, nondetAssume, temps,
    compositeTy, refTy]

/-- The heap the runs of `arrVarProg` start from: nothing is allocated. -/
private noncomputable def env₁ : Imperative.Env Core.Expression :=
  ⟨fun x => if x = entryHeapVar then some (sv heapTy heap₀) else none, fac⟩

/-- `CortexInitEnvWF` holds for `main` of `arrVarProg` in the model with arrays. -/
private theorem initEnvWF_arrVar (params : Core.Logic.InitEnvWFParams) :
    CortexInitEnvWF Γ₁ params arrVarFrame env₁ where
  toWellFormedSemanticEval := Core.coreEvaluator_WellFormedSemanticEval fac
    (get_funcs funcs_nodup (g := (boolNotFunc (T := Core.CoreLParams)).func) (by simp [funcs]))
  storeWellDefined x v h := by
    simp only [env₁] at h
    split at h
    · cases h
      rfl
    · cases h
  refTag := refTag (by decide) rfl
  heapApi := heapApi (by rw [heapApiNames]; decide) rfl fun t ht => by
    rw [elemTys₁, List.mem_singleton] at ht; exact ht
  procsWF p hp b hb := by
    simp only [arrVarProg, Program.ctx, List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    cases hb
    exact ⟨.nil, .nil, rfl⟩
  entryHandlers := rfl
  entryReadsDefined x hx hnd := by
    simp_all [arrVarFrame, arrVarBody, oneBlock, Body.used, IRCmd.exprs, IRCmd.updated,
      HasFvars.getFvars]
  entryDeclaredUndefined x hx := by
    simp only [env₁]
    split
    · simp_all [arrVarFrame, arrVarBody, oneBlock, Body.declared, IRCmd.declared, entryHeapVar]
    · rfl
  globalsTyped xt hx := by simp [arrVarProg, Program.ctx] at hx
  paramsTyped p hp xt hx := by
    cases hp
    simp at hx
  inputsBound xt hx := by simp [show (arrVarFrame.procOf Γ₁).inputs = [] from rfl] at hx
  entryHeap := ⟨sv heapTy heap₀, by simp [env₁], ⟨rfl, rfl⟩, fun o ho ha => by
    obtain ⟨y, rfl⟩ := ofTy ho
    have hy := bool_inj ((allocated_eval heap₀ y).symm.trans ha)
    rcases y with _ | ⟨a, g, n⟩
    · cases hy
    · obtain ⟨h0, h1, -⟩ := of_decide_eq_true hy
      have h1' : a < 0 := h1
      exact absurd h1' (by omega)⟩
  entryRefsBound p _ hin x hx := by
    simp only [arrVarFrame, List.map_eq_nil_iff] at hin
    simp [refInputs, hin] at hx
  reservedFresh n hn h := by
    simp [env₁, hn] at h

/-- The runs of `main` of `arrVarProg` start with safe references: the store binds only the heap,
and every element is an integer. -/
private theorem safeStart_arrVar : SafeStart (.unordered arrVarProg) arrVarFrame env₁ where
  storeSafe x v hx h := by simp [env₁, hx] at h
  heapClosed := by
    refine ⟨fun r d hd => ?_, fun t ht o i w _ _ hr => ?_⟩
    · have hm := findField?_mem hd
      cases hm
    · rw [elemTys₁, List.mem_singleton] at ht
      subst ht
      exact safeRef_of_isOfTy (elemRead_typed hr) (by decide) (by decide) (by decide)

/-- **The premises of `heapExplicit_overapproximates` hold together on a program with an array
type**: `HeapExplicit` accepts `arrVarProg`, which declares `a : int[]`, its output declares
`Array$length` and `Array$elems$…` of the elements at `int`, the entry lowers and satisfies
`EntryPre`, the initial environments are related by `heapRinSafe`, and `CortexInitEnvWF` holds in
the model with arrays.
The theorem then gives the output's `CortexInitEnvWF` too. -/
theorem heapExplicit_arrays_nonvacuous (params : Core.Logic.InitEnvWFParams)
    (hheap : ∀ p ∈ params.prefixIdents, ¬ p.toList.isPrefixOf HeapExplicit.heapVar.toList) :
    ∃ Γ' st' ρ₀', HeapExplicit.run arrVarProg = .ok Γ' ∧
      (lengthName ∈ Γ'.functions.map (·.name.name) ∧
        elemsName .int ∈ Γ'.functions.map (·.name.name)) ∧
      HeapExplicit.lowerEntry arrVarProg arrVarEntry = some st' ∧
      HeapExplicit.EntryPre arrVarProg arrVarEntry ∧ HeapExplicit.heapRinSafe arrVarProg env₁ ρ₀' ∧
      (EventLang.cortex (.unordered arrVarProg)).initEnvWF (params.extend [HeapExplicit.pfx])
        arrVarEntry env₁ ∧
      (EventLang.cortex (.unordered Γ')).initEnvWF params st' ρ₀' := by
  obtain ⟨Γ', hrun⟩ : ∃ Γ', HeapExplicit.run arrVarProg = .ok Γ' := by
    have hok := heapExplicit_ok
    revert hok
    cases HeapExplicit.run arrVarProg with
    | ok Γ' => exact fun _ => ⟨Γ', rfl⟩
    | error e => exact nofun
  obtain ⟨st', hlow⟩ : ∃ st', HeapExplicit.lowerEntry arrVarProg arrVarEntry = some st' := by
    have hp : HeapExplicit.frameProc arrVarProg arrVarFrame = arrVarProg.procedures.head? := by
      simp [HeapExplicit.frameProc, UnorderedProgram.findProcedure?, arrVarProg, arrVarFrame]
    apply Option.isSome_iff_exists.1
    simp only [HeapExplicit.lowerEntry, arrVarEntry, Option.isSome_map, HeapExplicit.lowerFrame,
      HeapExplicit.frameRefInputs, HeapExplicit.frameRefParams,
      hp]
    decide +kernel
  have hfr : HeapExplicit.EntryPre arrVarProg arrVarEntry := by
    refine ⟨⟨?_, by simp [arrVarEntry]⟩, _, rfl, rfl⟩
    simp [HeapExplicit.FrameFresh, arrVarEntry, arrVarFrame, arrVarBody, oneBlock, Body.used,
      Body.declared, IRCmd.declared,
      IRCmd.exprs, IRCmd.updated, HasFvars.getFvars, HeapExplicit.pfx, heap_off, List.isPrefixOf]
  have hρ : HeapExplicit.heapRinSafe arrVarProg env₁
      ⟨env₁.store.update (HeapExplicit.ident HeapExplicit.heapVar) (entryHeap fac env₁.store),
        fac⟩ :=
    ⟨⟨rfl, rfl⟩, safeStart_arrVar.storeSafe, safeStart_arrVar.heapClosed⟩
  have hwf := initEnvWF_arrVar (params.extend [HeapExplicit.pfx])
  obtain ⟨-, -, -, hwf'⟩ := HeapExplicit.heapExplicit_overapproximates hrun params hheap
    arrVarEntry st' hlow hfr env₁ _ hρ hwf
  obtain ⟨procs, -, rfl⟩ := HeapExplicit.run_ok hrun
  refine ⟨_, st', _, hrun, ?_, hlow, hfr, hρ, hwf, hwf'⟩
  simp [HeapExplicit.arrayFuncs, show arrayTys arrVarProg = [intArr] from arrayTys₁,
    show elemTys arrVarProg = [.int] from elemTys₁,
    HeapExplicit.opaqueFunc, LFunc.mk]

end Cortex.Sem.ArrayModelExamples
