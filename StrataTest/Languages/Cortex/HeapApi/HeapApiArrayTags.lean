/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Cortex.Pipeline
meta import Strata.Languages.Core

/-! # The tags of array types on the route over the heap API

On the route over the heap API every array type keeps the element type it has in the source
(`LowerCompositesRef.keepArrays`), and its tag is named after it (`Sem.arrayTagName`), as the
relation names the tag of a new array. Array types that differ only in a class, such as
`Array<NullableRef<A>>` and `Array<NullableRef<B>>`, or only in their `$Any…` names, such as
`Array<NullableRef<$AnyFoo>>` and `Array<NullableRef<$AnyBar>>`, have distinct tags in one
program, and a type test tells their arrays apart. So do `Array<NullableRef<P$B>>` of a class
`P$B` and `Array<NullableRef<P<B>>>` of a datatype `P`, whose constrained types have distinct
names (`mangle`, `Sem.mangle_array_inj`).
-/

namespace Cortex.HeapApiArrayTagsTest

open Lambda

/-- The type `NullableRef<c>`. -/
private meta def nr (c : String) : LMonoTy := .tcons "NullableRef" [.tcons c []]

/-- The type `Array<t>`. -/
private meta def arr (t : LMonoTy) : LMonoTy := .tcons "Array" [t]

/-- `datatype NullableRef<T> { Null(), NonNull(value: T) }`. -/
private meta def nullableDt : LDatatype Unit :=
  { name := "NullableRef", typeArgs := ["T"],
    constrs := [{ name := ⟨"Null", ()⟩, args := [] },
                { name := ⟨"NonNull", ()⟩, args := [(⟨"value", ()⟩, .ftvar "T")] }],
    constrs_ne := by simp }

/-- `!e`. -/
private meta def notE (e : Expr) : Expr :=
  mkApp (LocExpr.ofCore (Lambda.boolNotFunc (T := Core.CoreLParams)).opExpr) [e]

/-- Two unrelated classes `A` and `B`, and a procedure `main` that allocates one array of each
element type of `elems`, `x0 := new e₀[1]; x1 := new e₁[1]; …`, and then, for each array `xi` and
each element type `ej`, tests `bij := xi instanceof Array<ej>` and asserts `bij` when `i = j` and
`!bij` otherwise, labelled `isArr_i_j` and `notArr_i_j`. With `wrong`, the first assertion of a
test with `i ≠ j` is `bij` instead, which fails in the source. The program also declares the
datatypes `dts` and the classes `classes`. -/
private meta def progOf (elems : List LMonoTy) (wrong : Bool := false)
    (dts : List (LDatatype Unit) := []) (classes : List String := []) : UnorderedProgram where
  datatypes := nullableDt :: dts
  composites := (["A", "B"] ++ classes).map fun c => { name := c, extending := [], fields := [] }
  procedures := [{
    name := "main"
    inputs := []
    outputs := []
    throws := none
    body := some {
      cfg := { entry := "b0", blocks := [("b0", {
        cmds :=
          (elems.zipIdx.flatMap fun (e, i) =>
            [.cmd (.init ⟨s!"x{i}", ()⟩ (.forAll [] (arr e)) .nondet .empty),
             .newArray ⟨s!"x{i}", ()⟩ (.forAll [] e) (.intConst Core.coreLoc 1) .empty]) ++
          (elems.zipIdx.flatMap fun (_, i) => elems.zipIdx.flatMap fun (f, j) =>
            let b := s!"b{i}{j}"
            let flip := wrong && i == 0 && j == 1
            [.cmd (.init ⟨b, ()⟩ (.forAll [] .bool) .nondet .empty),
             .instanceOf ⟨b, ()⟩ (mkFvar s!"x{i}") (.forAll [] (arr f)) .empty,
             .cmd (if i == j || flip then .assert s!"isArr_{i}_{j}" (mkFvar b) .empty
               else .assert s!"notArr_{i}_{j}" (notE (mkFvar b)) .empty)])
        transfer := .finish .empty })] }
      handlers := [] } }]

/-- The Core program of the route over the heap API, without the notes of its conversion to
concrete syntax, or its refusal. -/
private meta def core (p : UnorderedProgram) : String :=
  match toCoreProgramHeapApi p with
  | .ok c => ((toString (Std.format c)).splitOn "\n\n-- Errors encountered").headD ""
  | .error e => e

/-- The lines of the Core program of `p` that name an array tag. -/
private meta def tagLines (p : UnorderedProgram) : IO Unit :=
  for l in (core p).splitOn "\n" do
    if ((l : String).splitOn "Array$Tag").length > 1 then IO.println l

/-- The outcome of each obligation of the Core program of `p` on the route over the heap API that
is not about the heap API's own postconditions or the length of an array, verified by symbolic
execution with the route's options, or its refusal. -/
private meta def verify (p : UnorderedProgram) : IO Unit := do
  match toCoreProgramHeapApi p with
  | .error e => IO.println e
  | .ok c =>
    let opts := heapApiVerifyOptions { Core.VerifyOptions.quiet with vcgen := .symexec .default }
    let rs ← EIO.toIO (fun e => IO.Error.userError (toString e)) (Strata.Core.verifyProgram c opts)
    for r in rs do
      if (r.obligation.label.splitOn "Arr_").length > 1 then
        IO.println s!"{r.obligation.label}: {r.formatOutcome}"

-- `Array<NullableRef<$AnyFoo>>` and `Array<NullableRef<$AnyBar>>` in one program: two tags, named
-- after the element types of the source.
/--
info: function |Array$Tag$c\\N\\u\\l\\l\\a\\b\\l\\e\\R\\e\\f.c\\$\\A\\n\\y\\F\\o\\o.))| () : Tag;
function |Array$Tag$c\\N\\u\\l\\l\\a\\b\\l\\e\\R\\e\\f.c\\$\\A\\n\\y\\B\\a\\r.))| () : Tag;
-/
#guard_msgs in
#eval do
  for l in (core (progOf [nr "$AnyFoo", nr "$AnyBar"])).splitOn "\n" do
    if (l : String).startsWith "function |Array$Tag" then IO.println l

-- Each array is an array of its own element type and of no other.
/--
info: isArr_0_0: ✅ pass
notArr_0_1: ✅ pass
notArr_1_0: ✅ pass
isArr_1_1: ✅ pass
-/
#guard_msgs in
#eval verify (progOf [nr "$AnyFoo", nr "$AnyBar"])

-- `a instanceof Array<NullableRef<$AnyBar>>` is false for an array of `NullableRef<$AnyFoo>`, so
-- its assertion is not proved; its negation, `notArr_0_1` above, is.
/--
info: isArr_0_0: ✅ pass
isArr_0_1: ❓ unknown
notArr_1_0: ✅ pass
isArr_1_1: ✅ pass
-/
#guard_msgs in
#eval verify (progOf [nr "$AnyFoo", nr "$AnyBar"] (wrong := true))

-- The same with `$AnyComposite`, the type of the thrown values, next to `$AnyFoo`.
/--
info: isArr_0_0: ✅ pass
isArr_0_1: ❓ unknown
notArr_1_0: ✅ pass
isArr_1_1: ✅ pass
-/
#guard_msgs in
#eval verify (progOf [nr "$AnyComposite", nr "$AnyFoo"] (wrong := true))

-- `Array<NullableRef<A>>` and `Array<NullableRef<B>>` of two classes: two tags.
/--
info: isArr_0_0: ✅ pass
notArr_0_1: ✅ pass
notArr_1_0: ✅ pass
isArr_1_1: ✅ pass
-/
#guard_msgs in
#eval verify (progOf [nr "A", nr "B"])

/--
info: isArr_0_0: ✅ pass
isArr_0_1: ❓ unknown
notArr_1_0: ✅ pass
isArr_1_1: ✅ pass
-/
#guard_msgs in
#eval verify (progOf [nr "A", nr "B"] (wrong := true))

-- The declaration of the tag of `Array<NullableRef<A>>`, the axioms that it is no class tag, the
-- new array and the type test.
/--
info: function |Array$Tag$c\\N\\u\\l\\l\\a\\b\\l\\e\\R\\e\\f.c\\A.))| () : Tag;
axiom [Ref.tag_axiom_1]: !(A$Tag == |Array$Tag$c\\N\\u\\l\\l\\a\\b\\l\\e\\R\\e\\f.c\\A.))|);
axiom [Ref.tag_axiom_2]: !(B$Tag == |Array$Tag$c\\N\\u\\l\\l\\a\\b\\l\\e\\R\\e\\f.c\\A.))|);
    call Heap.new(inout $heap, |Array$Tag$c\\N\\u\\l\\l\\a\\b\\l\\e\\R\\e\\f.c\\A.))|, out x0);
    b00 := !(x0 == |Ref.null|) && |Ref.tag|(x0) == |Array$Tag$c\\N\\u\\l\\l\\a\\b\\l\\e\\R\\e\\f.c\\A.))|;
-/
#guard_msgs in
#eval tagLines (progOf [nr "A"])

-- With the one array type `Array<NullableRef<$AnyFoo>>`, the type test holds.
/--
info: isArr_0_0: ✅ pass
-/
#guard_msgs in
#eval verify (progOf [nr "$AnyFoo"])

/-- `datatype P<T> { MkP(v: T) }`. -/
private meta def pDt : LDatatype Unit :=
  { name := "P", typeArgs := ["T"],
    constrs := [{ name := ⟨"MkP", ()⟩, args := [(⟨"v", ()⟩, .ftvar "T")] }],
    constrs_ne := by simp }

/-- `Array<NullableRef<P$B>>` of a class `P$B` and `Array<NullableRef<P<B>>>` of the datatype `P`
at the class `B`, once both named `Array$NullableRef$P$B`. -/
private meta def dollarAndApp (wrong : Bool := false) : UnorderedProgram :=
  progOf [nr "P$B", .tcons "NullableRef" [.tcons "P" [tcon "B"]]] wrong (dts := [pDt])
    (classes := ["P$B"])

-- The two array types have two constrained types: the one with the element type that is not
-- plain is named by its code (`mangle`).
/--
info: "[A, B, P$B, Array$$c\\A\\r\\r\\a\\y.c\\N\\u\\l\\l\\a\\b\\l\\e\\R\\e\\f.c\\P\\$\\B.))), Array$NullableRef$P$B]"
-/
#guard_msgs in
#eval match LowerCompositesRef.run dollarAndApp true with
  | .ok q => toString (q.constrained.map (ConstrainedDecl.name ·))
  | .error e => e

-- Each array is an array of its own element type and of no other.
/--
info: isArr_0_0: ✅ pass
notArr_0_1: ✅ pass
notArr_1_0: ✅ pass
isArr_1_1: ✅ pass
-/
#guard_msgs in
#eval verify dollarAndApp

/--
info: isArr_0_0: ✅ pass
isArr_0_1: ❓ unknown
notArr_1_0: ✅ pass
isArr_1_1: ✅ pass
-/
#guard_msgs in
#eval verify (dollarAndApp (wrong := true))

end Cortex.HeapApiArrayTagsTest
