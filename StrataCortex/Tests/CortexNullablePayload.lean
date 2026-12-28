/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
meta import StrataCortex.Implementation.Pipeline
meta import StrataCortex.Tests.Util.TestCortex
meta import StrataDDM.Util.Ion

/-! # Nullable references at a class: `NullableRef<C>`

The Java prelude's `NullableRef<T>` written at the statically known class of a reference. The
wire form is `Ty.app "NullableRef" [.named "C"]`. On every route to Core, `LowerCompositesRef`
reads `NullableRef<C>` as the free constrained type `NullableRef$C`: a value of the type is null
or holds an object of a subtype of `C`, assumed where the value enters a procedure (a parameter,
a call result, a field or element read) and never asserted. A reference to an array is written
`NullableRef<Array<e>>` (`Ty.app "NullableRef" [.array e]`) and read as `NullableRef$Array$…` the
same way. The interpreter gives a variable, field or element of the type the default `Null()`. -/

open Strata Cortex.Wire
open Cortex.TestCortex (at_ blk interpret entry)

namespace Cortex.NullablePayloadTest

meta def obj : String := "java.lang.Object"

/-- `NullableRef<c>`. -/
meta def nullable (c : String := obj) : Ty := .app "NullableRef" [.named c]

/-- `Animal`, `Dog` and `Cat`, with a `Holder` of a `NullableRef<Dog>` field, and the procedures
`procs`. -/
meta def program (procs : List Wire.Procedure) (constrained : List Constrained := []) : Wire.Program :=
  { composites := [{ name := obj, extending := [], fields := [] },
                   { name := "Animal", extending := [obj], fields := [] },
                   { name := "Dog", extending := ["Animal"], fields := [] },
                   { name := "Cat", extending := ["Animal"], fields := [] },
                   { name := "Holder", extending := [obj], fields := [{ name := "x", ty := nullable "Dog" }] }],
    constrained, preludes := ["java"], procedures := procs }

/-- `b := value!(d) instanceof c`, then the assertion `test` that `isNull(d) || b`. -/
meta def payloadIs (d : String) (c : String) (n : Nat) : List Cmd :=
  [.init "b" .bool none (at_ n),
   .instanceOf "b" (.op "NullableRef..value!" [.var d]) (.named c) (at_ n),
   .assert s!"payloadIs{c}" (.op "Bool.Or" [.op "isNull" [.var d], .var "b"]) none (at_ (n + 1))]

/-- A procedure `f` with the inputs `ins`, the outputs `outs` and the commands `cmds`. -/
meta def proc (name : String) (ins outs : List Param) (cmds : List Cmd) (n : Nat)
    (body : Bool := true) : Wire.Procedure :=
  { name, inputs := ins, outputs := outs, throws := none, requires := [], entry := false,
    source := at_ n,
    body := if body then some { entry := "b0", handlers := [], blocks := [blk "b0" cmds (.finish (at_ n))] }
      else none }

/-- The outcome of each obligation of `p` on the route over the heap API, the route of the Java
front end's verification. -/
meta def verify (p : Wire.Program) : IO Unit := do
  let m ← IO.ofExcept ((wireToCortex p).mapError (s!"invalid Cortex program: {·}"))
  let core ← IO.ofExcept ((toCoreProgramHeapApi m).mapError (s!"lowering failed: {·}"))
  let opts := heapApiVerifyOptions { Core.VerifyOptions.quiet with vcgen := .symexec .default }
  let rs ← EIO.toIO (fun e => IO.Error.userError (toString e)) (Core.verifyProgram core opts)
  for r in rs do IO.println s!"{r.obligation.label}: {r.formatOutcome}"

/-- The outcome of each obligation of `p` on the default route, whose heap is concrete in Cortex:
the route on which a false assertion gets a counterexample without fail. On the route over the
heap API the solver's search for a model of the heap's axioms may time out or answer unknown on
one, so the failing cases are stated on this route. -/
meta def verifyDefault (p : Wire.Program) : IO Unit := do
  let m ← IO.ofExcept ((wireToCortex p).mapError (s!"invalid Cortex program: {·}"))
  let core ← IO.ofExcept ((toCoreProgram m).mapError (s!"lowering failed: {·}"))
  let opts := { Core.VerifyOptions.quiet with vcgen := .symexec .default }
  let rs ← EIO.toIO (fun e => IO.Error.userError (toString e)) (Core.verifyProgram core opts)
  for r in rs do IO.println s!"{r.obligation.label}: {r.formatOutcome}"

/-- Whether `p` type-checks as Cortex and whether its Core program on the route over the heap API
type-checks. -/
meta def typeChecks (p : Wire.Program) : IO Unit := do
  match Cortex.typeCheckWire p with
  | .error e => IO.println e
  | .ok () => IO.println "Cortex type checking succeeded."
  match wireToCortex p >>= toCoreProgramHeapApi with
  | .error e => IO.println s!"lowering failed: {e}"
  | .ok core => match Cortex.typeCheckHeapApi core with
    | .ok _ => IO.println "Core type checking succeeded."
    | .error e => IO.println s!"Core type checking failed: {e}"

/-! ## The payload of a parameter, a field read and a call result is an object of its class -/

/-- `f(d : NullableRef<Dog>)` asserts that `d` is null or its payload is a `c`. -/
meta def paramProgram (c : String) : Wire.Program :=
  program [proc "f" [{ name := "d", ty := nullable "Dog" }] [] (payloadIs "d" c 10) 10]

/-- `f(h : Holder)` reads `h.x` and asserts that it is null or its payload is a `c`. -/
meta def fieldProgram (c : String) : Wire.Program :=
  program [proc "f" [{ name := "h", ty := .named "Holder" }] []
    ([.init "d" (nullable "Dog") none (at_ 20), .readField "d" (.var "h") "Holder" "x" (at_ 20)] ++
      payloadIs "d" c 21) 20]

/-- `g() returns (r : NullableRef<Dog>)` has no body; `f` calls it and asserts that the result is
null or its payload is a `c`. -/
meta def callProgram (c : String) : Wire.Program :=
  program [proc "g" [] [{ name := "r", ty := nullable "Dog" }] [] 30 (body := false),
    proc "f" [] [] ([.init "d" (nullable "Dog") none (at_ 31), .call ["d"] "g" [] (at_ 31)] ++
      payloadIs "d" c 32) 31]

/-- `f(a : Array<NullableRef<Dog>>)` reads `a[0]` and asserts that it is null or its payload is a
`c`. -/
meta def elemProgram (c : String) : Wire.Program :=
  program [proc "f" [{ name := "a", ty := .array (nullable "Dog") }] []
    ([.init "n" .int none (at_ 40), .arrayLength "n" (.var "a") (at_ 40),
      .assume "nonEmpty" (.op "Int.Lt" [.int 0, .var "n"]) (at_ 40),
      .init "d" (nullable "Dog") none (at_ 40), .readElem "d" (.var "a") (.int 0) (nullable "Dog") (at_ 40)] ++
      payloadIs "d" c 41) 40]

-- On the route over the heap API, the payload of each is a `Dog` and an `Animal`.
/--
info: payloadIsDog: ✅ pass
payloadIsAnimal: ✅ pass
payloadIsDog: ✅ pass
payloadIsDog: ✅ pass
index-out-of-range: ✅ pass
payloadIsDog: ✅ pass
-/
#guard_msgs in
#eval do
  verify (paramProgram "Dog"); verify (paramProgram "Animal")
  verify (fieldProgram "Dog"); verify (callProgram "Dog"); verify (elemProgram "Dog")

-- The payload is not known to be a `Cat`, a sibling class; the default route, which has no
-- arrays, knows the `Dog` too.
/--
info: payloadIsCat: ❌ fail
payloadIsCat: ❌ fail
payloadIsCat: ❌ fail
payloadIsDog: ✅ pass
-/
#guard_msgs in
#eval do
  verifyDefault (paramProgram "Cat"); verifyDefault (fieldProgram "Cat")
  verifyDefault (callProgram "Cat"); verifyDefault (paramProgram "Dog")

/-! ## The interpreter: `Null()` is the default of a local, a field and an element -/

meta def interpretProgram : Wire.Program :=
  program [{ entry "run" 50 [
    .init "x" (nullable "Dog") none (at_ 51),
    .assert "localDefault" (.op "isNull" [.var "x"]) none (at_ 52),
    .init "h" (.named "Holder") none (at_ 53), .new "h" "Holder" (at_ 53),
    .init "y" (nullable "Dog") none (at_ 54), .readField "y" (.var "h") "Holder" "x" (at_ 54),
    .assert "fieldDefault" (.op "isNull" [.var "y"]) none (at_ 55),
    .init "a" (.array (nullable "Dog")) none (at_ 56), .newArray "a" (nullable "Dog") (.int 1) (at_ 56),
    .init "z" (nullable "Dog") none (at_ 57), .readElem "z" (.var "a") (.int 0) (nullable "Dog") (at_ 57),
    .assert "elemDefault" (.op "isNull" [.var "z"]) none (at_ 58),
    .init "d" (.named "Dog") none (at_ 59), .new "d" "Dog" (at_ 59),
    .writeField (.var "h") "Holder" "x" (.op "NonNull" [.var "d"]) (at_ 60),
    .readField "y" (.var "h") "Holder" "x" (at_ 61),
    .assert "written" (.eq (.op "NullableRef..value!" [.var "y"]) (.var "d")) none (at_ 62),
    .writeElem (.var "a") (.int 0) (.var "y") (nullable "Dog") (at_ 63),
    .readElem "z" (.var "a") (.int 0) (nullable "Dog") (at_ 64),
    .assert "elemWritten" (.eq (.var "z") (.var "y")) none (at_ 65),
    .call [] "f" [.var "y"] (at_ 66),
    .assert "notNull" (.op "isNull" [.var "y"]) none (at_ 67)] with entry := true },
    proc "f" [{ name := "d", ty := nullable "Dog" }] [] (payloadIs "d" "Dog" 70) 70]

/--
info: 67: assertion does not hold
-/
#guard_msgs in
#eval interpret interpretProgram

/-! ## A constrained type over `NullableRef<Dog>`

`Dog!` is the constrained type `{n : NullableRef<Dog> | isNonNull(n)}` of a non-null `Dog`. A
parameter of the type is non-null and its payload is a `Dog`. A write of a `NullableRef<Dog>` into
a variable of the type checks the null test alone, since the payload's class is free. -/

meta def dogBang : Constrained :=
  { name := "Dog!", base := nullable "Dog", binder := "$n", constraint := .op "isNonNull" [.var "$n"],
    witness := none, summary := some "the reference is not null" }

/-- `f(p : Dog!)` asserts that `p` is not null and that its payload is a `Dog`, and, with
`cat`, that it is a `Cat`. -/
meta def nonNullParam (cat : Bool) : Wire.Program :=
  program (constrained := [dogBang]) [proc "f" [{ name := "p", ty := .named "Dog!" }] []
    ([.assert "nonNull" (.op "isNonNull" [.var "p"]) none (at_ 80)] ++ payloadIs "p" "Dog" 81 ++
     (if cat then
       [.init "b2" .bool none (at_ 83),
        .instanceOf "b2" (.op "NullableRef..value!" [.var "p"]) (.named "Cat") (at_ 83),
        .assert "payloadIsCat" (.var "b2") none (at_ 84)]
      else [])) 80]

/--
info: nonNull: ✅ pass
payloadIsDog: ✅ pass
nonNull: ✅ pass
payloadIsDog: ✅ pass
payloadIsCat: ❌ fail
-/
#guard_msgs in
#eval do verify (nonNullParam false); verifyDefault (nonNullParam true)

/-- `f(d : NullableRef<Dog>)` writes `d` into `q : Dog!`, after `assume isNonNull(d)` when
`assumed`. -/
meta def nonNullWrite (assumed : Bool) : Wire.Program :=
  program (constrained := [dogBang]) [proc "f" [{ name := "d", ty := nullable "Dog" }] []
    ((if assumed then [.assume "nonNull" (.op "isNonNull" [.var "d"]) (at_ 90)] else []) ++
     [.init "q" (.named "Dog!") none (at_ 91), .set "q" (some (.var "d")) (at_ 91)]) 90]

/--
info: constraint_Dog!_1: ❌ fail
constraint_Dog!_1: ✅ pass
-/
#guard_msgs in
#eval do verifyDefault (nonNullWrite false); verify (nonNullWrite true)

/-- The checks of the Core program of `p` on the route over the heap API: the label and the
condition of each `assert`. -/
meta def checks (p : Wire.Program) : IO Unit := do
  let m ← IO.ofExcept ((wireToCortex p).mapError (s!"invalid Cortex program: {·}"))
  let core ← IO.ofExcept ((toCoreProgramHeapApi m).mapError (s!"lowering failed: {·}"))
  for l in (toString (Std.format core)).splitOn "\n" do
    if (l.splitOn "constraint_Dog!").length > 1 then IO.println l.trimAscii

-- The write checks the null test alone.
/--
info: check [constraint_Dog!_1]: !(q == |Ref.null|);
-/
#guard_msgs in
#eval checks (nonNullWrite false)

/-! ## Assignments between payload types

The type checker erases every class to one type, so a `NullableRef<Dog>` is assigned to a
`NullableRef<java.lang.Object>` and back, passed for a `NullableRef<Animal>` or a
`NullableRef<Dog>` parameter, returned as a `NullableRef<Dog>` result and written to a
`NullableRef<Dog>` field. Nothing is checked: the constraint of each type is free, assumed of
the parameter in the callee, of the result in the caller and of the field at its reads. -/

meta def betweenPayloads : Wire.Program :=
  program [
    proc "takesAnimal" [{ name := "a", ty := nullable "Animal" }] [] [] 100,
    proc "takesDog" [{ name := "a", ty := nullable "Dog" }] [] [] 101,
    proc "returnsDog" [{ name := "s", ty := nullable }] [{ name := "r", ty := nullable "Dog" }]
      [.set "r" (some (.var "s")) (at_ 102)] 102,
    proc "f" [{ name := "d", ty := nullable "Dog" }, { name := "h", ty := .named "Holder" }] []
      [.init "s" nullable (some (.var "d")) (at_ 103),
       .call [] "takesAnimal" [.var "s"] (at_ 104),
       .call [] "takesDog" [.var "s"] (at_ 105),
       .init "r" (nullable "Dog") none (at_ 106), .call ["r"] "returnsDog" [.var "s"] (at_ 106),
       .writeField (.var "h") "Holder" "x" (.var "s") (at_ 107),
       .set "d" (some (.var "s")) (at_ 108)] 103]

/--
info: Cortex type checking succeeded.
Core type checking succeeded.
-/
#guard_msgs in
#eval typeChecks betweenPayloads

#guard_msgs in
#eval verify betweenPayloads

/-! ### An array payload

`NullableRef<Array<e>>`, a reference to an array, becomes the constrained type
`NullableRef$Array$…` the way `NullableRef<Dog>` becomes `NullableRef$Dog`, so the route over the
heap API accepts it (`CollapseNullable` sees only its base `NullableRef<$Composite>`); its payload
is constrained to carry the array type's tag. The assignments between it and
`NullableRef<java.lang.Object>` behave as between class payloads. -/

/-- `f(d : NullableRef<Array<e>>) returns (r : NullableRef<Array<e>>)`, for the element type `e`:
`d` is assigned to a `NullableRef<java.lang.Object>` slot `s`, `s` to the result `r`, a new array
to `s`, and `s` to `r` again; `r` is then asserted to be non-null. -/
meta def arrayPayload (e : Ty) : Wire.Program :=
  program [
    proc "f" [{ name := "d", ty := .app "NullableRef" [.array e] }]
      [{ name := "r", ty := .app "NullableRef" [.array e] }]
      [.init "s" nullable (some (.var "d")) (at_ 110),
       .set "r" (some (.var "s")) (at_ 111),
       .init "a" (.array e) none (at_ 112), .newArray "a" e (.int 1) (at_ 112),
       .set "s" (some (.op "NonNull" [.var "a"])) (at_ 113),
       .set "r" (some (.var "s")) (at_ 114),
       .assert "nonNull" (.op "isNonNull" [.var "r"]) none (at_ 115)] 110]

/--
info: Cortex type checking succeeded.
Core type checking succeeded.
-/
#guard_msgs in
#eval typeChecks (arrayPayload (.named "Dog"))

/--
info: Heap.new_freshFor: ✅ pass
Heap.new_mark: ✅ pass
negative-array-length: ✅ pass
nonNull: ✅ pass
-/
#guard_msgs in
#eval verify (arrayPayload (.named "Dog"))

/-! The element type may be a nullable reference, `Array<NullableRef<Dog>>`, or a primitive. -/

/--
info: Cortex type checking succeeded.
Core type checking succeeded.
-/
#guard_msgs in
#eval typeChecks (arrayPayload (nullable "Dog"))

/--
info: Heap.new_freshFor: ✅ pass
Heap.new_mark: ✅ pass
negative-array-length: ✅ pass
nonNull: ✅ pass
-/
#guard_msgs in
#eval verify (arrayPayload (nullable "Dog"))

/--
info: Cortex type checking succeeded.
Core type checking succeeded.
-/
#guard_msgs in
#eval typeChecks (arrayPayload (.named "int"))

/-- `run` makes an array `a`, whose `NullableRef<Array<Dog>>` `d` is `Null()` until `NonNull(a)` is
assigned to it, and gets it back from `pass`, through a `NullableRef<java.lang.Object>` slot. -/
meta def arrayPayloadRun : Wire.Program :=
  program [{ entry "run" 120 [
    .init "a" (.array (.named "Dog")) none (at_ 121), .newArray "a" (.named "Dog") (.int 1) (at_ 121),
    .init "d" (.app "NullableRef" [.array (.named "Dog")]) none (at_ 122),
    .assert "default" (.op "isNull" [.var "d"]) none (at_ 123),
    .set "d" (some (.op "NonNull" [.var "a"])) (at_ 124),
    .init "r" (.app "NullableRef" [.array (.named "Dog")]) none (at_ 125),
    .call ["r"] "pass" [.var "d"] (at_ 125),
    .assert "same" (.eq (.op "NullableRef..value!" [.var "r"]) (.var "a")) none (at_ 126),
    .assert "notNull" (.op "isNull" [.var "r"]) none (at_ 127)] with entry := true },
    proc "pass" [{ name := "d", ty := .app "NullableRef" [.array (.named "Dog")] }]
      [{ name := "r", ty := .app "NullableRef" [.array (.named "Dog")] }]
      [.init "s" nullable (some (.var "d")) (at_ 130), .set "r" (some (.var "s")) (at_ 131)] 130]

/--
info: 127: assertion does not hold
-/
#guard_msgs in
#eval interpret arrayPayloadRun

/-! ## The wire form -/

/-- The Ion encoding of a program with one procedure `f` whose input `d` has the type `ty`. -/
meta def paramIon (ty : Ion.Ion String) : Ion.Ion String :=
  let pos (n : Int) : Ion.Ion String := .struct #[("byteIdx", .int n)]
  .struct #[("composites", .list #[]), ("constrained", .list #[]),
    ("procedures", .list #[.struct #[
      ("name", .string "f"), ("inputs", .list #[.struct #[("name", .string "d"), ("ty", ty)]]),
      ("outputs", .list #[]), ("throws", .null),
      ("requires", .list #[]), ("body", .null), ("entry", .bool false),
      ("source", .struct #[("file", .struct #[("_0", .string "T.java")]),
        ("range", .struct #[("start", pos 0), ("stop", pos 1)])])]])]

/-- The type of the input of the program that `ion` encodes. -/
meta def paramTy (ion : Ion.Ion String) : IO Unit :=
  match readProgram (Ion.internAndSerialize [ion]) with
  | .error e => IO.println s!"error: {e}"
  | .ok p => IO.println s!"{repr (p.procedures.flatMap fun q => q.inputs.map (·.ty))}"

-- `NullableRef<Dog>` is the s-expression `(app "NullableRef" [(named "Dog")])`; the bare form
-- `(named "NullableRef")` still reads.
/--
info: [Cortex.Wire.Ty.app "NullableRef" [Cortex.Wire.Ty.named "Dog"]]
-/
#guard_msgs in
#eval paramTy (paramIon (.sexp #[.symbol "app", .string "NullableRef", .list #[.sexp #[.symbol "named", .string "Dog"]]]))

/--
info: [Cortex.Wire.Ty.array (Cortex.Wire.Ty.app "NullableRef" [Cortex.Wire.Ty.named "Dog"])]
-/
#guard_msgs in
#eval paramTy (paramIon (.sexp #[.symbol "array",
  .sexp #[.symbol "app", .string "NullableRef", .list #[.sexp #[.symbol "named", .string "Dog"]]]]))

/--
info: [Cortex.Wire.Ty.named "NullableRef"]
-/
#guard_msgs in
#eval paramTy (paramIon (.sexp #[.symbol "named", .string "NullableRef"]))

/-- The error of the Cortex program of `p`, or its datatypes. -/
meta def datatypesOf (p : Wire.Program) : IO Unit :=
  match p.toCortexWithPreludes with
  | .ok m => IO.println s!"{m.datatypes.map (·.name)}"
  | .error e => IO.println s!"error: {e}"

-- A type application must apply a generic datatype of a prelude to as many types as it takes.
/--
info: error: the type 'Dog' takes no type arguments: only a generic datatype of a prelude does
-/
#guard_msgs in
#eval datatypesOf (program [proc "f" [{ name := "d", ty := .app "Dog" [.int] }] [] [] 110])

/--
info: error: the type 'NullableRef' takes 1 type arguments, not 2
-/
#guard_msgs in
#eval datatypesOf (program [proc "f" [{ name := "d", ty := .app "NullableRef" [.int, .int] }] [] [] 111])

/-- info: [NullableRef] -/
#guard_msgs in
#eval datatypesOf (program [proc "f" [{ name := "d", ty := nullable "Dog" }] [] [] 112])

-- The bare `NullableRef` reads as `NullableRef<java.lang.Object>`: the types of the inputs of
-- the Cortex program.
meta def inputTys (p : Wire.Program) : IO Unit :=
  match p.toCortexWithPreludes with
  | .ok m => IO.println s!"{m.procedures.flatMap fun q => q.inputs.map fun (_, t) => toString (Std.format t)}"
  | .error e => IO.println s!"error: {e}"

/-- info: [(NullableRef java.lang.Object), (NullableRef Dog)] -/
#guard_msgs in
#eval inputTys (program [proc "f" [{ name := "d", ty := .named "NullableRef" }, { name := "e", ty := nullable "Dog" }] [] [] 113])

-- A program may not declare a type named like the constrained types of the lowering: every
-- route to Core refuses it. The interpreter does not lower the program and accepts the name.
/--
info: Cortex type checking succeeded.
lowering failed: LowerCompositesRef: the prefix `NullableRef$` is reserved for nullable reference types: the program declares the type 'NullableRef$Dog'
-/
#guard_msgs in
#eval typeChecks (program (constrained := [{ dogBang with name := "NullableRef$Dog" }])
  [proc "f" [{ name := "d", ty := .named "NullableRef$Dog" }] [] [] 114])

/-! ## Covariant results of an override

`Box$get` returns a `NullableRef<java.lang.Object>` and its override `IntBox$get` a
`NullableRef<Integer>`, as Java's covariant return types erase. The nullable types are no
constrained types when the overrides are compared (`dispatchMismatches`, rule R6), so the
override is accepted. Over the constrained non-null types `Object!` and `Integer!`, the
constrained result types differ and the override is refused. -/

/-- `Box$get(this : Box) returns (r : rBase)` and `IntBox$get(this : IntBox) returns (r : rSub)`,
each returning a `Null()`, and `main`, which calls `get` on a new `IntBox` into an `r : rBase`. -/
meta def covariantGet (rBase rSub : Ty) (constrained : List Constrained := []) : Wire.Program :=
  let impl (c : String) (r : Ty) (n : Nat) : Wire.Procedure :=
    proc s!"{c}$get" [{ name := "this", ty := .named c }] [{ name := "r", ty := r }]
      [.set "r" (some (.op "Null" [])) (at_ n)] n
  { composites := [{ name := obj, extending := [], fields := [] },
                   { name := "Integer", extending := [obj], fields := [] },
                   { name := "Box", extending := [obj], fields := [] },
                   { name := "IntBox", extending := ["Box"], fields := [] }],
    constrained, preludes := ["java"],
    procedures := [impl "Box" rBase 120, impl "IntBox" rSub 121,
      { entry "main" 122 [.init "o" (.named "Box") none (at_ 123), .new "o" "IntBox" (at_ 123),
        .init "r" rBase none (at_ 124), .virtualCall ["r"] "Box" "get" [.var "o"] (at_ 124)]
        with entry := true }] }

/-- The constrained type `name`, a non-null `NullableRef<c>`. -/
meta def nonNull (name c : String) : Constrained :=
  { dogBang with name, base := nullable c }

/--
info: Cortex type checking succeeded.
Core type checking succeeded.
Heap.new_freshFor: ✅ pass
Heap.new_mark: ✅ pass
-/
#guard_msgs in
#eval do
  typeChecks (covariantGet nullable (nullable "Integer"))
  verify (covariantGet nullable (nullable "Integer"))

-- The interpreter does not compare the overrides; every route to Core does.
/--
info: Cortex type checking succeeded.
lowering failed: ReservedNames: the override 'IntBox$get' of 'Box$get' differs from the method in the constrained types of its parameters or in its 'throws' clause
-/
#guard_msgs in
#eval typeChecks (covariantGet (.named "Object!") (.named "Integer!")
  (constrained := [nonNull "Object!" obj, nonNull "Integer!" "Integer"]))

end Cortex.NullablePayloadTest
