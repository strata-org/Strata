/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import StrataTest.Languages.Cortex.CleanupHelpers

/-!
# The composite lowering split in two

`LowerCompositesRef` followed by `ConcretizeRef` gives the same program as
`LowerComposites.run`: the same constrained types, datatypes, opaque types,
functions, globals and procedures, but for the constrained types of the array types that only
`LowerCompositesRef` declares, on programs with classes, inheritance, arrays
of values and of references, covariant arrays, array parents, `$Any…` types and
type tests.
-/

namespace Cortex.CompositesSplitTest

open Imperative Lambda Strata Cortex Cortex.CleanupHelpers

/-- Everything `LowerComposites` can change in a program, printed. When `includeTypes` is
true, expressions use `repr` so operator annotations take part in the comparison. -/
meta def fingerprint (p : UnorderedProgram) (includeTypes := false) : String :=
  let showExpr (e : Expr) : String :=
    if includeTypes then toString (repr e) else toString (Std.format e)
  let showConstrained (c : ConstrainedDecl) : String :=
    s!"{c.name} : {repr c.base} | {c.binder.name} | {showExpr c.constraint} | {c.free} | \
      {(c.witness.map showExpr).getD "-"}"
  let showRhs : ExprOrNondet CortexExpression → String
    | .det e => toString (repr e)
    | .nondet => "*"
  let showInit : Cmd CortexExpression → String
    | .init x ty e _ => s!"{x.name} : {repr ty} := {showRhs e}"
    | .set x e _ => s!"{x.identOf.name} := {showRhs e}"
    | .assert _ e _ | .check _ e _ | .assume _ e _ | .cover _ e _ => toString (repr e)
  "\n".intercalate <|
    p.constrained.map showConstrained ++
    [toString (repr p.datatypes), toString (repr p.opaqueTypes),
     toString (p.functions.map (·.name.name)),
     toString (p.globals.map fun (x, t) => s!"{x.name} : {repr t}"),
     toString (p.composites.map (·.name)), showProgram p,
     toString (p.globalInit.map showInit)] ++
    p.procedures.map fun pr =>
      s!"{pr.name}: {repr (pr.requires.map (·.cond))} | {repr (pr.ensures.map (·.cond))}"

/-- `ok` when the two lowerings agree on `p`, and the first difference otherwise. The constrained
types of the array types (`Sem.isArrayName`), which only `LowerCompositesRef` declares, are left
out of the comparison. -/
meta def compareSplit (p : Except String UnorderedProgram) : String :=
  match p with
  | .error e => s!"no program: {e}"
  | .ok p =>
    match LowerComposites.run p, LowerCompositesRef.run p >>= ConcretizeRef.run with
    | .ok a, .ok b =>
      let b := { b with constrained := b.constrained.filter (!Sem.isArrayName ·.name) }
      if fingerprint a true == fingerprint b true then "ok"
      else s!"differ:\n{fingerprint a true}\n---\n{fingerprint b true}"
    | .error e, _ => s!"old fails: {e}"
    | _, .error e => s!"new fails: {e}"

/-- A program over `Exn` and `Box` that allocates, reads and writes a field, tests types, and
uses arrays of `int` and of `Box`. -/
meta def wireProgram : Except String UnorderedProgram :=
  program
    [proc "main" [("b", .named "Box"), ("xs", ints), ("bs", boxes)] [("r", int)]
      [blk "b0"
        [.init "o" (.named "Box") none (at_ 1), .new "o" "Box" (at_ 2),
         .writeField (v "o") "Box" "val" (.int 1) (at_ 3),
         .readField "r" (v "o") "Box" "val" (at_ 4),
         .init "t" .bool none (at_ 5), .instanceOf "t" (v "b") (.named "Exn") (at_ 6),
         .instanceOf "t" (v "bs") ints (at_ 7)]
        (.finish (at_ 8))] (entry := true)]

/-- `B` and `C` extend `A`; covariant arrays whose parent is `A`; a `$AnyObject` parameter
and arrays of `B`, of `$AnyObject` and of `int`. -/
meta def handBuilt : UnorderedProgram :=
  let any := tcon "$AnyObject"
  let arr (t : Lambda.LMonoTy) : Lambda.LMonoTy := .tcons "Array" [t]
  let param (x : String) (t : Lambda.LMonoTy) : Core.Expression.Ident × LTy := (⟨x, ()⟩, mono t)
  let body : Body :=
    { cfg := { entry := "b0", blocks := [("b0",
        { cmds := [.instanceOf ⟨"t", ()⟩ (mkFvar "x") (mono (tcon "A")) .empty],
          transfer := .finish .empty })] },
      handlers := [] }
  let m : Procedure :=
    { name := "m", throws := none, body := some body, outputs := [],
      inputs := [param "x" any, param "y" (arr (tcon "B")), param "z" (arr any),
        param "w" (arr .int)] }
  { composites :=
      [{ name := "A", extending := [], fields := [{ name := "f", ty := mono any }] },
       { name := "B", extending := ["A"], fields := [] },
       { name := "C", extending := ["A"], fields := [{ name := "g", ty := mono .int }] }],
    covariantArrays := true, arrayParents := ["A"], procedures := [m] }

/-- `handBuilt` with a global `g : $AnyObject`, initialized without a value, and a
precondition and a postcondition over the typed variable `x : $AnyObject`. -/
meta def withContracts : UnorderedProgram :=
  let any := tcon "$AnyObject"
  let x : Expr := .read Core.coreLoc (.var ⟨"x", ()⟩) (some any)
  let cond : Expr := .eq Core.coreLoc x x
  { handBuilt with
    globals := [(⟨"g", ()⟩, mono any)]
    globalInit := [.init ⟨"g", ()⟩ (mono any) .nondet .empty]
    procedures := handBuilt.procedures.map fun pr =>
      { pr with requires := [{ cond }], ensures := [{ label := "e", cond }] } }

/-- A program without classes or arrays. -/
meta def noClasses : UnorderedProgram :=
  { composites := [],
    procedures := [{ name := "m", inputs := [], outputs := [], throws := none, body := none }] }

/-- info: ok -/
#guard_msgs in
#eval IO.println (compareSplit wireProgram)

/-- info: ok -/
#guard_msgs in
#eval IO.println (compareSplit (.ok handBuilt))

/-- info: ok -/
#guard_msgs in
#eval IO.println (compareSplit (.ok withContracts))

/-- info: ok -/
#guard_msgs in
#eval IO.println (compareSplit (.ok noClasses))

/-- `handBuilt` with arrays of `$Composite` and of `$AnyObject`. -/
meta def sameConcreteArrays : UnorderedProgram :=
  let arr (t : Lambda.LMonoTy) : Lambda.LMonoTy := .tcons "Array" [t]
  { handBuilt with procedures := handBuilt.procedures.map fun pr =>
    { pr with inputs := [(⟨"x", ()⟩, mono (arr (tcon "$Composite"))),
      (⟨"y", ()⟩, mono (arr (tcon "$AnyObject")))] } }

-- `$Composite` is a name of the concrete representation of references, so the split refuses
-- the program rather than give two array types one concrete type.
/--
info: new fails: the program uses '$Composite', a name of the internal reference vocabulary
-/
#guard_msgs in
#eval IO.println (compareSplit (.ok sameConcreteArrays))

/-! The intermediate program states the class constraints over the internal `$Composite`. -/

/--
info: A : Lambda.LTy.forAll [] (Lambda.LMonoTy.tcons "$Composite" []) | $composite | $Composite.tag($composite) == $Tag.A || $Composite.tag($composite) == $Tag.B || $Composite.tag($composite) == $Tag.C || $Composite.tag($composite) == $Tag.Array$B || $Composite.tag($composite) == |$Tag.Array$$c\\A\\r\\r\\a\\y.c\\$\\C\\o\\m\\p\\o\\s\\i\\t\\e.))| || $Composite.tag($composite) == $Tag.Array$int | true | -
-/
#guard_msgs (whitespace := lax) in
#eval match LowerCompositesRef.run handBuilt with
  | .ok p => IO.println ((fingerprint p).splitOn "\n").head!
  | .error e => IO.println e

-- No pass of the concrete route declares or uses a reference: after `LowerCompositesRef` and
-- after `ConcretizeRef`, no name is `$Ref`, `$Null` or starts with `$Ref.`.
/-- info: ok -/
#guard_msgs in
#eval IO.println <|
  let refName (n : String) : Bool := n == "$Ref" || n == "$Null" || n.startsWith "$Ref."
  let names (p : UnorderedProgram) : List String :=
    ProgramNames.declared p ++ ProgramNames.used p
  match LowerCompositesRef.run handBuilt with
  | .error e => e
  | .ok p => match ConcretizeRef.run p with
    | .error e => e
    | .ok q => match (names p ++ names q).find? refName with
      | some n => s!"the program names '{n}'"
      | none => "ok"

/-! The pass refuses a program that declares a name of the internal reference vocabulary. -/

/-- The error of `LowerCompositesRef` on `p`, or `ok`. -/
meta def refResult (p : UnorderedProgram) : String :=
  match LowerCompositesRef.run p with
  | .ok _ => "ok"
  | .error e => e

/-- A program with one class `c`. -/
meta def oneClass (c : String) : UnorderedProgram :=
  { composites := [{ name := c, extending := [], fields := [] }], procedures := [] }

/--
info: "the program declares '$Ref', a name of the internal reference vocabulary"
-/
#guard_msgs in
#eval refResult (oneClass "$Ref")

/--
info: "the program declares '$Tag.A', a name of the internal reference vocabulary"
-/
#guard_msgs in
#eval refResult { oneClass "A" with
  functions := [LowerCompositesRef.opaqueFunc "$Tag.A" [] .int] }

/--
info: "the program declares '$Composite.tag', a name of the internal reference vocabulary"
-/
#guard_msgs in
#eval refResult { oneClass "A" with
  functions := [LowerCompositesRef.opaqueFunc "$Composite.tag" [] .int] }

/--
info: "the program declares '$TypeTag', a name of the internal reference vocabulary"
-/
#guard_msgs in
#eval refResult (oneClass "$TypeTag")

/--
info: "the program declares '$MkComposite', a name of the internal reference vocabulary"
-/
#guard_msgs in
#eval refResult { oneClass "A" with
  functions := [LowerCompositesRef.opaqueFunc "$MkComposite" [] .int] }

/--
info: "the program uses '$Composite..typeTag!', a name of the internal reference vocabulary"
-/
#guard_msgs in
#eval refResult { noClasses with
  globalInit := [.assert "a" (mkCall "$Composite..typeTag!" [mkOp "c"]) .empty] }

/-- info: "ok" -/
#guard_msgs in
#eval refResult (oneClass "Ref")

/--
info: "the program declares 'A$TypeTag', a name of the internal reference vocabulary"
-/
#guard_msgs in
#eval refResult { oneClass "A" with
  functions := [LowerCompositesRef.opaqueFunc "A$TypeTag" [] .int] }

/--
info: "the program uses '$MkTypeTag', a name of the internal reference vocabulary"
-/
#guard_msgs in
#eval refResult { noClasses with globalInit := [.assert "a" (mkOp "$MkTypeTag") .empty] }

/-- info: "ok" -/
#guard_msgs in
#eval refResult (oneClass "Composite")

/-- info: "ok" -/
#guard_msgs in
#eval refResult (oneClass "TypeTag")

-- A name ending in `$TypeTag` is refused only when it is the constructor name of a class of the
-- program: a class `Outer$TypeTag` without a class `Outer` is accepted.
/-- info: "ok" -/
#guard_msgs in
#eval refResult (oneClass "Outer$TypeTag")

-- A constructor of `$TypeTag` clashes only with an operator: a class `Outer$TypeTag` next to a
-- class `Outer`, and a procedure `C$TypeTag` (an instance method `TypeTag` of a class `C`), are
-- accepted.
/-- info: "ok" -/
#guard_msgs in
#eval refResult { oneClass "Outer" with
  composites := [{ name := "Outer", extending := [], fields := [] },
    { name := "Outer$TypeTag", extending := [], fields := [] }] }

/-- info: "ok" -/
#guard_msgs in
#eval refResult { oneClass "C" with procedures := noClasses.procedures.map ({ · with
  name := "C$TypeTag" }) }

/-- An assertion that `$Null` is `$Null`. -/
meta def nullAssert : Cmd CortexExpression :=
  .assert "a" (.eq Core.coreLoc (mkOp "$Null") (mkOp "$Null")) .empty

-- A program that uses `$Ref` as a type, or `$Null` as an operator, without declaring them is
-- refused too.
/--
info: "the program uses '$Ref', a name of the internal reference vocabulary"
-/
#guard_msgs in
#eval refResult { noClasses with globals := [(⟨"g", ()⟩, .forAll [] (.tcons "$Ref" []))] }

/--
info: "the program uses '$Null', a name of the internal reference vocabulary"
-/
#guard_msgs in
#eval refResult { noClasses with globalInit := [nullAssert] }

/-- A constrained type over `int` whose witness is `$Null`. -/
meta def nullWitness : ConstrainedDecl :=
  { name := "N", base := mono .int, binder := ⟨"v", ()⟩,
    constraint := .boolConst Core.coreLoc true, witness := some (mkOp "$Null") }

-- A use of `$Null` in a constrained type's witness is refused.
/--
info: "the program uses '$Null', a name of the internal reference vocabulary"
-/
#guard_msgs in
#eval refResult { noClasses with constrained := [nullWitness] }

/-! `ConcretizeRef` rewrites the tag vocabulary in postconditions too. -/

/-- The postconditions of `ConcretizeRef` on the intermediate program of `handBuilt`, whose
procedure gets the postcondition `cond`. -/
meta def concretePosts (cond : Expr) : String :=
  match LowerCompositesRef.run handBuilt with
  | .error e => e
  | .ok p =>
    let post : Postcondition := { label := "e", cond }
    match ConcretizeRef.run { p with procedures := p.procedures.map fun pr => { pr with ensures := [post] } } with
    | .error e => e
    | .ok q => toString (q.procedures.flatMap fun pr => pr.ensures.map fun e => toString (Std.format e.cond))

/-- info: [$Composite..typeTag!(x) == B$TypeTag] -/
#guard_msgs in
#eval IO.println
  (concretePosts (.eq Core.coreLoc (mkCall "$Composite.tag" [mkFvar "x"]) (mkOp "$Tag.B")))

-- A class constraint over `$Composite` has no null case, so the program passes the check.
/--
info: ok
-/
#guard_msgs in
#eval IO.println <| match LowerCompositesRef.run handBuilt with
  | .error e => e
  | .ok p =>
    let p := { p with constrained := p.constrained.map fun (c : ConstrainedDecl) =>
      if c.name == "A" then { c with constraint := .boolConst Core.coreLoc true } else c }
    match ConcretizeRef.run p with
    | .error e => e
    | .ok _ => "ok"

-- A class and a constrained type of the same name are refused by the wire format with a name
-- clash: the composite lowering turns the class `Box` into a constrained type `Box`.
/-- info: the constrained type 'Box' has the name of a composite -/
#guard_msgs in
#eval IO.println <| match program
    [proc "main" [("b", .named "Box")] [] [blk "b0" [] (.finish (at_ 1))] (entry := true)]
    [{ name := "Box", base := .int, binder := "v", constraint := .bool true, witness := none }] with
  | .error e => e
  | .ok _ => "ok"

end Cortex.CompositesSplitTest
