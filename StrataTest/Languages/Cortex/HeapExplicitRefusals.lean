/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Cortex.HeapExplicit
meta import Strata.Languages.Cortex.ExposeRef
meta import Strata.Languages.Cortex.LowerCompositesRef

/-!
# Programs `HeapExplicit` refuses

`HeapExplicit` refuses a program whose erasure of types changes `Ref`, `Tag`, `bool` or the
erased type of a field when applied again, one that declares a constrained type `Ref` or `Tag` or a global
`old h`, which clash with `Heap.new`, one whose constraints, handlers or procedure contracts
name a variable with the prefix `$heap` or the variable `old $heap`, one that binds a
variable at two types, one with a call whose arguments or targets do not have the types of the
callee's parameters, one with a parameter or a
global with the prefix `old `, one with two outputs of the same name, one with a field name
containing `.`, and one with a constraint that reads a variable other than its binder. `ExposeRef`, before it, refuses a program in which its renaming repeats a
type name or a function name, and keeps the two namespaces apart; it renames a generic type
named after the heap API at every use.
-/

namespace Cortex.HeapExplicitRefusalsTest

open Imperative Lambda Cortex

/-- The constrained type `n` over `b`, with the constraint `true`. -/
meta def con (n : String) (b : Lambda.LMonoTy) : ConstrainedDecl :=
  { name := n, base := .forAll [] b, binder := ⟨"x", ()⟩,
    constraint := .boolConst Core.coreLoc true }

/-- The pass's result on `p`: `ok`, or its error. -/
meta def result (p : UnorderedProgram) : String :=
  match HeapExplicit.run p with
  | .ok _ => "ok"
  | .error e => e

/-- The error of a program that clashes with `Heap.new`. -/
meta def clash : String :=
  "a constrained type `Ref` or `Tag`, or a global `old h`, clashes with " ++
    "`Heap.new`"

-- A program without heap commands is accepted.
/-- info: "ok" -/
#guard_msgs in
#eval result { composites := [], procedures := [] }

-- A constrained type `Ref` over `int` changes the erasure of `Ref`.
/--
info: "the erasure of the type of a field, of `Ref`, of `Tag` or of `bool` is not stable"
-/
#guard_msgs in
#eval result { composites := [], procedures := [], constrained := [con "Ref" .int] }

-- A constrained type `bool` over `int` changes the erasure of `bool`.
/--
info: "the erasure of the type of a field, of `Ref`, of `Tag` or of `bool` is not stable"
-/
#guard_msgs in
#eval result { composites := [], procedures := [], constrained := [con "bool" .int] }

-- A constrained type `Tag` over `Tag` keeps the erasure of `Tag` but clashes with `Heap.new`.
#guard
  result { composites := [], procedures := [], constrained := [con "Tag" (.tcons "Tag" [])] } ==
    clash

-- A global `old h` clashes with `Heap.new`.
#guard
  result { composites := [], procedures := [], globals := [(⟨"old h", ()⟩, .forAll [] .int)] } ==
    clash

/-- The constrained type `C` over `int`, with the binder `x` and the constraint `c`. -/
meta def conWith (x : String) (c : Expr) : ConstrainedDecl :=
  { name := "C", base := .forAll [] .int, binder := ⟨x, ()⟩, constraint := c }

-- A constraint whose binder has the prefix `$heap` is refused.
/-- info: "the program uses '$heap$x', a name reserved for the heap" -/
#guard_msgs in
#eval result { composites := [], procedures := [], constrained := [conWith "$heap$x" tt] }

-- A constraint that reads a variable with the prefix `$heap` is refused.
/-- info: "the program uses '$heap', a name reserved for the heap" -/
#guard_msgs in
#eval result
  { composites := [], procedures := [], constrained := [conWith "x" (mkFvar "$heap")] }

/-- A procedure whose body returns at once, with a handler binding `x`. -/
meta def withHandler (x : String) : Procedure :=
  { name := "p", inputs := [], outputs := [], throws := none,
    body := some ⟨{ entry := "l", blocks := [("l", { cmds := [], transfer := .finish .empty })] },
      [{ covered := ["l"], catchType := none, binder := ⟨x, ()⟩, target := "l", md := .empty }],
      false, []⟩ }

-- A handler whose binder has the prefix `$heap` is refused.
/-- info: "the program uses '$heap$e', a name reserved for the heap" -/
#guard_msgs in
#eval result { composites := [], procedures := [withHandler "$heap$e"] }

-- The same handler binding `e` is accepted.
/-- info: "ok" -/
#guard_msgs in
#eval result { composites := [], procedures := [withHandler "e"] }

/-- A procedure without parameters whose body returns at once, with the precondition `pre` and
the postcondition `post`. -/
meta def withContract (pre post : Expr) : Procedure :=
  { name := "p", inputs := [], outputs := [], throws := none,
    requires := [{ cond := pre }], ensures := [{ label := "e", cond := post }],
    body := some ⟨{ entry := "l", blocks := [("l", { cmds := [], transfer := .finish .empty })] },
      [], false, []⟩ }

-- A precondition that reads `$heap` is refused.
/-- info: "the program uses '$heap', a name reserved for the heap" -/
#guard_msgs in
#eval result { composites := [], procedures := [withContract (mkFvar "$heap") tt] }

-- A postcondition that reads `old $heap` is refused.
/-- info: "the program uses 'old $heap', a name reserved for the heap" -/
#guard_msgs in
#eval result
  { composites := [], procedures := [withContract tt (mkFvar (Core.CoreIdent.mkOld "$heap").name)] }

-- The same contract over `x` and `old x` is accepted.
/-- info: "ok" -/
#guard_msgs in
#eval result
  { composites := [],
    procedures := [withContract (mkFvar "x") (mkFvar (Core.CoreIdent.mkOld "x").name)] }

/-- `init x : t` without a value, and `init x : int := 0`. -/
meta def initX (t : Lambda.LMonoTy) : IRCmd := .cmd (.init ⟨"x", ()⟩ (.forAll [] t) .nondet .empty)
meta def initX0 : IRCmd :=
  .cmd (.init ⟨"x", ()⟩ (.forAll [] .int) (.det (LExpr.intConst Core.coreLoc 0)) .empty)

/-- A procedure whose body declares `x` at `int` in one block, gives it an arbitrary value, and
declares it at `t` in another block. -/
meta def twoInits (t : Lambda.LMonoTy) : Procedure :=
  { name := "p", inputs := [], outputs := [], throws := none,
    body := some ⟨{ entry := "a", blocks :=
      [("a", { cmds := [initX0, .cmd (.set ⟨"x", ()⟩ .nondet .empty)], transfer := .finish .empty }),
       ("b", { cmds := [initX t], transfer := .finish .empty })] }, [], false, []⟩ }

/-- The program with the class `C`, which erases to `Ref` as after `ExposeRef`, and the procedure
`p`. -/
meta def withClass (p : Procedure) : UnorderedProgram :=
  { composites := [{ name := "C", extending := [], fields := [] }], procedures := [p],
    constrained := [con "C" Sem.refTy] }

-- A variable declared at a class type and at `int` is refused: its arbitrary value need not be a
-- reference.
/--
info: "'p': a variable that holds a reference is declared at a type that does not erase to `Ref`"
-/
#guard_msgs in
#eval result (withClass (twoInits (.tcons "C" [])))

-- The same variable declared twice at `int` is accepted.
/-- info: "ok" -/
#guard_msgs in
#eval result (withClass (twoInits .int))

/-- A procedure without a body whose input is named `x`. -/
meta def withInput (x : String) : Procedure :=
  { name := "q", inputs := [(⟨x, ()⟩, .forAll [] .int)], outputs := [], throws := none,
    body := none }

/-- A program with the global `g` and the procedure `p`. -/
meta def withGlobal (p : Procedure) : UnorderedProgram :=
  { composites := [], procedures := [p], globals := [(⟨"g", ()⟩, .forAll [] .int)] }

-- An input named `old g` is refused.
/-- info: "the parameter or global 'old g' has the prefix `old `" -/
#guard_msgs in
#eval result (withGlobal (withInput (Core.CoreIdent.mkOld "g").name))

-- An input named `h` is accepted.
/-- info: "ok" -/
#guard_msgs in
#eval result (withGlobal (withInput "h"))

-- A procedure with two outputs of the same name is refused.
/-- info: "'q': two inputs or two outputs have the same name" -/
#guard_msgs in
#eval result { composites := [], procedures := [{ withInput "x" with
  outputs := [(⟨"y", ()⟩, .forAll [] .int), (⟨"y", ()⟩, .forAll [] .bool)] }] }

-- A field named `b.c`, whose constant `A.b.c` is also that of the field `c` of `A.b`, is refused.
/-- A program with a composite `A` whose one field is named `f`. -/
meta def withField (f : String) : UnorderedProgram :=
  { composites := [{ name := "A", extending := [], fields := [{ name := f, ty := .forAll [] .int }] }],
    procedures := [], constrained := [con "A" Sem.refTy] }

/-- info: "the name of the field 'A.b.c' contains `.`" -/
#guard_msgs in
#eval result (withField "b.c")

-- A field named `c` is accepted.
#guard result (withField "c") == "ok"

-- A constraint that reads a variable `z` other than its binder is refused.
/-- A program with the constrained type `Pos` over `int` whose constraint is `x == y`. -/
meta def withConstraint (y : String) : UnorderedProgram :=
  { composites := [], procedures := [],
    constrained := [{ con "Pos" .int with constraint := .eq Core.coreLoc (mkFvar "x") (mkFvar y) }] }

/-- info: "the constraint of 'Pos' reads a variable other than its binder" -/
#guard_msgs in
#eval result (withConstraint "z")

-- A constraint that reads only its binder is accepted.
#guard result (withConstraint "x") == "ok"

-- A variable declared at `int` and at `bool` is refused.
/-- info: "'p': a variable is bound at two types" -/
#guard_msgs in
#eval result (withClass (twoInits .bool))

/-- A procedure `q` with an input `y : int`, and a procedure `p` that calls `q` with the
argument `e`. -/
meta def callsQ (e : Expr) : List Procedure :=
  [{ withInput "y" with body := none },
   { name := "p", inputs := [(⟨"b", ()⟩, .forAll [] .bool), (⟨"i", ()⟩, .forAll [] .int)],
     outputs := [], throws := none,
     body := some ⟨{ entry := "a", blocks :=
       [("a", { cmds := [.call [] "q" [e] .empty], transfer := .finish .empty })] }, [], false, []⟩ }]

-- A call with a Boolean argument for an integer input is refused.
/-- info: "'p': a call is not well typed" -/
#guard_msgs in
#eval result { composites := [], procedures := callsQ (mkFvar "b") }

-- The same call with an integer argument is accepted.
/-- info: "ok" -/
#guard_msgs in
#eval result { composites := [], procedures := callsQ (mkFvar "i") }

/-- `ExposeRef`'s result on `p`: `ok`, or its error. -/
meta def exposeResult (p : UnorderedProgram) : String :=
  match ExposeRef.run p with
  | .ok _ => "ok"
  | .error e => e

/-- A datatype `n` with one constructor `k` without arguments. -/
meta def dt (n k : String) : Lambda.LDatatype Unit :=
  { name := n, typeArgs := [], constrs := [{ name := ⟨k, ()⟩, args := [] }], constrs_ne := rfl }

-- `ExposeRef` lowers `o instanceof Box`, for a class `Box` without subclasses, to the typed term
-- `!(o == Null) && Ref.tag(o) == Box$Tag`, built from the relation's typed terms, which the
-- relation evaluates (`AllocModelExamples.boxTest_eval`).
/-- A program whose only declaration is the class `Box`, without fields. -/
meta def boxOnly : UnorderedProgram :=
  { composites := [{ name := "Box", extending := [], fields := [] }], procedures := [] }

#guard ExposeRef.typeTest boxOnly [] "Box" (mkFvar "o") ==
  Sem.andT (Sem.notT (.eq Core.coreLoc (mkFvar "o") Sem.nullRef))
    (.eq Core.coreLoc (Sem.tagOfT (mkFvar "o")) (Sem.tagConst "Box"))

-- One list of the heap API's names: the API declarations `HeapExplicit` emits, the names
-- `ExposeRef` keeps for them, and the names of the functions the relation reads.
#guard ["Ref", "Composite", "Tag"] ++ HeapExplicit.apiTypes.map (·.name) == Sem.heapApiTypeNames
#guard ["Null", "Ref.ofComposite", "Ref.composite", "Ref.tag"] ++
  HeapExplicit.apiFuncs.map (·.name.name) ++ [HeapExplicit.heapNewName] == Sem.heapApiFuncNames
#guard (Sem.heapApiNames { composites := [], procedures := [] }).all Sem.heapApiFuncNames.contains
#guard (Sem.refTagNames { composites := [], procedures := [] }).all fun n =>
  Sem.heapApiFuncNames.contains n || n == "Obj" || n == "Ref..isObj"

-- A datatype whose constructor has its name is no collision: types and functions are apart.
/-- info: "ok" -/
#guard_msgs in
#eval exposeResult { composites := [], procedures := [], datatypes := [dt "Box" "Box"] }

-- A class `Tag`, renamed `Tag$user`, collides with a class `Tag$user`.
/--
info: "renaming a declaration that collides with the heap API gives the name 'Tag$user' twice"
-/
#guard_msgs in
#eval exposeResult { composites := [{ name := "Tag", extending := [], fields := [] },
  { name := "Tag$user", extending := [], fields := [] }], procedures := [] }

/-- A datatype `Field` with a type parameter. -/
meta def genericField : Lambda.LDatatype Unit := { dt "Field" "MkField" with typeArgs := ["T"] }

/-- The datatype names and global types of `ExposeRef`'s result on `p`, or its error. -/
meta def exposeTys (p : UnorderedProgram) : String :=
  match ExposeRef.run p with
  | .ok q => toString (q.datatypes.map (·.name), q.globals.map fun (_, t) => Std.format t)
  | .error e => e

-- A generic datatype named like the heap API's `Field` is renamed, at a use with a type argument
-- too.
/-- info: "([Field$user], [(Field$user int)])" -/
#guard_msgs in
#eval exposeTys
  { composites := [], procedures := [], datatypes := [genericField],
    globals := [(⟨"g", ()⟩, .forAll [] (.tcons "Field" [.int]))] }

-- A procedure `Box.v`, named like the field constant of the field `v` of `Box`, renamed
-- `Box.v$user`, collides with the field constant of the field `v$user`.
/--
info: "renaming a declaration that collides with the heap API gives the name 'Box.v$user' twice"
-/
#guard_msgs in
#eval exposeResult
  { composites := [{ name := "Box", extending := [],
                     fields := [{ name := "v", ty := .forAll [] .int },
                                { name := "v$user", ty := .forAll [] .int }] }],
    procedures := [{ name := "Box.v", inputs := [], outputs := [], throws := none, body := none }] }

/-- The entry value `old Box.v` of the global `Box.v`. -/
meta def oldBoxV : Expr := mkFvar (Core.CoreIdent.mkOld "Box.v").name

/-- A body of one block running `cmds`. -/
meta def oneBlock (cmds : List IRCmd) : Body :=
  ⟨{ entry := "l", blocks := [("l", { cmds, transfer := .finish .empty })] }, [], false, []⟩

/-- `p()`, modifying `Null` and `Box.v`, that sets `Null` to `Box.v` and ensures `Null` is
`old Box.v`. -/
meta def globalsProc : Procedure :=
  { name := "p", inputs := [], outputs := [], throws := none,
    modifies := some [⟨"Null", ()⟩, ⟨"Box.v", ()⟩],
    ensures := [{ label := "e", cond := .eq Core.coreLoc (mkFvar "Null") oldBoxV }],
    body := some (oneBlock [.cmd (.set ⟨"Null", ()⟩ (.det (mkFvar "Box.v")) .empty)]) }

/-- The globals, the `modifies` clause, the postcondition's variables and the body's assignment
of `p` in `ExposeRef`'s result on `p`, or its error. -/
meta def exposeGlobals (q : UnorderedProgram) : String :=
  match ExposeRef.run q with
  | .ok q' => match q'.procedures.find? (·.name == "p") with
    | some pr =>
      let vars : Expr → List String := fun
        | .eq _ (.fvar _ a _) (.fvar _ b _) => [a.name, b.name]
        | _ => []
      let sets := (pr.body.toList.flatMap fun b => b.cfg.blocks.flatMap fun (_, blk) =>
        blk.cmds.filterMap fun
          | .cmd (.set x (.det (.fvar _ y _)) _) => some s!"{x.name} := {y.name}"
          | _ => none)
      toString (q'.globals.map (·.1.name), (pr.modifies.getD []).map (·.name),
        pr.ensures.flatMap (vars ·.cond), sets)
    | none => "no p"
  | .error e => e

-- Globals named like the heap API's `Null` and like the field constant `Box.v` are renamed,
-- with their writes, their reads, their entry values and the `modifies` clause.
/--
info: "([Null$user, Box.v$user], ([Null$user, Box.v$user], ([Null$user, old Box.v$user], [Null$user := Box.v$user])))"
-/
#guard_msgs in
#eval exposeGlobals
  { composites := [{ name := "Box", extending := [],
                     fields := [{ name := "v", ty := .forAll [] .int }] }],
    globals := [(⟨"Null", ()⟩, .forAll [] .int), (⟨"Box.v", ()⟩, .forAll [] .int)],
    procedures := [globalsProc] }

/-- The binders of the handlers of `p` in `ExposeRef`'s result on `q`, or its error. -/
meta def exposeBinders (q : UnorderedProgram) : String :=
  match ExposeRef.run q with
  | .ok q' => toString ((q'.procedures.find? (·.name == "p")).toList.flatMap fun pr =>
      pr.body.toList.flatMap fun b => b.handlers.map (·.binder.name))
  | .error e => e

-- A handler's binder named like the heap API's `Heap.read` is renamed.
/-- info: "[Heap.read$user]" -/
#guard_msgs in
#eval exposeBinders { composites := [], procedures := [withHandler "Heap.read"] }

/-- `p(Null : int, Null$user : int)`, without a body. -/
meta def nullParams : Procedure :=
  { name := "p", inputs := [(⟨"Null", ()⟩, .forAll [] .int), (⟨"Null$user", ()⟩, .forAll [] .int)],
    outputs := [], throws := none, body := none }

-- A parameter `Null`, renamed `Null$user`, collides with a parameter `Null$user`.
/--
info: "renaming a variable that collides with the heap API gives the name 'Null$user' twice"
-/
#guard_msgs in
#eval exposeResult { composites := [], procedures := [nullParams] }

-- A parameter `Null` of `p` and a parameter `Null$user` of `q` are in different scopes, so the
-- renaming of `Null` to `Null$user` gives no name twice in a scope.
/-- info: "ok" -/
#guard_msgs in
#eval exposeResult
  { composites := [],
    procedures := [{ nullParams with inputs := nullParams.inputs.take 1 },
                   { nullParams with name := "q", inputs := nullParams.inputs.drop 1 }] }

-- A global `Null`, renamed `Null$user`, collides with a parameter `Null$user` of `q`, in whose
-- scope the global is.
/--
info: "renaming a variable that collides with the heap API gives the name 'Null$user' twice"
-/
#guard_msgs in
#eval exposeResult
  { composites := [], globals := [(⟨"Null", ()⟩, .forAll [] .int)],
    procedures := [{ nullParams with name := "q", inputs := nullParams.inputs.drop 1 }] }

/-- The procedure and function names of the result of `LowerCompositesRef`, `LowerNullable`
then `ExposeRef` on `p`, as on the route over the heap API, or the error. -/
meta def exposeDeclNames (p : UnorderedProgram) : String :=
  match LowerCompositesRef.run p >>= (ExposeRef.run ∘ LowerCompositesRef.lowerNullable) with
  | .ok q => toString (q.procedures.map (·.name), q.functions.map (·.name.name))
  | .error e => e

/-- The class `Box` without fields. -/
meta def emptyBox : CompositeDecl := { name := "Box", extending := [], fields := [] }

-- A procedure named like the tag constant `Box$Tag` of the class `Box` is renamed
-- `Box$Tag$user`, and the tag constant keeps its name.
/-- info: "([Box$Tag$user], [Null, $Ref.composite, $Ref.value, Box$Tag, Ref.tag])" -/
#guard_msgs in
#eval exposeDeclNames
  { composites := [emptyBox],
    procedures := [{ name := "Box$Tag", inputs := [], outputs := [], throws := none,
                     body := none }] }

-- A function named like the tag constant `Box$Tag` of the class `Box` is renamed `Box$Tag$user`.
/-- info: "([], [Null, $Ref.composite, $Ref.value, Box$Tag, Ref.tag, Box$Tag$user])" -/
#guard_msgs in
#eval exposeDeclNames
  { composites := [emptyBox], procedures := [],
    functions := [HeapExplicit.opaqueFunc "Box$Tag" [] [] .int] }

end Cortex.HeapExplicitRefusalsTest
