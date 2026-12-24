/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Cortex.HeapExplicit.HeapExplicit
meta import Strata.Languages.Cortex.ExposeRef
meta import Strata.Languages.Cortex.LowerCompositesRef
meta import Strata.Languages.Cortex.ToCore
meta import Strata.Languages.Cortex.Pipeline
meta import Strata.Languages.Core.HeapWellFormed

/-!
# Programs `HeapExplicit` refuses

`HeapExplicit` refuses a program whose erasure of types changes `$Composite`, `Tag`, `bool` or the
erased type of a field when applied again, one that declares a constrained type `$Composite`,
`Tag` or `int` or a global `old h`, which clash with `Heap.new`, one whose constraints, handlers
or procedure contracts name a variable with the prefix `$heap` or the variable `old $heap`, one
that binds a variable at two types, one with a call whose arguments or targets do not have the
types of the callee's parameters, one with a parameter or a global with the prefix `old `, one
with two outputs of the same name, one with a field name containing `.`, one with a constraint
that reads a variable other than its binder, one with a time binder in a command other than a
check, and one whose contracts or commands read, once erased, a name of a time stamp that decodes
to a variable with the prefix `$heap` other than `$heap` (`badStampName?`); it accepts a field
read at the entry in a contract or a check, and a snapshot, which it keeps. `ExposeRef`, before
it, refuses a program in which its renaming repeats a type name or a function name, and keeps the
two namespaces apart; it renames a generic type named after the heap API at every use.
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
  "a constrained type `$Composite`, `Tag` or `int`, or a global `old h`, clashes with " ++
    "`Heap.new`"

-- A program without heap commands is accepted.
/-- info: "ok" -/
#guard_msgs in
#eval result { composites := [], procedures := [] }

-- A constrained type `$Composite` over `int` changes the erasure of `$Composite`.
/--
info: "the erasure of the type of a field, of `$Composite`, of `Tag` or of `bool` is not stable"
-/
#guard_msgs in
#eval result { composites := [], procedures := [], constrained := [con "$Composite" .int] }

-- A constrained type `bool` over `int` changes the erasure of `bool`.
/--
info: "the erasure of the type of a field, of `$Composite`, of `Tag` or of `bool` is not stable"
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

-- A constraint that reads the variable `$heap` is refused: a constraint reads the heap only
-- through a read of a field or the guard of a quantifier over objects.
/-- info: "the constraint of 'C' reads a variable other than its binder and the heap, or calls a function that reads the state" -/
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

-- A postcondition that reads the entry value of a variable with the prefix `$heap` is refused.
/-- info: "the program uses 'old $heap$x', a name reserved for the heap" -/
#guard_msgs in
#eval result
  { composites := [],
    procedures := [withContract tt (mkFvar (Core.CoreIdent.mkOld "$heap$x").name)] }

-- A postcondition that reads the heap at a snapshot label is refused.
/-- info: "the program uses 'old @l$$heap', a name reserved for the heap" -/
#guard_msgs in
#eval result
  { composites := [],
    procedures := [withContract tt (mkFvar (Core.CoreIdent.mkOld "@l$$heap").name)] }

/-- `e` at the time stamp `t`. -/
meta def atT (e : Expr) (t : StateLabel) : Expr := .read Core.coreLoc (.stateAt e t) none

/-- The read of the field `f` of the class `C` of the object `o`. -/
meta def fieldF (o : String) : Expr := .read Core.coreLoc (.field (mkFvar o) ⟨"C", "f"⟩) none

/-- A program with the class `C` of one field `f : int`, and a procedure `p` with the input
`o : C` and an input `x : int`, the precondition `pre`, the postcondition `post`, and a body that
runs `cs` and returns. -/
meta def stamped (pre post : Expr) (cs : List IRCmd := []) : UnorderedProgram :=
  { composites :=
      [{ name := "C", extending := [], fields := [{ name := "f", ty := .forAll [] .int }] }],
    procedures := [{
      name := "p",
      inputs := [(⟨"o", ()⟩, .forAll [] (.tcons "C" [])), (⟨"x", ()⟩, .forAll [] .int)],
      outputs := [], throws := none,
      requires := [{ cond := pre }], ensures := [{ label := "e", cond := post }],
      body := some ⟨{ entry := "a", blocks := [("a", { cmds := cs, transfer := .finish .empty })] },
        [], false, []⟩ }] }

-- A postcondition that reads a field at the entry, `(o.f)@entry`, is accepted: its erasure
-- reads `old $heap`, which the output's postcondition reads as the entry heap.
/-- info: "ok" -/
#guard_msgs in
#eval result (stamped tt (.eq Core.coreLoc (fieldF "o") (atT (fieldF "o") .entry)))

-- So is the elaborated `old(o.f)`, the field read at the entry, and the same read in a
-- precondition and in an assertion of the body.
/-- info: "ok" -/
#guard_msgs in
#eval result (stamped (atT (fieldF "o") .entry) (atT (.eq Core.coreLoc (fieldF "o") (mkFvar "x"))
  .entry) [.cmd (.check "a" (.eq Core.coreLoc (fieldF "o") (atT (fieldF "o") .entry)) .empty)])

-- A command other than a check with a time binder is refused.
/-- info: "a computation or the condition of a jump has a time binder" -/
#guard_msgs in
#eval result (stamped tt tt
  [.cmd (.init ⟨"y", ()⟩ (.forAll [] .int) (.det (atT (mkFvar "x") .entry)) .empty)])

-- A read at the entry of a variable with the prefix `$heap` is refused: the names the program
-- uses include those under a time binder.
/-- info: "the program uses '$heap$x', a name reserved for the heap" -/
#guard_msgs in
#eval result (stamped tt (atT (mkFvar "$heap$x") .entry))

-- A field read at a label with a `$` is refused: `labelOf?` decodes the name of the heap at that
-- label at its first `$`, to a variable with the prefix `$heap` other than `$heap`.
/--
info: "a contract or a command reads 'old @a$$heapX$$heap' once erased, a name of a time stamp that the pass reserves"
-/
#guard_msgs in
#eval result (stamped tt (atT (fieldF "o") (.custom "a$$heapX")))

-- So is a read at the entry of a variable whose name starts with `@`, which decodes the same way.
/--
info: "a contract or a command reads 'old @a$$heapX' once erased, a name of a time stamp that the pass reserves"
-/
#guard_msgs in
#eval result (stamped tt (atT (mkFvar "@a$$heapX") .entry))

-- A field read at a label without `$` is accepted.
/-- info: "ok" -/
#guard_msgs in
#eval result (stamped tt (atT (fieldF "o") (.custom "l")))

/-- A procedure without parameters whose body runs `c` and returns. -/
meta def runs (c : IRCmd) : Procedure :=
  { name := "p", inputs := [], outputs := [], throws := none,
    body := some ⟨{ entry := "l", blocks := [("l", { cmds := [c], transfer := .finish .empty })] },
      [], false, []⟩ }

-- A body that reads a variable with the prefix `old ` outside a check is refused.
/--
info: "the variable 'old x' has the prefix `old ` and is read or written outside a check, or read by a function that reads the state"
-/
#guard_msgs in
#eval result { composites := [], procedures :=
  [runs (.cmd (.init ⟨"y", ()⟩ (.forAll [] .int) (.det (mkFvar "old x")) .empty))] }

-- A body that reads the same variable in an assertion is accepted.
/-- info: "ok" -/
#guard_msgs in
#eval result { composites := [], procedures := [runs (.cmd (.check "a" (mkFvar "old x") .empty))] }

-- A snapshot is accepted.
/-- info: "ok" -/
#guard_msgs in
#eval result { composites := [], procedures := [runs (.snapshot "l" .empty)] }

/-- Whether the lowering of the body that takes the snapshot `l` keeps the snapshot. -/
meta def snapshotKept : Bool :=
  match HeapExplicit.run { composites := [], procedures := [runs (.snapshot "l" .empty)] } with
  | .ok q => q.procedures.any fun p => p.body.any fun b => b.cfg.blocks.any fun (_, blk) =>
      blk.cmds.any fun | .snapshot "l" _ => true | _ => false
  | .error _ => false

-- The snapshot passes through.
#guard snapshotKept

/-- `init x : t` without a value, and `init x : int := 0`. -/
meta def initX (t : Lambda.LMonoTy) : IRCmd := .cmd (.init ⟨"x", ()⟩ (.forAll [] t) .nondet .empty)
meta def initX0 : IRCmd :=
  .cmd (.init ⟨"x", ()⟩ (.forAll [] .int) (.det (LExpr.intConst Core.coreLoc 0)) .empty)

/-- A procedure whose body declares `x` at `int` in one block, gives it an arbitrary value, and
declares it at `t` in another block. -/
meta def twoInits (t : Lambda.LMonoTy) : Procedure :=
  { name := "p", inputs := [], outputs := [], throws := none,
    body := some ⟨{ entry := "a", blocks :=
      [("a", { cmds := [initX0, .cmd (.set (.var ⟨"x", ()⟩) .nondet .empty)],
               transfer := .finish .empty }),
       ("b", { cmds := [initX t], transfer := .finish .empty })] }, [], false, []⟩ }

/-- The program with the class `C`, which erases to `$Composite`, and the procedure `p`. -/
meta def withClass (p : Procedure) : UnorderedProgram :=
  { composites := [{ name := "C", extending := [], fields := [] }], procedures := [p] }

-- A variable declared at a class type and at `int` is refused: its arbitrary value need not be an
-- object.
/--
info: "'p': a variable that holds a nullable reference is declared at two erased types"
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
    procedures := [] }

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

/-- info: "the constraint of 'Pos' reads a variable other than its binder and the heap, or calls a function that reads the state" -/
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

/-- A program with the class `C` of one field `f : int`, and a procedure `p` with the inputs
`o : C` and `i : int` and the output `r : int` that runs the field read `r := recv.f`. -/
meta def readsField (recv : String) : UnorderedProgram :=
  { composites :=
      [{ name := "C", extending := [], fields := [{ name := "f", ty := .forAll [] .int }] }],
    procedures := [{
      name := "p",
      inputs := [(⟨"o", ()⟩, .forAll [] (.tcons "C" [])), (⟨"i", ()⟩, .forAll [] .int)],
      outputs := [(⟨"r", ()⟩, .forAll [] .int)], throws := none,
      body := some ⟨{ entry := "a", blocks :=
        [("a", { cmds := [.readField ⟨"r", ()⟩ (mkFvar recv) ⟨"C", "f"⟩ .empty],
                 transfer := .finish .empty })] }, [], false, []⟩ }] }

-- A field read whose receiver is an integer is refused.
#guard result (readsField "i") ==
  "'p': the receiver of a field access, the target of a `new` or a thrown value is not of a \
    type that erases to `$Composite`"

-- The same field read of an object is accepted.
#guard result (readsField "o") == "ok"

/-- A datatype `n` with one constructor `k` without arguments. -/
meta def dt (n k : String) : Lambda.LDatatype Unit :=
  { name := n, typeArgs := [], constrs := [{ name := ⟨k, ()⟩, args := [] }], constrs_ne := rfl }

-- `ExposeRef` lowers `o instanceof Box`, for a class `Box` without subclasses, to the typed term
-- `!(o == Ref.null) && Ref.tag(o) == Box$Tag`, built from the relation's typed terms, which the
-- relation evaluates (`AllocModelExamples.boxTest_eval`).
/-- A program whose only declaration is the class `Box`, without fields. -/
meta def boxOnly : UnorderedProgram :=
  { composites := [{ name := "Box", extending := [], fields := [] }], procedures := [] }

#guard ExposeRef.typeTest boxOnly [] "Box" (mkFvar "o") ==
  Sem.andT (Sem.notT (.eq Core.coreLoc (mkFvar "o") Sem.nullRef))
    (.eq Core.coreLoc (Sem.tagOfT (mkFvar "o")) (Sem.tagConst "Box"))

-- One list of the heap API's names: the API declarations `HeapExplicit` emits, the names
-- the route declares for them, and the names of the functions the relation reads.
#guard ["Ref", "$Composite", "Tag"] ++ HeapExplicit.apiTypes.map (·.name) == Sem.heapApiTypeNames
#guard ["Ref.null", "Ref.tag", "Composite.tag"] ++
  HeapExplicit.apiFuncs.map (·.name.name) ++ [Sem.closedName, HeapExplicit.heapNewName] |>.all
  Sem.heapApiFuncNames.contains
#guard Sem.heapApiFuncNames.length == 3 + HeapExplicit.apiFuncs.length + 2
#guard (Sem.heapApiNames { composites := [], procedures := [] }).all Sem.heapApiFuncNames.contains
#guard (Sem.refTagNames { composites := [], procedures := [] }).all fun n =>
  Sem.heapApiFuncNames.contains n || n == "Obj" || n == "Ref..isObj"

/-- The result of the route's refusal of the names of the heap API (`ExposeRef.refuseApiNames`)
on `p`: `ok`, or the refusal. -/
meta def refuseResult (p : UnorderedProgram) : String :=
  match ExposeRef.refuseApiNames p with
  | .ok () => "ok"
  | .error e => e

-- A datatype whose constructor has its name is no collision: types and functions are apart.
/-- info: "ok" -/
#guard_msgs in
#eval refuseResult { composites := [], procedures := [], datatypes := [dt "Box" "Box"] }

-- A class `Tag` is refused.
/--
info: "the program declares 'Tag', a name of the heap API"
-/
#guard_msgs in
#eval refuseResult
  { composites := [{ name := "Tag", extending := [], fields := [] }], procedures := [] }

/-- A datatype `Field` with a type parameter. -/
meta def genericField : Lambda.LDatatype Unit := { dt "Field" "MkField" with typeArgs := ["T"] }

-- A generic datatype named like the heap API's `Field` is refused.
/--
info: "the program declares 'Field', a name of the heap API"
-/
#guard_msgs in
#eval refuseResult { composites := [], procedures := [], datatypes := [genericField] }

-- A global of the heap API's type `Heap` is refused: the program uses the name.
/--
info: "the program uses 'Heap', a name of the heap API"
-/
#guard_msgs in
#eval refuseResult
  { composites := [], procedures := [],
    globals := [(⟨"g", ()⟩, .forAll [] (.tcons "Heap" []))] }

-- A procedure `Box.v`, named like the field constant of the field `v` of `Box`, is refused.
/--
info: "the program declares 'Box.v', a name of the heap API"
-/
#guard_msgs in
#eval refuseResult
  { composites := [{ name := "Box", extending := [],
                     fields := [{ name := "v", ty := .forAll [] .int }] }],
    procedures := [{ name := "Box.v", inputs := [], outputs := [], throws := none, body := none }] }

-- A global `Null` is no name of the heap API, whose null reference is `Ref.null`.
/-- info: "ok" -/
#guard_msgs in
#eval refuseResult
  { composites := [], globals := [(⟨"Null", ()⟩, .forAll [] .int)], procedures := [] }

-- A global `Ref.null` is refused.
/--
info: "the program declares 'Ref.null', a name of the heap API"
-/
#guard_msgs in
#eval refuseResult
  { composites := [], globals := [(⟨"Ref.null", ()⟩, .forAll [] .int)], procedures := [] }

-- A handler's binder named like the heap API's `Heap.read` is refused.
/--
info: "the program declares 'Heap.read', a name of the heap API"
-/
#guard_msgs in
#eval refuseResult { composites := [], procedures := [withHandler "Heap.read"] }

/-- The class `Box` without fields. -/
meta def emptyBox : CompositeDecl := { name := "Box", extending := [], fields := [] }

-- A procedure named like the tag constant `Box$Tag` of the class `Box` is refused.
/--
info: "the program declares 'Box$Tag', a name of the heap API"
-/
#guard_msgs in
#eval refuseResult
  { composites := [emptyBox],
    procedures := [{ name := "Box$Tag", inputs := [], outputs := [], throws := none,
                     body := none }] }

-- A function named like the closedness predicate `$Heap.closed` is refused.
/--
info: "the program declares '$Heap.closed', a name of the heap API"
-/
#guard_msgs in
#eval refuseResult
  { composites := [], procedures := [],
    functions := [HeapExplicit.opaqueFunc "$Heap.closed" [] [] .bool] }

/-- The procedure and function names of the result of `LowerCompositesRef` with the names of
Core's heap API, `LowerNullable` then `ExposeRef` on `p`, as on the route over the heap API, or
the error. -/
meta def exposeDeclNames (p : UnorderedProgram) : String :=
  match LowerCompositesRef.run p true >>= (ExposeRef.run ∘ LowerCompositesRef.lowerNullable) with
  | .ok q => toString (q.opaqueTypes.map (·.name), q.functions.map (·.name.name))
  | .error e => e

-- The route names the reference vocabulary once, in Core's spelling: `Ref`, `Tag`, `Ref.null`,
-- `Ref.tag` and the tag constant `Box$Tag`, and the unwrap `$Ref.composite` of `value!` with its
-- value `$Ref.composite$null` at `Ref.null`.
/--
info: "([Ref, Tag], [Ref.null, $Ref.composite$null, $Ref.composite, $Ref.value, Box$Tag, Ref.tag])"
-/
#guard_msgs in
#eval exposeDeclNames { composites := [emptyBox], procedures := [] }

/-- A procedure without a body, named `n`. -/
meta def bodyless (n : String) : Procedure :=
  { name := n, inputs := [], outputs := [], throws := none, body := none }

-- A procedure named like `Heap.arrayTypes`, which `HeapExplicit.dropArrayTypes` drops, is
-- refused, in a program without array types too.
/--
info: "the program declares 'Heap.arrayTypes', a name of the heap API"
-/
#guard_msgs in
#eval refuseResult { composites := [], procedures := [bodyless "Heap.arrayTypes"] }

-- A procedure named like a private function of Core's heap API is refused.
/--
info: "the program declares '$__heap.fresh', a name of the heap API"
-/
#guard_msgs in
#eval refuseResult { composites := [], procedures := [bodyless "$__heap.fresh"] }

/-- A program with the class `Box`, its field `v`, and an array type `Array<int>`. -/
meta def boxAndArray : UnorderedProgram :=
  { composites := [{ name := "Box", extending := [],
                     fields := [{ name := "v", ty := .forAll [] .int }] }],
    globals := [(⟨"a", ()⟩, .forAll [] (.tcons "Array" [.int]))], procedures := [] }

/-- `n` is refused by the route over the heap API in `p` (`ExposeRef.refuseApiNames`). -/
meta def refused (p : UnorderedProgram) (n : String) : Bool :=
  ExposeRef.apiTypeNames.contains n || ExposeRef.isApiName p n

-- Every name `HeapExplicit` declares, or `dropArrayTypes` drops, is refused, and so is every name
-- of Core's heap API, which the translation to Core skips or installs, its private functions
-- included, and the tag and the element field of each array type.
#guard !(Sem.arrayTys boxAndArray).isEmpty
#guard (HeapExplicit.declaredNames boxAndArray).all (refused boxAndArray)
#guard Core.Heap.publicTypeNames.all (refused boxAndArray)
#guard Core.Heap.publicOpNames.all (refused boxAndArray)
#guard (Core.Heap.privateApiFuncs.map (·.name.name)).all (refused boxAndArray)
#guard (Sem.arrayTys boxAndArray).all fun a => (arrayElem? a).all fun t =>
  refused boxAndArray (Sem.arrayTagName t) && refused boxAndArray (Sem.elemsName t)

/-! ## The declarations the translation to Core drops

On the route over the heap API, the translation to Core drops the declarations of the names
Core's heap API installs (`Core.Heap.publicTypeNames`, `Core.Heap.publicOpNames`), and the Core
program gets Core's. Each dropped declaration has the signature of Core's. -/

/-- The declarations of `p` after the lowering of the route over the heap API
(`heapApiLoweringPasses`), which the translation to Core reads. -/
meta def heapApiLowered (p : UnorderedProgram) : List OrderedDecl :=
  match runPasses (Cleanup.pass :: heapApiLoweringPasses) (.unordered p) with
  | .ok (.ordered q) => q.decls
  | _ => []

/-- `d` declares a name Core's heap API installs, so the translation to Core drops it. -/
meta def droppedByToCore : OrderedDecl → Bool
  | .opaqueType tc => Core.Heap.publicTypeNames.contains tc.name
  | .function f => Core.Heap.publicOpNames.contains f.name.name
  | .procedure p => Core.Heap.publicOpNames.contains p.name
  | .datatypes _ => false

/-- The name `d` declares, for a declaration other than datatypes. -/
meta def declName : OrderedDecl → String
  | .opaqueType tc => tc.name
  | .function f => f.name.name
  | .procedure p => p.name
  | .datatypes _ => ""

/-- `d` has the signature of Core's declaration of its name (`Core.Heap.publicApiDecls`): the
same parameters for a type; the same type parameters, input types and output type for a
function; the same inputs and outputs for the procedure `Heap.new`. -/
meta def matchesCore : OrderedDecl → Bool
  | .opaqueType tc => Core.Heap.publicApiDecls.any fun
      | .type (.con c) _ => c.name == tc.name && c.params == tc.params
      | _ => false
  | .function f => Core.Heap.publicApiFuncs.any fun g => g.name.name == f.name.name &&
      g.typeArgs == f.typeArgs && g.inputs.values == f.inputs.values && g.output == f.output
  | .procedure p =>
    let q := Core.Heap.heapNewProc.header
    let mono (xs : List (Core.Expression.Ident × LMonoTy)) :=
      xs.map fun (x, t) => (x, LTy.forAll [] t)
    q.name.name == p.name && mono q.inputs == p.inputs && mono q.outputs == p.outputs
  | .datatypes _ => false

-- The functions and the types of the heap API `HeapExplicit` declares, and its `Heap.new`, are
-- dropped; its types have Core's signatures. Its functions and `Heap.new` take `$Composite`
-- receivers, which `ExposeRef` maps to `Ref`: every declaration of the lowering of
-- `boxAndArray` that is dropped has Core's signature, `Ref`, `Tag`, `Ref.null` and `Ref.tag`
-- among them.
#guard HeapExplicit.apiFuncs.all fun f => droppedByToCore (.function f)
#guard HeapExplicit.apiTypes.all fun t =>
  droppedByToCore (.opaqueType t) && matchesCore (.opaqueType t)
#guard droppedByToCore (.procedure HeapExplicit.heapNew)
#guard ["Ref", "Tag", "Ref.null", "Ref.tag", "Heap.new"].all fun n =>
  ((heapApiLowered boxAndArray).filter droppedByToCore).any (declName · == n)
#guard ((heapApiLowered boxAndArray).filter droppedByToCore).all matchesCore

/-! ## Axioms that bind a heap

On the route over the heap API, the translation to Core drops an axiom that binds a heap or a
value containing one (`Core.Heap.bindsHeap`), which Core's heap API refuses. -/

/-- `forall m : Map int Heap :: true`: an axiom that binds a value containing a heap. -/
meta def mapHeapAxiom : Core.Expression.Expr :=
  .quant Core.coreLoc .all "m" (some (.tcons "Map" [.int, .tcons "Heap" []]))
    (LExpr.noTrigger Core.coreLoc) (LExpr.true Core.coreLoc)

/-- An ordered program with a function `g : int` without a body, with the axiom
`mapHeapAxiom`. -/
meta def mapHeapProg : Program :=
  .ordered { decls := [.function { HeapExplicit.opaqueFunc "g" [] [] .int with
    axioms := [mapHeapAxiom] }] }

/-- The number of axioms of the Core program of `mapHeapProg`, with or without `heapApi`; `none`
if the translation fails. -/
meta def mapHeapAxioms (heapApi : Bool) : Option Nat :=
  match ToCore.programToCore mapHeapProg heapApi with
  | .ok p => some (p.decls.filter fun | .ax _ _ => true | _ => false).length
  | .error _ => none

-- Core's heap API refuses the axiom, the route over the heap API drops it, and the other routes
-- keep it.
#guard Core.Heap.bindsHeap mapHeapAxiom
#guard !(Core.Heap.concreteClientErrors
  { decls := [.ax { name := "a", e := mapHeapAxiom } .empty] }).isEmpty
#guard mapHeapAxioms true == some 0
#guard mapHeapAxioms false == some 1

/-- `HeapExplicit.pass` on `p`: `ok`, or its error. -/
meta def passResult (p : UnorderedProgram) : String :=
  match HeapExplicit.pass.run (.unordered p) with
  | .ok _ => "ok"
  | .error e => e

/-- `forall (y : C) :: true`, a quantifier over the objects of the class `C`. -/
meta def forallC : Expr :=
  .quant Core.coreLoc .all "y" (some (.tcons "C" [])) (.const Core.coreLoc (.boolConst true))
    (.const Core.coreLoc (.boolConst true))

-- A quantifier over the objects of `C` is lowered to range over the allocated objects tagged
-- `C$Tag`. Where arrays are below `C` (`arrayParents`), the type test of `C` also admits the
-- arrays, whose tags the guard does not list, and the pass refuses the quantifier (fail-closed).
/-- info: "ok" -/
#guard_msgs in
#eval passResult (stamped forallC tt)

/--
info: "a quantifier over objects of the type C, whose type test is not a list of tags (no declared class, arrays below the class, or covariant arrays), is not lowered"
-/
#guard_msgs in
#eval passResult { stamped forallC tt with arrayParents := ["C"] }

end Cortex.HeapExplicitRefusalsTest
