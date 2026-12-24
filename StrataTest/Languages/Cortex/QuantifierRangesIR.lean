/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import StrataTest.Languages.Cortex.HandBuilt

/-!
# Quantifier ranges on hand-built Cortex programs

The front ends emit no quantifier in a function body and none over a nullable reference, so
these build the Cortex program directly. A quantifier over a constrained type in a function
body is guarded by the type's constraint, as in a procedure. A quantifier over a class in a
function body ranges over the allocated objects of the class: `HeapExplicit` guards it, the
function then reads the heap and takes it as its first input, and each call passes it; a call in
a procedure then no longer erases as the call it replaces, which `HeapExplicit.pass` refuses. In
the semantics a quantifier over nullable references ranges over `Null()` and the references that
hold an allocated object, as a nullable variable does (`Sem.quantRange`); `HeapExplicit` does
not guard it, and every route refuses it before the type checker (`quantRangesPass`).
-/

meta section

namespace Cortex.QuantifierRangesIRTest

open Imperative Lambda Cortex.HandBuilt

def tt : LocExpr := .const Core.coreLoc (.boolConst true)

/-- `pos`, the integers greater than `0`. -/
def posDecl : ConstrainedDecl :=
  { name := "pos", base := mono .int, binder := idn "$x",
    constraint := mkCallAt "Int.Gt" (.arrow .int (.arrow .int .bool)) [mkFvar "$x", intLit 0] }

/-- The class `Node`. -/
def nodeDecl : CompositeDecl := { name := "Node", extending := [], fields := [] }

/-- A function without inputs whose body is `body`. -/
def fn (name : String) (body : LocExpr) : LFunc Core.CoreLParams :=
  LFuncG.mk ⟨name, ()⟩ (inputs := []) (output := .bool) (body := (LocExpr.toCore? body))

/-- `forall i : pos :: i > 0`. -/
def allPos : LocExpr :=
  .quant Core.coreLoc .all "i" (some (.tcons "pos" [])) tt
    (mkCallAt "Int.Gt" (.arrow .int (.arrow .int .bool)) [.bvar Core.coreLoc 0, intLit 0])

/-- `forall y : Node :: true`. -/
def allNodes : LocExpr := .quant Core.coreLoc .all "y" (some (.tcons "Node" [])) tt tt

/-- `f()`, the call of the function `f` without inputs. -/
def callF : LocExpr := .op Core.coreLoc ⟨"f", ()⟩ (some .bool)

/-- A program with the function `f` whose body is `body`, and a procedure that asserts `f()`. -/
def withFunction (body : LocExpr) : UnorderedProgram :=
  { mkProg "main" [] [] "E" [("E", blk [.cmd (.assert "f" callF .empty)] fin)] with
    composites := [nodeDecl], constrained := [posDecl], functions := [fn "f" body] }

/-- The body of the function `f` in the Core program of `prog` on each route, or the refusal. -/
def functionBody (prog : UnorderedProgram) : IO Unit :=
  for (name, route) in [("monolithic", HeapRoute.monolithic), ("perField", .perField),
      ("heapApi", .heapApi)] do
    match toCoreProgram prog (route := route) with
    | .error e => IO.println s!"{name}: {e}"
    | .ok p =>
      let fs := ((toString (Std.format p)).splitOn "\n").filter fun (l : String) =>
        (l.splitOn "function f").length > 1 || (l.splitOn "forall").length > 1 ||
          (l.splitOn "==>").length > 1 || (l.splitOn "assert [f]").length > 1
      IO.println s!"{name}: {" ".intercalate (fs.map String.trimAscii |>.map toString)}"

/--
info: monolithic: function f () : bool { forall i : int ::  { true } int.gt(i, 0) ==> int.gt(i, 0) assert [f]: f;
perField: function f () : bool { forall i : int ::  { true } int.gt(i, 0) ==> int.gt(i, 0) assert [f]: f;
heapApi: function f () : bool { forall i : int ::  { true } int.gt(i, 0) ==> int.gt(i, 0) assert [f]: f;
-/
#guard_msgs in
#eval functionBody (withFunction allPos)

-- Once `f` reads the heap, the call of `f` in `main` passes it, so the call no longer erases as
-- the call it replaces, and `HeapExplicit.pass` refuses the program.
/--
info: monolithic: HeapExplicit: the explicit heap reads do not erase as the reads they replace
perField: HeapExplicit: the explicit heap reads do not erase as the reads they replace
heapApi: HeapExplicit: the explicit heap reads do not erase as the reads they replace
-/
#guard_msgs in
#eval functionBody (withFunction allNodes)

/-- `NullableRef`, `Null()` or `NonNull(o)` for an object `o`. -/
def nullableDt : LDatatype Unit :=
  { name := "NullableRef", typeArgs := [],
    constrs := [{ name := ⟨"Null", ()⟩, args := [] },
                { name := ⟨"NonNull", ()⟩, args := [(⟨"value", ()⟩, .tcons "Node" [])] }],
    constrs_ne := by simp }

/-- `assert forall y : NullableRef :: true`. -/
def nullableProgram : UnorderedProgram :=
  { mkProg "main" [] [] "E" [("E", blk [.cmd (.assert "all"
      (.quant Core.coreLoc .all "y" (some (.tcons "NullableRef" [])) tt tt) .empty)] fin)] with
    composites := [nodeDecl], datatypes := [nullableDt] }

/-- `nn`, the nullable references that satisfy `true`: a constrained type built on a nullable
reference. -/
def nnDecl : ConstrainedDecl :=
  { name := "nn", base := mono (.tcons "NullableRef" []), binder := idn "$n", constraint := tt }

/-- `assert forall y : nn :: true`, over a constrained type built on a nullable reference. -/
def nullableBaseProgram : UnorderedProgram :=
  { mkProg "main" [] [] "E" [("E", blk [.cmd (.assert "all"
      (.quant Core.coreLoc .all "y" (some (.tcons "nn" [])) tt tt) .empty)] fin)] with
    composites := [nodeDecl], datatypes := [nullableDt], constrained := [nnDecl] }

-- Its range would lack the null-or-allocated fact of the reference, so the pass refuses it.
/--
info: "a quantifier over 'nn' is not supported: its range, the values of that type, cannot be stated exactly"
-/
#guard_msgs in
#eval match quantRangesPass.run (.unordered nullableBaseProgram) with
  | .ok _ => "accepted"
  | .error e => e

/-- A state-reading function `f` whose body is `forall y : nn :: true`. -/
def nnStateFn : StateFunc :=
  { name := "f", inputs := [], output := .bool,
    body := .quant Core.coreLoc .all "y" (some (.tcons "nn" [])) tt tt }

/-- The same quantifier in the body of the state-reading function `f`, and `assert f()`. -/
def nullableBaseStateFnProgram : UnorderedProgram :=
  { mkProg "main" [] [] "E" [("E", blk [.cmd (.assert "f"
      (.op Core.coreLoc ⟨"f", ()⟩ (some .bool)) .empty)] fin)] with
    composites := [nodeDecl], datatypes := [nullableDt], constrained := [nnDecl],
    stateFunctions := [nnStateFn] }

-- The pass reads the bodies of state-reading functions too.
/--
info: "a quantifier over 'nn' is not supported: its range, the values of that type, cannot be stated exactly"
-/
#guard_msgs in
#eval match quantRangesPass.run (.unordered nullableBaseStateFnProgram) with
  | .ok _ => "accepted"
  | .error e => e

/-- The assertions of `prog` after `HeapExplicit`. -/
def assertsAfterHeapExplicit (prog : UnorderedProgram) : List String :=
  match HeapExplicit.pass.run (.unordered prog) with
  | .ok (.unordered p) => p.procedures.flatMap fun pr => (pr.body.map fun b =>
      b.cfg.blocks.flatMap fun (_, blk) => blk.cmds.filterMap fun
        | .cmd (.assert _ e _) => some (toString (Std.format e))
        | _ => none).getD []
  | .ok _ => ["?"]
  | .error e => [e]

-- `HeapExplicit` leaves a quantifier over nullable references unguarded.
/--
info: ["forall y : $__unknown_type ::  { true }\n  true\n-- Errors: Unsupported construct in lmonoTyToCoreType: unknown type: Lambda.LMonoTy.tcons \"NullableRef\" []\nContext: Global scope:\nScope 1:\n  boundVars: [y]"]
-/
#guard_msgs in
#eval assertsAfterHeapExplicit nullableProgram

/-- The assertions of the Core program of `prog` on each route, or the refusal. -/
def coreAsserts (prog : UnorderedProgram) : IO Unit :=
  for (name, route) in [("monolithic", HeapRoute.monolithic), ("perField", .perField),
      ("heapApi", .heapApi)] do
    match toCoreProgram prog (route := route) with
    | .error e => IO.println s!"{name}: {e}"
    | .ok p =>
      let ls := ((toString (Std.format p)).splitOn "\n").dropWhile fun (l : String) =>
        (l.splitOn "assert [all]").length == 1
      IO.println s!"{name}: {" ".intercalate ((ls.take 2).map String.trimAscii |>.map toString)}"

-- Every route refuses such a quantifier first (`quantRangesPass`).
/--
info: monolithic: QuantifierRanges: a quantifier over 'NullableRef' is not supported: its range, the values of that type, cannot be stated exactly
perField: QuantifierRanges: a quantifier over 'NullableRef' is not supported: its range, the values of that type, cannot be stated exactly
heapApi: QuantifierRanges: a quantifier over 'NullableRef' is not supported: its range, the values of that type, cannot be stated exactly
-/
#guard_msgs in
#eval coreAsserts nullableProgram

/-- `CB`, the `Box`es whose field `v` is at least `0`: a constraint that reads the heap. -/
def cbDecl : ConstrainedDecl :=
  { name := "CB", base := mono (.tcons "Box" []), binder := idn "$b",
    constraint := mkCallAt "Int.Ge" (.arrow .int (.arrow .int .bool))
      [.read Core.coreLoc (.field (mkFvar "$b") { owner := "Box", field := "v" }) (some .int),
        intLit 0] }

/-- `assert forall y : CB :: true`, over a constrained type whose constraint reads the heap. -/
def heapConstraintProgram : UnorderedProgram :=
  { mkProg "main" [] [] "E" [("E", blk [.cmd (.assert "all"
      (.quant Core.coreLoc .all "y" (some (.tcons "CB" [])) tt tt) .empty)] fin)] with
    composites := [{ name := "Box", extending := [], fields := [{ name := "v", ty := mono .int }] }],
    constrained := [cbDecl] }

/-- `forall y : CB :: true`. -/
def allCB : Expr := .quant Core.coreLoc .all "y" (some (.tcons "CB" [])) tt tt

-- The semantics gives such a type a range (`Sem.quantRange`) that reads the heap at the stamp of
-- the quantifier (`Sem.rangeReadsHeap`): an allocated `Box` whose `v`, read in that heap, is at
-- least `0` (printed under a binder for the bound object); the ranges at `entry` and at `current`
-- differ.
/--
info: some
  "fun o : $__unknown_type => |Heap.allocated|($heap, o) && Composite.tag(o) == Box$Tag && (fun $h : Heap => int.ge(|Heap.read|($h, o, Box.v), 0))($heap)"
-/
#guard_msgs in
#eval (Sem.quantRange heapConstraintProgram (some (.tcons "CB" [])) .current).map fun g =>
  toString (Std.format (Lambda.LExpr.abs Core.coreLoc "o" none g : Core.Expression.Expr))
#guard Sem.rangeReadsHeap heapConstraintProgram (some (.tcons "CB" [])) == true
#guard Sem.quantRange heapConstraintProgram (some (.tcons "CB" [])) .entry !=
  Sem.quantRange heapConstraintProgram (some (.tcons "CB" [])) .current
-- The pass that every route runs before the type checker accepts the quantifier.
/-- info: "accepted" -/
#guard_msgs in
#eval match quantRangesPass.run (.unordered heapConstraintProgram) with
  | .ok _ => "accepted"
  | .error e => e
-- `EntryReads` keeps a quantifier over `CB` at `entry` at its stamp, as its range there is not
-- its range at `current`.
#guard (EntryReads.LocExpr.flatAt heapConstraintProgram id allCB .entry).isNone
#guard EntryReads.LocExpr.flatAt heapConstraintProgram id allCB .current == some allCB

-- In the semantics a quantifier ranges over the values of its binder's type, as a condition on
-- the bound variable: for the class `Node`, the allocated objects with `Node`'s tag, the guard of
-- a binder with tags (`Sem.binderTags`, `Sem.guardObj`), which has no other range; for `pos`, the
-- integers greater than `0`; for `int`, every value (no range).
#guard Sem.binderTags (withFunction allPos) (some (.tcons "Node" [])) == some ["Node$Tag"]
#guard Sem.quantRange (withFunction allPos) (some (.tcons "Node" [])) .current == none
#guard Sem.quantRange (withFunction allPos) (some (.tcons "pos" [])) .current ==
  LocExpr.toCore? (mkCallAt "Int.Gt" (.arrow .int (.arrow .int .bool)) [.bvar Core.coreLoc 0, intLit 0])
#guard Sem.quantRange (withFunction allPos) (some .int) .current == none

-- `EntryReads` rewrites a quantifier at `entry` only when its binder has no tags and its range
-- there is its range at `current`: the guard of a quantifier over `Node` reads the entry heap,
-- and the quantifier keeps its time binder; the range over `pos` reads no heap. Neither
-- quantifier reads a variable, so a rewrite gives the quantifier back.
#guard (EntryReads.LocExpr.flatAt (withFunction allPos) id allNodes .entry).isNone
#guard EntryReads.LocExpr.flatAt (withFunction allPos) id allNodes .current == some allNodes
#guard EntryReads.LocExpr.flatAt (withFunction allPos) id allPos .entry == some allPos

/-- `bool`, a constrained type over the bare type variable `a`, which the source checker accepts:
the program reads `bool` in a type annotation as `a`. -/
def boolOverVarDecl : ConstrainedDecl :=
  { name := "bool", base := mono (.ftvar "a"), binder := idn "$b", constraint := tt }

/-- `forall i : B :: true`, over `B` over `A` over `int`. -/
def allB : LocExpr := .quant Core.coreLoc .all "i" (some (.tcons "B" [])) tt tt

/-- A program with the constrained types `bool`, `A` and `B` that asserts `allB`. -/
def boolOverVarProgram : UnorderedProgram :=
  { mkProg "main" [] [] "E" [("E", blk [.cmd (.assert "all" allB .empty)] fin)] with
    constrained := [boolOverVarDecl,
      { name := "A", base := mono .int, binder := idn "$x", constraint := tt },
      { name := "B", base := mono (.tcons "A" []), binder := idn "$y", constraint := tt }] }

-- The range of `B` joins the constraints of `A` and `B` with Core's `Bool.And` at Core's type
-- `bool → bool → bool` (`Sem.predRange`), not at the program's reading of `bool`, so the
-- elaboration of the assertion of a program that the source checker accepts, with ground
-- annotations, is ground.
#guard (TypeCheck.run .source boolOverVarProgram).toBool
#guard TypeCheck.programAnnotsGround boolOverVarProgram
#guard Sem.eraseMono boolOverVarProgram .bool == .ftvar "a"
#guard Sem.quantRange boolOverVarProgram (some (.tcons "B" [])) .current ==
  some (Sem.boolOpT "Bool.And" (.const Core.coreLoc (.boolConst true))
    (.const Core.coreLoc (.boolConst true)))
#guard (Sem.LocExpr.elabM boolOverVarProgram (fun _ => false) allB).opAnnots.all
  (·.2.freeVars.isEmpty)
#guard (Sem.LocExpr.elabM boolOverVarProgram (fun _ => false) allB).binderAnnotations.all
  (·.freeVars.isEmpty)

/-- `forall a : Array<int> :: true`. -/
def allArrays : LocExpr :=
  .quant Core.coreLoc .all "a" (some (.tcons "Array" [.int])) tt tt

/-- A program whose only quantifier is in the loop invariant `inv` of the block `E`. -/
def invariantProgram (q : LocExpr) : UnorderedProgram :=
  mkProgOfBody "main" [] []
    { cfg := { entry := "E", blocks := [("E", blk [] fin)] }, handlers := [],
      invariants := [{ header := "E", invariants := [("inv", q)] }] }

-- The pass reads the loop invariants too, so it refuses a quantifier over arrays that only a loop
-- invariant has.
/--
info: "a quantifier over '(Array int)' is not supported: its range, the values of that type, cannot be stated exactly"
-/
#guard_msgs in
#eval match quantRangesPass.run (.unordered (invariantProgram allArrays)) with
  | .ok _ => "accepted"
  | .error e => e

end Cortex.QuantifierRangesIRTest

end
