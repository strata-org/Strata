/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
meta import StrataLaurel.Tests.Util.TestLaurel

/-!
# The refusals of `HeapExplicit` that `heapExplicit_overapproximates` reads

`HeapExplicit.run` refuses a program on which its lowering would not over-approximate the
relation (`HeapExplicit.inputError?`):
- a field access, a `new` or a `throw` whose operand is not of a type that erases to `Ref`
  (`heapCmdTyped`): a value of the sort `Composite` has no step in the lowered `$heap$obj := o`;
- a field of a type that erases to `Composite` (`fieldsNoComposite`);
- the initializers of a `new` out of the order of the class's fields, or naming a field whose
  name has a `.` (`newCanon`), so that the lowering of a `new` determines it.

Each test runs the passes of the heap-API route up to `HeapExplicit` on a Laurel program,
changes the program where Laurel cannot express the case, and runs `HeapExplicit.run`.
-/

open StrataTest.Util
open StrataDDM (SourcedProgram)
open Strata

/-- The passes of the heap-API route before `HeapExplicit` (`heapApiLoweringPasses`). -/
meta def heBefore : List Cortex.Pass :=
  Cortex.heapApiLoweringPasses.takeWhile (·.name != Cortex.HeapExplicit.pass.name)

/-- The input of `HeapExplicit` on the heap-API route for a Laurel program. -/
meta def heInput (block : SourcedProgram) : IO (Option Cortex.UnorderedProgram) := do
  let laurelProgram ← translateLaurel block.program
  match Cortex.toCortex {} laurelProgram with
  | (none, _) => pure none
  | (some m, _) =>
    match Cortex.runPasses (Cortex.Cleanup.pass :: heBefore) (.unordered m) with
    | .ok (.unordered Γ) => pure (some Γ)
    | _ => pure none

/-- Every command of every body of `Γ` mapped by `f`. -/
meta def mapCmds (f : Cortex.IRCmd → Cortex.IRCmd) (Γ : Cortex.UnorderedProgram) :
    Cortex.UnorderedProgram :=
  Γ.mapProcedures fun p => { p with body := p.body.map fun b =>
    { b with cfg := { b.cfg with blocks := b.cfg.blocks.map fun (l, blk) =>
      (l, { blk with cmds := blk.cmds.map f }) } } }

/-- `HeapExplicit.run` on the input of `HeapExplicit` for a Laurel program, changed by `f`. -/
meta def heRun (f : Cortex.UnorderedProgram → Cortex.UnorderedProgram) (block : SourcedProgram) :
    IO Unit := do
  match ← heInput block with
  | none => IO.println "no input"
  | some Γ =>
    match Cortex.HeapExplicit.run (f Γ) with
    | .ok _ => IO.println "accepted"
    | .error e => IO.println s!"refused: {e}"

/-- The integer constant `n`. -/
meta def intE (n : Int) : Cortex.Expr := .const Core.coreLoc (.intConst n)

-- The program itself is accepted.
/-- info: accepted -/
#guard_msgs in
#eval heRun id <| #strata program Laurel;
composite Cell { var v: int }
procedure p()
  opaque
  modifies *
{
  var c: Cell := new Cell;
  c#v := 1;
  assert c#v == 1
};
#end

-- A field read whose receiver is no reference.
/--
info: refused: 'p': the receiver of a field access, the target of a `new` or a thrown value is not of a type that erases to `Ref`
-/
#guard_msgs in
#eval heRun (mapCmds fun
    | .readField x _ r md => .readField x (intE 0) r md
    | c => c) <| #strata program Laurel;
composite Cell { var v: int }
procedure p()
  opaque
  modifies *
{
  var c: Cell := new Cell;
  c#v := 1;
  assert c#v == 1
};
#end

-- A field of a type that erases to `Composite`.
/--
info: refused: a field has a type that erases to `Composite`; a field of a class type must erase to `Ref`
-/
#guard_msgs in
#eval heRun (fun Γ => { Γ with composites := Γ.composites.map fun c =>
    { c with fields := c.fields.map fun d => { d with ty := .forAll [] (.tcons "$AnyComposite" []) } } })
  <| #strata program Laurel;
composite Cell { var v: int }
procedure p()
  opaque
  modifies *
{
  var c: Cell := new Cell;
  assert true
};
#end

-- A class-typed local declared without a value and read on a path that does not write it: the
-- pass accepts it, as the declaration chooses an object of the class, which the constraint of the
-- class assumes allocated.
/--
info: accepted
-/
#guard_msgs in
#eval heRun id <| #strata program Laurel;
composite Cell { var v: int }
procedure p(b: bool)
  opaque
  modifies *
{
  var c: Cell;
  if b then { c := new Cell };
  assert c#v == 0
};
#end

-- A field whose name has a `.`, which a `new` initializes.
/--
info: refused: the name of the field 'Cell.v.w' contains `.`
-/
#guard_msgs in
#eval heRun (fun Γ => mapCmds (fun
    | .new x k [] md => .new x k [({ owner := k, field := "v.w" }, intE 0)] md
    | c => c) { Γ with composites := Γ.composites.map fun c =>
      { c with fields := c.fields.map fun d => { d with name := "v.w" } } })
  <| #strata program Laurel;
composite Cell { var v: int }
procedure p()
  opaque
  modifies *
{
  var c: Cell := new Cell;
  assert true
};
#end

-- A `new` whose initializers are out of the order of the fields.
/--
info: refused: 'p': the initializers of a `new` are not in the order of the fields of its class, or name a field whose name has a `.`
-/
#guard_msgs in
#eval heRun (mapCmds fun
    | .new x k [] md => .new x k [({ owner := k, field := "b" }, intE 1),
        ({ owner := k, field := "a" }, intE 2)] md
    | c => c) <| #strata program Laurel;
composite Pair { var a: int var b: int }
procedure p()
  opaque
  modifies *
{
  var c: Pair := new Pair;
  assert true
};
#end

-- The same initializers in the order of the fields are accepted.
/-- info: accepted -/
#guard_msgs in
#eval heRun (mapCmds fun
    | .new x k [] md => .new x k [({ owner := k, field := "a" }, intE 2),
        ({ owner := k, field := "b" }, intE 1)] md
    | c => c) <| #strata program Laurel;
composite Pair { var a: int var b: int }
procedure p()
  opaque
  modifies *
{
  var c: Pair := new Pair;
  assert true
};
#end
