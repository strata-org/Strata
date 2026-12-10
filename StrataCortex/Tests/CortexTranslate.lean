/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import StrataLaurel.Implementation
import StrataLaurel.Implementation.LaurelCompilationPipeline
import StrataCortex.Implementation.Pipeline
import StrataCortex.Implementation.Interpret

/-! # The Cortex translation of a Laurel program

The entry point `Cortex.translate` and its resolution: a program that uses the Stack is
resolved a second time after the stack is eliminated, with the same allowance for
constrained-type globals in an entry procedure. -/

open Strata

namespace Cortex.TranslateTest

open Strata.Laurel

/-- The locals `stk` and `stki` stand for Laurel's Stack, as in `EliminateStackTest`. -/
private def stackOf (name : Identifier) (source : FileRange) : Option Variable :=
  match name.text with
  | "stk" => some (.Stack none)
  | "stki" => some (.Stack (some ⟨.TInt, source⟩))
  | _ => none

private def toStack (program : LaurelProgram) : LaurelProgram :=
  let node (e : StmtExprMd) : StmtExprMd :=
    match e.val with
    | .Var (.Local name) => match stackOf name e.source with
      | some v => ⟨.Var v, e.source⟩
      | none => e
    | .Assign targets value =>
      ⟨.Assign (targets.map fun t => match t.val with
        | .Local name => match stackOf name t.source with
          | some v => ⟨v, t.source⟩
          | none => t
        | _ => t) value, e.source⟩
    | _ => e
  mapLaurelProgramProcedures (fun proc => mapProcedureM (m := Id) (mapStmtExpr node) proc) program

private def parse (source : String) : IO LaurelProgram :=
  return toStack (← (Strata.parseLaurelText "<cortex-translate-test>" source : IO LaurelProgram))

private def printMessages (ms : List Message) : IO Unit := do
  for m in ms do IO.println s!"{m.fileRange.range.start.byteIdx}: {m.message}"

/-- An entry procedure that reads a constrained-type global through the stack. -/
private def stackGlobal := "
constrained small = x: int where 0 <= x && x < 10 witness 0
var c: small := 3

procedure main() entry
  opaque
{
    stki := 1;
    c := c + stk;
    assert c == 4
};
"

/-- info: resolved -/
#guard_msgs in
#eval show IO Unit from do
  match Cortex.resolveLaurel {} (← parse stackGlobal) with
  | .ok _ => IO.println "resolved"
  | .error ms => printMessages ms

/-- info: Core type checking succeeded. -/
#guard_msgs in
#eval show IO Unit from do
  let (core?, ms) := Cortex.translate {} (← parse stackGlobal)
  printMessages ms
  let some core := core? | IO.println "not translated"
  match Core.typeCheck .quiet core with
  | .error e => IO.println s!"Core type checking failed: {e}"
  | .ok _ => IO.println "Core type checking succeeded."

#guard_msgs in
#eval show IO Unit from do
  match Cortex.interpretEntries (← parse stackGlobal) with
  | .error e => IO.println s!"error: {e}"
  | .ok outcome =>
    printMessages outcome.diagnostics.toList
    for (name, reason) in outcome.errors do IO.println s!"error: '{name}': {reason}"

/-- A stack value read from an array element keeps the value it had when it was pushed,
    across a later call that writes the element: Java's `int r = a[0] + bump(a)`. -/
private def stackReadBeforeArrayWrite := "
procedure bump(a: Array<int>)
  opaque
  modifies *
{
    a[0] := 5
};

procedure main() entry
  opaque
  modifies *
{
    var a: Array<int> := new Array<int>(1);
    stki := a[0];
    bump(a);
    var r: int := stki;
    assert r == 0
};
"

/-- info: passed -/
#guard_msgs in
#eval show IO Unit from do
  match Cortex.interpretEntries (← parse stackReadBeforeArrayWrite) with
  | .error e => IO.println s!"error: {e}"
  | .ok outcome =>
    if outcome.diagnostics.isEmpty && outcome.errors.isEmpty then IO.println "passed"
    printMessages outcome.diagnostics.toList
    for (name, reason) in outcome.errors do IO.println s!"error: '{name}': {reason}"

/-- The same, when the element is read by a call: a procedure that reads an array it is given
    reads the heap, so the stack value of the call is not read after the write. -/
private def stackCallReadBeforeArrayWrite := "
procedure get(a: Array<int>) returns (r: int)
{
    a[0]
};

procedure bump(a: Array<int>)
  opaque
  modifies *
{
    a[0] := 5
};

procedure main() entry
  opaque
  modifies *
{
    var a: Array<int> := new Array<int>(1);
    stki := get(a);
    bump(a);
    var r: int := stki;
    assert r == 0
};
"

/-- info: passed -/
#guard_msgs in
#eval show IO Unit from do
  match Cortex.interpretEntries (← parse stackCallReadBeforeArrayWrite) with
  | .error e => IO.println s!"error: {e}"
  | .ok outcome =>
    if outcome.diagnostics.isEmpty && outcome.errors.isEmpty then IO.println "passed"
    printMessages outcome.diagnostics.toList
    for (name, reason) in outcome.errors do IO.println s!"error: '{name}': {reason}"

/-- A procedure with a `float64` parameter, a type the translation to Core does not support. -/
private def float64Param := "
procedure q(f: float64)
  opaque
{
    assert false
};
"

-- The translation refuses a program with a type it cannot translate, with the diagnostic of the
-- type translation, rather than giving the type `LaurelResolutionErrorPlaceholder`.
/--
info: refused
16: float64 not supported in native mode (no distinct Core float64 sort)
-/
#guard_msgs in
#eval show IO Unit from do
  let (m?, ms) := Cortex.toCortex {} (← parse float64Param)
  IO.println (if m?.isSome then "translated" else "refused")
  printMessages ms

/-- The type annotations of the occurrences of the variable `x` in `e`. -/
private partial def varAnns (x : String) : Cortex.Expr → List String
  | .fvar _ y ty => if y.name == x then [match ty with | some t => toString (Std.format t) | none => "none"] else []
  | .app _ a b | .eq _ a b => varAnns x a ++ varAnns x b
  | .ite _ c t e => varAnns x c ++ varAnns x t ++ varAnns x e
  | .abs _ _ _ b => varAnns x b
  | .quant _ _ _ _ tr b => varAnns x tr ++ varAnns x b
  | _ => []

/-- A constrained type, read by a parameter and by its own constraint. -/
private def constrainedParam := "
constrained small = x: int where 0 <= x && x < 10 witness 0

procedure p(a: small) returns (r: bool)
  opaque
{
    r := a < 10
};
"

-- A constrained type is translated without a diagnostic: its binder is typed at its base type,
-- and a variable of the constrained type at the constrained type.
/--
info: translated
[int, int]
-/
#guard_msgs in
#eval show IO Unit from do
  let (m?, ms) := Cortex.toCortex {} (← parse constrainedParam)
  printMessages ms
  let some m := m? | IO.println "refused"
  IO.println "translated"
  for c in m.constrained do
    if c.name == "small" then IO.println (varAnns "x" c.constraint)

/-- Translate `src` to Cortex and print whether it is translated, and the messages. -/
private def report (src : String) : IO Unit := do
  let (m?, ms) := Cortex.toCortex {} (← parse src)
  IO.println (if m?.isSome then "translated" else "refused")
  printMessages ms

-- A type alias, of a local, a parameter, a constrained type's base and a composite, is unfolded.
/-- info: translated -/
#guard_msgs in
#eval report "
type MyInt = int
constrained small = x: MyInt where 0 <= x witness 0
composite Pt { var x: MyInt }
type P = Pt
procedure q(a: MyInt, b: small, c: P) returns (r: MyInt)
  opaque
{
    var y: MyInt := a;
    assert forall(z: MyInt) => z == z;
    r := y + b
};
"

-- A composite or a datatype with a `float64` field that no translated procedure mentions does
-- not make the program refused; one that a translated procedure mentions does.
/-- info: translated -/
#guard_msgs in
#eval report "
composite Unused { var f: float64 }
datatype FBox { MkF(v: float64) }
procedure main() entry opaque { assert true };
"

/--
info: refused
25: float64 not supported in native mode (no distinct Core float64 sort)
-/
#guard_msgs in
#eval report "
composite Used { var f: float64 }
procedure main() entry opaque modifies * { var u: Used := new Used; assert true };
"

-- A composite type that resolution writes as the type argument of an implicit cast it inserts,
-- here `$nullableRefValue` from `NullableRef<C>` to `C` at an argument and at a field, is kept.
/-- info: translated -/
#guard_msgs in
#eval report "
composite C { var x: int }
composite Holder { var held: C }
procedure take(c: C) opaque { };
procedure nullArgument() entry opaque { take(Null()) };
procedure nullField() entry opaque modifies * { var h: Holder := new Holder; h#held := Null() };
"

-- An alias as an array element type, of a local, an allocation and a composite field, is
-- unfolded.
/-- info: translated -/
#guard_msgs in
#eval report "
type MyInt = int
composite Box { var items: Array<MyInt> }
procedure main() entry opaque modifies * {
    var a: Array<MyInt> := new Array<MyInt>(2);
    a[0] := 1;
    assert a[0] == 1;
    var b: Box := new Box;
    b#items := a
};
"

-- An alias named like a type parameter of the prelude, or of a datatype, leaves the parameter
-- alone.
/-- info: translated -/
#guard_msgs in
#eval report "
type T = int
type Val = int
datatype Box<Val> { MkBox(v: Val) }
procedure main() entry opaque { var b: Box<bool> := MkBox(true); assert true };
"

-- An alias is checked before it is unfolded, even when no type reads it.
/--
info: refused
6: type 'A' is defined in terms of itself
17: type 'B' is defined in terms of itself
-/
#guard_msgs in
#eval report "
type A = B
type B = A
procedure main() entry opaque { assert true };
"

-- A `catch` binding that resolution leaves untyped is read at the type of a raised value.
/--
info: translated
83: the `catch` clause(s) of this `try` can never fire: no exception type could be determined for the `try` body, so they are discarded and the body is verified as if no handler were present
-/
#guard_msgs in
#eval report "
composite MyError {}
procedure main()
  entry
  opaque
{
    var y: int := 0;
    try { y := 1 } catch e { assert e == e };
    assert y == 1
};
"

-- An expression diagnostic is reported once.
#guard_msgs (drop info) in
#eval show IO Unit from do
  let (_, ms) := Cortex.toCortex {} (← parse "
procedure p() returns (r: int)
  opaque
{
    var y: int := 1;
    assert old(y) == 1;
    r := y
};
")
  let errs := ms.filter (·.kind != .warning)
  unless errs.length == 1 do throw (IO.userError s!"{errs.length} errors")

-- A hole is typed from its context.
/-- info: translated -/
#guard_msgs in
#eval report "
procedure main()
  entry
  opaque
{
    var y: int := <??> + 1;
    y := <??> * 2;
    var b: bool := true;
    var z: int := if b then <??> else <?>;
    assert true
};
"

-- A hole typed from its context at a datatype, as the argument of a call and of a tester.
/-- info: translated -/
#guard_msgs in
#eval report "
datatype IntList { Nil(), Cons(head: int, tail: IntList) }
procedure len(l: IntList) returns (r: int) opaque { r := 0 };
procedure main() entry opaque {
    var n: int := len(<?>);
    var b: bool := IntList..isCons(<?>);
    assert n == 0
};
"

-- A coroutine is refused: the translation to Cortex does not translate coroutines.
#guard_msgs (drop info) in
#eval show IO Unit from do
  let (m?, ms) := Cortex.toCortex {} (← parse "
coroutine tiny() yields (x: int)
  modifies *
{
  x := 1;
  yield
};
procedure main() entry opaque modifies * { var co: tiny := tiny(); resume(co) };
")
  if m?.isSome then throw (IO.userError "translated")
  unless ms.any (·.message == "Cortex does not support the coroutine 'tiny'") do
    throw (IO.userError s!"{ms.map (·.message)}")

-- Holes typed from their contexts inside a `try` body and a handler, and a hole that
-- resolution types at an array element, which a later typing of the other holes keeps.
/-- info: translated -/
#guard_msgs in
#eval report "
composite ArithError {}
procedure main() entry opaque modifies * {
    var y: int := 0;
    try {
      var z: int := <??> + 1;
      var x: ArithError := new ArithError;
      throw x
    } catch e { y := <??> + 1 };
    var a: Array<int> := new Array<int>(3);
    a[1] := <??>;
    assert a#length() == 3
};
"

-- A hole typed from its context in the guard of a `catch` clause.
/-- info: translated -/
#guard_msgs in
#eval report "
composite ArithError {}
procedure main() entry opaque modifies * {
    var y: int := 0;
    try {
      var x: ArithError := new ArithError;
      throw x
    } catch e when <??> + 1 > 0 { y := 1 };
    assert true
};
"

-- A coroutine that no entry reaches is left out, as any procedure that no entry reaches.
/-- info: translated -/
#guard_msgs in
#eval report "
coroutine tiny() yields (x: int) modifies * { x := 1; yield };
procedure main() entry opaque { assert true };
"

-- An untyped nondeterministic hole has no type, which the Laurel route also refuses.
/--
info: refused
50: cannot translate Unknown type to Core
50: cannot translate Unknown type to Core
50: cannot translate Unknown type to Core
-/
#guard_msgs in
#eval report "
procedure main()
  entry
  opaque
{
    var x := <??>;
    assert true
};
"

/-- A program that uses the stack, with more temporaries than the locals the elimination of the
    stack declares: the translation's temporaries take ids that no definition of the program
    has, so the constrained and composite types read after them are still resolved. -/
private def manyTemps : String :=
  let reads := String.intercalate "\n" ((List.range 100).map fun k => s!"    var r{k}: int := a[0];")
  "
constrained small = x: int where 0 <= x witness 0
composite Oops {}
procedure main() entry
  opaque
  modifies *
{
    var a: Array<int> := new Array<int>(2);
    stki := 1;
    var n: int := stki;
" ++ reads ++ "
    var b: small := 1;
    var o: Oops := new Oops;
    assert b == 1
};
"

/-- info: translated -/
#guard_msgs in
#eval report manyTemps

/-- A handler that stores a `catch` binding that resolution leaves untyped in the stack, and a
    block that copies the stored value, directly and through a conditional: the stack slot and
    the copies hold the raised value. -/
private def raisedThroughStack := "
composite Oops {}
procedure main() entry
  opaque
{
    var y: int := 0;
    var c: bool := true;
    try { y := 1 } catch e { stk := e; goto h };
    assert y == 1;
    exit done;
    { var t := stk; var u := if c then t else t; assert true } h
} done;
"

/-- info: passed -/
#guard_msgs in
#eval show IO Unit from do
  match Cortex.interpretEntries (← parse raisedThroughStack) with
  | .error e => IO.println s!"error: {e}"
  | .ok outcome =>
    if outcome.diagnostics.isEmpty && outcome.errors.isEmpty then IO.println "passed"
    printMessages outcome.diagnostics.toList
    for (name, reason) in outcome.errors do IO.println s!"error: '{name}': {reason}"

-- A hole as the last statement of a `try` body, a handler or a `finally` block is typed from its
-- context, which resolution checks against no type.
/--
info: translated
84: the `catch` clause(s) of this `try` can never fire: no exception type could be determined for the `try` body, so they are discarded and the body is verified as if no handler were present
-/
#guard_msgs in
#eval report "
composite E {}
procedure main() entry opaque modifies * {
    var y: int := 0;
    try { var x: E := new E; y := 1; <??> } catch e { y := 2; <?> } finally { <?> };
    assert true
};
"

-- A hole that has no context, in a procedure that no entry reaches, is left out with it.
/-- info: translated -/
#guard_msgs in
#eval report "
procedure unused() opaque modifies * { throw <?> };
procedure main() entry opaque { assert true };
"

-- A coroutine used only as a type is refused as a coroutine.
/--
info: refused
115: Cortex does not support the coroutine 'tiny'
-/
#guard_msgs in
#eval report "
coroutine tiny() yields (x: int) modifies * { x := 1; yield };
procedure main() entry opaque modifies * { var co: tiny := <?>; resume(co) };
"

-- A local declared with a hole of no type and assigned an untyped `catch` binding holds the
-- raised value.
/--
info: translated
95: the `catch` clause(s) of this `try` can never fire: no exception type could be determined for the `try` body, so they are discarded and the body is verified as if no handler were present
-/
#guard_msgs in
#eval report "
composite Oops {}
procedure main() entry opaque {
    var y: int := 0;
    var t := <??>;
    try { y := 1 } catch e { t := e };
    assert y == 1
};
"

/-- `raisedThroughStack` with copies of the stored value that `body` makes in the later block. -/
private def raisedCopies (body : String) := s!"
composite Oops \{}
procedure main() entry
  opaque
\{
    var y: int := 0;
    var c: bool := true;
    try \{ y := 1 } catch e \{ stk := e; goto h };
    assert y == 1;
    exit done;
    \{ var t := stk; {body}; assert true } h
} done;
"

/-- Interpret `src` on the Cortex route and print whether it passed, or the error. -/
private def interpretReport (src : String) : IO Unit := do
  match Cortex.interpretEntries (← parse src) with
  | .error e => IO.println s!"error: {e}"
  | .ok outcome =>
    if outcome.diagnostics.isEmpty && outcome.errors.isEmpty then IO.println "passed"
    printMessages outcome.diagnostics.toList
    for (name, reason) in outcome.errors do IO.println s!"error: '{name}': {reason}"

-- A copy re-assigned through itself, and a copy through a labelled block, hold the raised value.
/-- info: passed -/
#guard_msgs in
#eval do interpretReport (raisedCopies "var u := t; u := if c then u else t; var w := { u } lb")

-- A copy also assigned a value that is not a raised value keeps `Unknown`, and is refused.
/--
info: error: Laurel to Cortex translation failed: [cannot translate Unknown type to Core, cannot translate Unknown type to Core]
-/
#guard_msgs in
#eval do interpretReport (raisedCopies "var u := t; u := if c then u else 3")

/-- A Laurel program whose datatypes `A` and `B` refer to each other, and whose datatype `Wrap`
refers to `Inner`, declared after it. -/
private def datatypeRefs := "
datatype A { MkA(b: B), NilA() }
datatype B { MkB(a: A) }
datatype Wrap { W(t: Inner) }
datatype Inner { I(n: int) }

procedure p()
  opaque
{
    var x: A := NilA();
    var y: B := MkB(x);
    var w: Wrap := W(I(1));
    assert B..isMkB(y)
};
"

-- The type checker on the route to Core registers the datatypes by groups of mutually
-- recursive ones, in dependency order, so it accepts both references.
/-- info: Core type checking succeeded. -/
#guard_msgs in
#eval show IO Unit from do
  let (core?, ms) := Cortex.translate {} (← parse datatypeRefs)
  printMessages ms
  let some core := core? | IO.println "not translated"
  match Core.typeCheck .quiet core with
  | .error e => IO.println s!"Core type checking failed: {e}"
  | .ok _ => IO.println "Core type checking succeeded."

/-- Mutually recursive datatypes `A` and `B` and a forward reference from `Wrap` to `Inner`, in an
entry procedure for the interpreter. Each datatype has a constructor the interpreter can build a
default value from. -/
private def datatypeRefsEntry := "
datatype A { MkA(b: B), NilA() }
datatype B { MkB(a: A), NilB() }
datatype Wrap { W(t: Inner), NoW() }
datatype Inner { I(n: int) }

procedure p() entry
  opaque
{
    var x: A := NilA();
    var y: B := MkB(x);
    var w: Wrap := W(I(1));
    assert B..isMkB(y)
};
"

-- The interpreter registers the datatypes by the same groups as its type checker, so it runs
-- the program over mutually recursive datatypes and a forward reference, and the assertion
-- holds.
#guard_msgs in
#eval show IO Unit from do
  match Cortex.interpretEntries (← parse datatypeRefsEntry) with
  | .error e => IO.println s!"error: {e}"
  | .ok outcome =>
    printMessages outcome.diagnostics.toList
    for (name, reason) in outcome.errors do IO.println s!"stopped: '{name}': {reason}"

-- A datatype declared twice is refused by the type checker, on the route to Core and on the
-- interpreter route, and by the factories of the interpreter and of the direct interpreter:
-- `A` of `datatypeRefsEntry`, declared a second time.
/--
info: route to Core: TypeCheck: datatype A is declared twice
interpreter: datatype A is declared twice
interpreter factory: datatype A is declared twice
direct interpreter factory: datatype A is declared twice
-/
#guard_msgs in
#eval show IO Unit from do
  let (some m, _) := Cortex.toCortex {} (← parse datatypeRefsEntry) | IO.println "not translated"
  let m := { m with datatypes := m.datatypes ++ m.datatypes.filter (·.name == "A") }
  match Cortex.toCoreProgram m with
  | .error e => IO.println s!"route to Core: {e}"
  | .ok _ => IO.println "route to Core: accepted"
  match Cortex.TypeCheck.run .lowered m with
  | .error e => IO.println s!"interpreter: {e}"
  | .ok _ => IO.println "interpreter: accepted"
  match Cortex.Interp.programFactory m with
  | .error e => IO.println s!"interpreter factory: {e.message}"
  | .ok _ => IO.println "interpreter factory: accepted"
  match Cortex.DirectInterp.programFactory m with
  | .error e => IO.println s!"direct interpreter factory: {e.message}"
  | .ok _ => IO.println "direct interpreter factory: accepted"

/-- A generic procedure `q` that calls the generic `f` with an argument built from its own `x : T`;
`f`'s type variable is also named `T`. -/
private def genericCall := "
datatype Option<T> { Nothing(), Some(value: T) }
procedure f<T>(x: T) returns (r: T) opaque { r := x };
procedure q<T>(x: T) returns (r: bool) opaque { var b: bool := f(Option..isSome(Some(x))); r := b };
"

/-- The operators of the body of the procedure `name` of `m` after the type checker, each with its
annotation. -/
private partial def annotatedOps : Lambda.LExpr Core.CoreLParams.mono → List String
  | .op _ o ty => [s!"{o.name} : {(ty.map fun t => toString (Std.format t)).getD "none"}"]
  | .app _ a b | .eq _ a b => annotatedOps a ++ annotatedOps b
  | .ite _ c t e => annotatedOps c ++ annotatedOps t ++ annotatedOps e
  | .abs _ _ _ b => annotatedOps b
  | .quant _ _ _ _ tr b => annotatedOps tr ++ annotatedOps b
  | _ => []

-- The checker renames the callee's type variables before it unifies its inputs with the
-- arguments, so `f`'s `T` does not capture `q`'s: `Some` is typed over `q`'s `T`.
/--
info: Option..isSome : (arrow (Option T) bool)
Some : (arrow T (Option T))
-/
#guard_msgs in
#eval show IO Unit from do
  let (some m, _) := Cortex.toCortex {} (← parse genericCall) | IO.println "not translated"
  let q ← IO.ofExcept (Cortex.TypeCheck.run .lowered m)
  for pr in q.procedures do
    if pr.name == "q" then
      for (_, blk) in (pr.body.map (·.cfg.blocks)).getD [] do
        for c in blk.cmds do
          for e in Cortex.LowerGlobals.cmdExprs c do
            for o in annotatedOps e do IO.println o

/-- The operators of the body of `q` in `src` after the type checker, each with its annotation. -/
private def qOps (src : String) : IO Unit := do
  let (some m, _) := Cortex.toCortex {} (← parse src) | IO.println "not translated"
  let p ← IO.ofExcept (Cortex.TypeCheck.run .lowered m)
  for pr in p.procedures do
    if pr.name == "q" then
      for (_, blk) in (pr.body.map (·.cfg.blocks)).getD [] do
        for c in blk.cmds do
          for e in Cortex.LowerGlobals.cmdExprs c do
            for o in annotatedOps e do IO.println o

-- An argument of the type `Option<T>` of `q`'s `T`, passed to an input of the type `Option<T>` of
-- `f`'s `T`: the callee's type variable is bound to the caller's `T`, not the reverse.
/-- info: Some : (arrow T (Option T)) -/
#guard_msgs in
#eval qOps "
datatype Option<T> { Nothing(), Some(value: T) }
procedure f<T>(y: Option<T>) returns (r: bool) opaque { r := true };
procedure q<T>(x: T) returns (r: bool) opaque { var b: bool := f(Some(x)); r := b };
"

-- An argument of the type `Option<T>` of `q`'s `T`, passed to an input of `f`'s bare `T`.
/-- info: Some : (arrow T (Option T)) -/
#guard_msgs in
#eval qOps "
datatype Option<T> { Nothing(), Some(value: T) }
procedure f<T>(y: T) returns (r: bool) opaque { r := true };
procedure q<T>(x: T) returns (r: bool) opaque { var b: bool := f(Some(x)); r := b };
"

/-- A procedure with a variable `x`. -/
private def tempNamed (x : String) := s!"
procedure main() entry
  opaque
\{
    var {x}: int := 1;
    assert {x} == 1
};
"

-- A Laurel program cannot name a variable like a temporary of the Cortex translation (`$c1`):
-- Laurel's resolution refuses every declared name that starts with `$`
-- (`validateNoDollarNames`). The same program with the variable `y` translates.
/--
info: 43: variable name '$c1' may not start with '$': that namespace is reserved for compiler-generated names
refused
translated
-/
#guard_msgs in
#eval show IO Unit from do
  for x in ["$c1", "y"] do
    match Cortex.toCortex {} (← parse (tempNamed x)) with
    | (some _, _) => IO.println "translated"
    | (none, ms) => printMessages ms; IO.println "refused"

end Cortex.TranslateTest
