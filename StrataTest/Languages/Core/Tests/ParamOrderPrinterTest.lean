/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import Strata.Languages.Core.DDMTransform.ASTtoCST
import Strata.Transform.CoreTypeCheckBody
import StrataTest.Languages.Core.Tests.ReparseTestUtils

/-! # Printing procedure parameters in an order that reads back

A procedure's inputs are its in and inout parameters and its outputs its out and inout ones, each
in declaration order. The printer orders the parameters so that the printed text reads back with
the same inputs and the same outputs, which matters to callers: a call lists its out and inout
arguments in the order of the callee's outputs. Of an input and an output of one name and two
types, the parser gives a reference to the name the type of the one declared last, so the printer
declares last the one whose type the references carry. The parser reads a parameter's type with the
parameters before it in scope, so a parameter named like a type or type variable is printed after
those whose types name it. Each program below is parsed, type-checked for some, and printed. Unless
the printer reports an error, the text reads back. Each procedure keeps its parameters. In a parsed
program that type-checks, the procedures also keep the types of the variables they refer to. A
program that type-checks before printing also type-checks after reading back. -/

open Lambda Core Strata
open Strata.Test.CoreReparse (parseAndTranslate withoutErrorBlock)

namespace Strata.Test.ParamOrderPrinter

/-- The name, inputs and outputs of each procedure in `p`. -/
private def headers (p : Core.Program) :
    List (CoreIdent × @LMonoTySignature Unit × @LMonoTySignature Unit) :=
  p.decls.filterMap fun
    | .proc proc _ => some (proc.header.name, proc.header.inputs, proc.header.outputs)
    | _ => none

/-- The variables each procedure in `p` refers to in its contract and body, with their types. -/
private def references (p : Core.Program) : List (List (CoreIdent × Option LMonoTy)) :=
  p.decls.filterMap fun
    | .proc proc _ => some (procCollect LExpr.freeVars (fun _ => []) proc)
    | _ => none

/-- The program `src` parses to. -/
private def parsed (src : String) : IO Core.Program := do
  match ← parseAndTranslate src with
  | .ok p => pure p
  | .error e => throw (IO.userError s!"source does not parse: {e}")

/-- Prints `p` and reports the printed text. Unless the printer reports an error, reads the text
    back and reports whether every procedure has the same inputs and outputs and refers to
    variables of the same types, and whether the program type-checks before printing and after
    reading back; with `showTypes`, the types of the references before and after. -/
private def printAndRereadProgram (p : Core.Program) (showTypes := false) : IO Unit := do
  let printed := (Core.formatProgram p).pretty
  IO.println printed
  if withoutErrorBlock printed != printed then return
  match ← parseAndTranslate printed with
  | .error e => IO.println s!"does not read back: {e}"
  | .ok p' =>
    IO.println s!"same parameters: {headers p' == headers p}"
    IO.println s!"same references: {references p' == references p}"
    if showTypes then
      let types (p : Core.Program) := (references p).map (·.map fun (_, ty) => Std.format ty)
      IO.println s!"reference types before: {types p}, after: {types p'}"
    let check (p : Core.Program) := match Core.typeCheck .quiet p with
      | .ok _ => "type checks"
      | .error e => s!"type error: {e.message}"
    IO.println s!"before printing: {check p}"
    IO.println s!"after reading back: {check p'}"

/-- `printAndRereadProgram` of the program `src` parses to, type-checked first if `typed`. -/
private def printAndReread (src : String) (typed := false) : IO Unit := do
  let p ← parsed src
  let p ← if typed then match Core.typeCheck .quiet p with
      | .ok q => pure q
      | .error e => throw (IO.userError s!"source does not type-check: {e.message}")
    else pure p
  printAndRereadProgram p

-- An out parameter before an inout one, and a caller whose arguments follow that order.
/--
info: program Core;

procedure q (out a : int, inout b : bool, c : int)
;
procedure r (out x : int, out y : bool)
{
  y := false;
  call q(out x, inout y, 0);
};

same parameters: true
same references: true
before printing: type checks
after reading back: type checks
-/
#guard_msgs in
#eval printAndReread "program Core;

procedure q (out a : int, inout b : bool, c : int);
procedure r (out x : int, out y : bool)
{
  y := false;
  call q(out x, inout y, 0);
};
"

-- In and inout parameters only.
/--
info: program Core;

procedure p (inout a : int, b : int, inout c : int)
{
  a := b;
};

same parameters: true
same references: true
before printing: type checks
after reading back: type checks
-/
#guard_msgs in
#eval printAndReread "program Core;

procedure p (inout a : int, b : int, inout c : int)
{
  a := b;
};
"

-- Out parameters only.
/--
info: program Core;

procedure o (out a : int, out b : int)
{
  a := 0;
};

same parameters: true
same references: true
before printing: type checks
after reading back: type checks
-/
#guard_msgs in
#eval printAndReread "program Core;

procedure o (out a : int, out b : int)
{
  a := 0;
};
"

-- An input and an output of each of two names, in different orders among the inputs and the
-- outputs: no inout parameters read back as them, so they are printed apart.
/--
info: program Core;

procedure p (a : int, b : bool, out b : bool, out a : int)
{
  a := 0;
  b := false;
};

same parameters: true
same references: true
before printing: type checks
after reading back: type checks
-/
#guard_msgs in
#eval printAndReread "program Core;

procedure p (a : int, b : bool, out b : bool, out a : int)
{
  a := 0;
  b := false;
};
"

-- An input and an output of one name whose types differ, if only by an alias: an inout parameter
-- would read back with the input's type as the output's, so they are printed apart too. The
-- references to `x` carry the type of the output, declared last, so it is printed last.
/--
info: program Core;

type MyInt := int;
procedure P (x : MyInt, out x : int)
spec {
  ensures [P_ensures_0]: x == old x;
  } {
  x := x;
};

same parameters: true
same references: true
before printing: type checks
after reading back: type checks
-/
#guard_msgs in
#eval printAndReread "program Core;

type MyInt := int;
procedure P (x : MyInt, out x : int)
spec {
  ensures x == old x;
}
{
  x := x;
};
"

-- As above, type-checked first: the type checker gives both parameters and every reference the
-- type `int`, so the two read back as one inout parameter.
/--
info: program Core;

type MyInt := int;
procedure P (inout x : int)
spec {
  ensures [P_ensures_0]: x == old x;
  } {
  x := x;
};

same parameters: true
same references: true
before printing: type checks
after reading back: type checks
-/
#guard_msgs in
#eval printAndReread (typed := true) "program Core;

type MyInt := int;
procedure P (x : MyInt, out x : int)
spec {
  ensures x == old x;
}
{
  x := x;
};
"

-- As above, with the input declared last: the references to `x`, under `old` in the contract and
-- plainly in the body, carry the input's type, so the input is printed last.
/--
info: program Core;

type I := int;
procedure P (out x : int, x : I)
spec {
  ensures [P_ensures_0]: old x == old x;
  } {
  assume [assume_0]: x == x;
};

same parameters: true
same references: true
before printing: type checks
after reading back: type checks
-/
#guard_msgs in
#eval printAndReread "program Core;

type I := int;
procedure P (out x : int, x : I)
spec {
  ensures old x == old x;
} {
  assume x == x;
};
"

-- As above, type-checked first.
/--
info: program Core;

type I := int;
procedure P (inout x : int)
spec {
  ensures [P_ensures_0]: old x == old x;
  } {
  assume [assume_0]: x == x;
};

same parameters: true
same references: true
before printing: type checks
after reading back: type checks
-/
#guard_msgs in
#eval printAndReread (typed := true) "program Core;

type I := int;
procedure P (out x : int, x : I)
spec {
  ensures old x == old x;
} {
  assume x == x;
};
"

-- As above, with a local named `old old x`: it is not a reference to `x`, so the references to
-- `x` and `old x`, which carry the input's type, still put the input last.
/--
info: program Core;

type I := int;
procedure P (out x : int, x : I)
spec {
  ensures [P_ensures_0]: x == old x;
  } {
  var |old old x| : bool := true;
  assume [assume_0]: |old old x|;
};

same parameters: true
same references: true
before printing: type checks
after reading back: type checks
-/
#guard_msgs in
#eval printAndReread "program Core;

type I := int;
procedure P (out x : int, x : I)
spec {
  ensures x == old x;
} {
  var |old old x| : bool := true;
  assume |old old x|;
};
"

-- An assignment `m := m[0 := 1]` prints as `m[0] := 1`, which reads back with the map typed as
-- the parameter of its name declared last, here the input.
/--
info: program Core;

type M := Map int int;
procedure P (out m : Map int int, m : M)
{
  m[0] := 1;
};

same parameters: true
same references: true
before printing: type checks
after reading back: type checks
-/
#guard_msgs in
#eval printAndReread "program Core;

type M := Map int int;
procedure P (out m : Map int int, m : M)
{
  m := m[0 := 1];
};
"

-- As above, type-checked first.
/--
info: program Core;

type M := Map int int;
procedure P (inout m : Map int int)
{
  m[0] := 1;
};

same parameters: true
same references: true
before printing: type checks
after reading back: type checks
-/
#guard_msgs in
#eval printAndReread (typed := true) "program Core;

type M := Map int int;
procedure P (out m : Map int int, m : M)
{
  m := m[0 := 1];
};
"

-- An input and an output of one name and two types in `spec separation(h)`: the whole-heap
-- postcondition reads the requires clauses with `x` at its entry value, as it reads an inout
-- parameter, so the procedure reads back with the same references.
/--
info: program Core;

datatype Option (a : Type) {
  None(),
  Some(val : a)
};
type I := int;
procedure P (h : Map int (Option int), out h : Map int (Option int), out x : int, x : I)
spec separation(h) {
  requires [P_requires_0]: x == 0;
  ensures [P_ensures_1]: true;
  } {
  x := 1;
};

same parameters: true
same references: true
before printing: type checks
after reading back: type checks
-/
#guard_msgs in
#eval printAndReread "program Core;

datatype Option (a : Type) { None(), Some(val : a) };
type I := int;
procedure P (inout h : Map int (Option int), out x : int, x : I)
spec separation(h) {
  requires x == 0;
  ensures true;
}
{
  x := 1;
};
"

-- As above, type-checked first.
/--
info: program Core;

datatype Option (a : Type) {
  None(),
  Some(val : a)
};
type I := int;
procedure P (inout h : Map int (Option int), inout x : int)
spec separation(h) {
  requires [P_requires_0]: x == 0;
  ensures [P_ensures_1]: true;
  } {
  x := 1;
};

same parameters: true
same references: true
before printing: type checks
after reading back: type checks
-/
#guard_msgs in
#eval printAndReread (typed := true) "program Core;

datatype Option (a : Type) { None(), Some(val : a) };
type I := int;
procedure P (inout h : Map int (Option int), out x : int, x : I)
spec separation(h) {
  requires x == 0;
  ensures true;
}
{
  x := 1;
};
"

-- An input and an output of one name whose types differ after alias resolution: the type checker
-- rejects the program, before printing and after reading back, which keeps the parameters and the
-- type of the references.
/--
info: program Core;

procedure P (out x : int, x : bool)
{
  assume [assume_0]: x;
};

same parameters: true
same references: true
before printing: type error: Procedure 'P': in-out parameter 'x' has type bool as an input and type int as an output
after reading back: type error: Procedure 'P': in-out parameter 'x' has type bool as an input and type int as an output
-/
#guard_msgs in
#eval printAndReread "program Core;

procedure P (out x : int, x : bool)
{
  assume x;
};
"

-- As above, with the name unused: the inputs are printed first.
/--
info: program Core;

procedure P (x : bool, out x : int)
{
  assume [assume_0]: true;
};

same parameters: true
same references: true
before printing: type error: Procedure 'P': in-out parameter 'x' has type bool as an input and type int as an output
after reading back: type error: Procedure 'P': in-out parameter 'x' has type bool as an input and type int as an output
-/
#guard_msgs in
#eval printAndReread "program Core;

procedure P (out x : int, x : bool)
{
  assume true;
};
"

-- A local named like an input and an output of two types: the references to the name carry the
-- input's type before the local and the local's after it. The type checker rejects the local,
-- before printing and after reading back; the references before it read back with the type of
-- the parameter printed last, and those after it with the local's.
/--
info: program Core;

type I := int;
procedure P (x : I, out x : int)
{
  assume [assume_0]: x == x;
  var x : int := 0;
  assume [assume_1]: x == x;
};

same parameters: true
same references: false
before printing: type error: Procedure 'P': Variable x of type int already in context.
after reading back: type error: Procedure 'P': Variable x of type int already in context.
-/
#guard_msgs in
#eval printAndReread "program Core;

type I := int;
procedure P (out x : int, x : I)
{
  assume x == x;
  var x : int := 0;
  assume x == x;
};
"

/-- The program of `a`, with the body of its last procedure followed by that of the last
    procedure of `b`. -/
private def withBodies (a b : String) : IO Core.Program := do
  let p ← parsed a
  let q ← parsed b
  match p.decls.getLast?, q.decls.getLast? with
  | some (.proc f md), some (.proc g _) => match f.body, g.body with
    | .structured fs o, .structured gs _ =>
      return { decls := p.decls.dropLast ++ [.proc { f with body := .structured (fs ++ gs) o } md] }
    | _, _ => throw (IO.userError "a body is not structured")
  | _, _ => throw (IO.userError "no procedure")

-- A procedure built with references to `x` of both its types, which no parsed program that
-- type-checks has: one of `x : I` declared last, and one of `out x : int` declared last. They read
-- back with the type of the parameter printed last, here the output.
/--
info: program Core;

type I := int;
procedure P (x : I, out x : int)
{
  assume [assume_0]: x == x;
  assume [assume_0]: x == x;
};

same parameters: true
same references: false
reference types before: [[some I, some I, some int, some int]], after: [[some int, some int, some int, some int]]
before printing: type checks
after reading back: type checks
-/
#guard_msgs in
#eval do
  printAndRereadProgram (showTypes := true) (← withBodies
    "program Core;\n\ntype I := int;\nprocedure P (out x : int, x : I) { assume x == x; };\n"
    "program Core;\n\ntype I := int;\nprocedure P (x : I, out x : int) { assume x == x; };\n")

-- A parameter named like a type, `Ref`, which the inout parameter would declare before the type of
-- `x` names it: the parser would read that `Ref` as the parameter, so the inputs are printed first.
/--
info: program Core;

type Ref;
procedure p (y : int, x : Map Ref int, out Ref : int, out y : int)
;

same parameters: true
same references: true
before printing: type checks
after reading back: type checks
-/
#guard_msgs in
#eval printAndReread "program Core;

type Ref;
procedure p (y : int, x : Map Ref int, out Ref : int, out y : int);
"

-- As above, with the output named unlike a type: the inout parameter is kept.
/--
info: program Core;

type Ref;
procedure p (out r : int, inout y : int, x : Map Ref int)
;

same parameters: true
same references: true
before printing: type checks
after reading back: type checks
-/
#guard_msgs in
#eval printAndReread "program Core;

type Ref;
procedure p (y : int, x : Map Ref int, out r : int, out y : int);
"

-- An input named like a type the type of an output names: the output is printed first.
/--
info: program Core;

type Ref;
procedure p (out h : Map Ref int, Ref : int)
;

same parameters: true
same references: true
before printing: type checks
after reading back: type checks
-/
#guard_msgs in
#eval printAndReread "program Core;

type Ref;
procedure p (out h : Map Ref int, Ref : int);
"

-- A parameter named like a type variable, which the parser reads in the same scope.
/--
info: program Core;

procedure p<a> (y : int, x : a, out a : int, out y : int)
;

same parameters: true
same references: true
before printing: type checks
after reading back: type checks
-/
#guard_msgs in
#eval printAndReread "program Core;

procedure p<a> (y : int, x : a, out a : int, out y : int);
"

-- A parameter named like a built-in type, which the parser looks up in scope as any other.
/--
info: program Core;

procedure p (out h : int, int : bool)
;

same parameters: true
same references: true
before printing: type checks
after reading back: type checks
-/
#guard_msgs in
#eval printAndReread "program Core;

procedure p (out h : int, |int| : bool);
"

-- A parameter named like the constructor of function types, which the printed type `int -> int`
-- does not spell: the inputs are printed in order, with no error.
/--
info: program Core;

function arrow () : int;
procedure p (arrow : int, f : int -> int)
;

same parameters: true
same references: true
before printing: type checks
after reading back: type checks
-/
#guard_msgs in
#eval printAndReread "program Core;

function arrow () : int;
procedure p (arrow : int, f : int -> int);
"

-- An inout parameter whose type names it, which reads back only as inout, before a parameter named
-- like a type.
/--
info: program Core;

type Ref;
type T;
procedure p (inout Ref : Ref, out h : T, T : int)
;

same parameters: true
same references: true
before printing: type checks
after reading back: type checks
-/
#guard_msgs in
#eval printAndReread "program Core;

type Ref;
type T;
procedure p (inout Ref : Ref, out h : T, T : int);
"

-- As above, with the parameters after it printed apart.
/--
info: program Core;

type Ref;
type S;
procedure p (inout S : Map S int, y : int, x : Map Ref int, out Ref : int, out y : int)
;

same parameters: true
same references: true
before printing: type checks
after reading back: type checks
-/
#guard_msgs in
#eval printAndReread "program Core;

type Ref;
type S;
procedure p (inout S : Map S int, y : int, x : Map Ref int, out Ref : int, out y : int);
"

-- A procedure built with the output `Ref` before the output `h` whose type names it, which no
-- parsed program has: no order reads back, and the printer says so.
/--
info: program Core;

type Ref;
procedure p (h : Map Ref int, out Ref : int, out h : Map Ref int)
;


-- Errors encountered during conversion:
Unsupported construct in procToCST: no order of the parameters reads back: in the printed one, a name in a parameter's type is a parameter declared before it: p
Context: Global scope:
  freeVars: [Ref]
Scope 1:
-/
#guard_msgs in
#eval do
  let p ← parsed "program Core;

type Ref;
procedure p (h : Map Ref int, out h : Map Ref int, out Ref : int);
"
  printAndRereadProgram { decls := p.decls.map fun (d : Core.Decl) => match d with
    | .proc proc md => .proc { proc with header.outputs := proc.header.outputs.reverse } md
    | d => d }

end Strata.Test.ParamOrderPrinter
