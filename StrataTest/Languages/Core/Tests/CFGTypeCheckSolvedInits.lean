/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
meta import Strata.Languages.Core.DDMTransform.Translate
meta import StrataDDM.Elab
meta import StrataDDM.BuiltinDialects.Init
import StrataDDM.Integration.Lean.HashCommands

meta section

/-!
# `CFG.typeCheck`: a local has one type after type inference

A CFG local declared by several blocks must have one type. Type inference solves the reachable
blocks under one substitution and each unreachable block under its own, so a declared type
variable can be solved differently in two blocks. `checkStoredTyVarsSolved` rejects a
declaration left at an unsolved variable, and `checkSolvedInitTypesAgree` then compares the
solved types.

Concrete syntax cannot declare a local at a type variable that is not a type parameter, so each
program below is parsed with ground types and then has its declared types replaced by `a`:

* `a` solved to `int` in a reachable block and to `bool` in an unreachable one: rejected;
* `a` solved to `int` in both: accepted;
* `a` solved to `int` in a reachable block, unsolved in an unreachable one: rejected;
* a type parameter `a` declared in a reachable and an unreachable block: accepted;
* `b` solved to `int` in a reachable block and to the type parameter `a` in an unreachable one:
  rejected, since a type parameter is compared like a ground type;
* `Map int b` in two blocks, `b` solved to `int` in one and unsolved in the other: rejected for
  the unsolved variable;
* a type synonym whose own parameter is named `a`, used at a procedure's type parameter `a` and
  at `int` in a reachable and an unreachable block: accepted, since expanding the synonym leaves
  no type variable that is not a type parameter;
* `var x : a` in concrete syntax, with no type parameter: a parse error.

Declarations written at `int` and at `bool` are tested in `CFGTypeCheck`
(`typeConflictBeforeUsePgm`).
-/

namespace Strata.CFGTypeCheckSolvedInits

open _root_.Strata.Core

/-- `p` translated from its DDM form to a Core program. -/
private def translatePgm (p : StrataDDM.Program) : Core.Program :=
  (TransM.run Inhabited.default (translateProgram p)).fst

/-- Maps `int` and `bool` to the type variable `a`; other types unchanged. -/
private def toVar : Lambda.LMonoTy → Lambda.LMonoTy
  | .tcons "int" [] => .ftvar "a"
  | .tcons "bool" [] => .ftvar "a"
  | t => t

/-- Maps `int` and the type parameter `a` to the type variable `b`; other types unchanged. -/
private def toVarB : Lambda.LMonoTy → Lambda.LMonoTy
  | .tcons "int" [] => .ftvar "b"
  | .ftvar "a" => .ftvar "b"
  | t => t

/-- Maps `bool` to the type variable `b`; other types unchanged. -/
private def toVarBool : Lambda.LMonoTy → Lambda.LMonoTy
  | .tcons "bool" [] => .ftvar "b"
  | .tcons c args => .tcons c (args.map toVarBool)
  | t => t

/-- `c` with its declared type passed through `f` and, for an `init`, no source location, so
the `checkStoredTyVarsSolved` error carries no source position. -/
private def cmdAtVar (f : Lambda.LMonoTy → Lambda.LMonoTy := toVar) (c : Core.Command) :
    Core.Command :=
  match Core.mapCmdWith id f c with
  | .cmd (.init x ty e _) => .cmd (.init x ty e .empty)
  | c' => c'

/-- `p` with the declared type of every `init` of a CFG body passed through `f`, and the
`init`s without source locations. -/
private def declareAtVar (p : Core.Program) (f : Lambda.LMonoTy → Lambda.LMonoTy := toVar) :
    Core.Program :=
  { p with decls := p.decls.map fun d => match d with
    | .proc q md => match q.body with
      | .cfg g o =>
        .proc { q with body := .cfg (Core.DetCFG.mapCmdsGuards g (cmdAtVar f) id) o }
          md
      | _ => d
    | _ => d }

/-! ## `a` solved to `int` in a reachable block and to `bool` in an unreachable one: rejected -/

private def conflictPgm :=
#strata
program Core;

procedure P(out r : int)
cfg entry {
  entry: { var x : int := 1; r := x; return; }
  dead: { var x : bool := true; return; }
};
#end

/--
info: error: Procedure 'P': [P]: CFG-local `x` is declared at a type that is solved to `int` in block "entry" and to `bool` in block "dead".
-/
#guard_msgs in
#eval (Std.format (Core.typeCheck .default (declareAtVar (translatePgm conflictPgm)).stripMetaData))

/-! ## `a` solved to `int` in both blocks: accepted -/

private def agreePgm :=
#strata
program Core;

procedure P(out r : int)
cfg entry {
  entry: { var x : int := 1; r := x; return; }
  dead: { var x : int := 2; return; }
};
#end

/--
info: [Strata.Core] Type checking succeeded.

---
info: ok: program Core;

procedure P (out r : int)
cfg entry {
  entry: {
    var x : int := 1;
    r := x;
    return;
  }
  dead: {
    var x : int := 2;
    return;
  }
};
-/
#guard_msgs in
#eval (Std.format (Core.typeCheck .default (declareAtVar (translatePgm agreePgm)).stripMetaData))

/-! ## `a` solved to `int` in a reachable block and unsolved in an unreachable one: rejected -/

/-- `dead` never uses `x`, so its own substitution leaves `a` unsolved. -/
private def unsolvedPgm :=
#strata
program Core;

procedure P(out r : int)
cfg entry {
  entry: { var x : int := 1; r := x; return; }
  dead: { var x : int; return; }
};
#end

/--
info: error: Procedure 'P': local 'x' is declared at type variable 'a', which is not a type parameter of the procedure
-/
#guard_msgs in
#eval (Std.format (Core.typeCheck .default (declareAtVar (translatePgm unsolvedPgm)).stripMetaData))

/-! ## A type parameter declared in a reachable and an unreachable block: accepted -/

private def typeParamPgm :=
#strata
program Core;

procedure P<a>(y : a, out r : a)
cfg entry {
  entry: { var x : a := y; r := x; return; }
  dead: { var x : a := y; return; }
};
#end

/--
info: [Strata.Core] Type checking succeeded.

---
info: ok: program Core;

procedure P<a> (y : a, out r : a)
cfg entry {
  entry: {
    var x : a := y;
    r := x;
    return;
  }
  dead: {
    var x : a := y;
    return;
  }
};
-/
#guard_msgs in
#eval (Std.format (Core.typeCheck .default (translatePgm typeParamPgm).stripMetaData))

/-! ## A type variable solved to `int` and to a type parameter: rejected

Inside `CFG.typeCheck` a type parameter is a rigid constant, so a declaration solved to it is
compared like any type without type variables. -/

private def paramConflictPgm :=
#strata
program Core;

procedure P<a>(y : a, out r : int)
cfg entry {
  entry: { var x : int := 1; r := x; return; }
  dead: { var x : a := y; return; }
};
#end

/--
info: error: Procedure 'P': [P]: CFG-local `x` is declared at a type that is solved to `int` in block "entry" and to `a` in block "dead".
-/
#guard_msgs in
#eval (Std.format (Core.typeCheck .default
  (declareAtVar (translatePgm paramConflictPgm) toVarB).stripMetaData))

/-! ## A type left partly unsolved in one block and solved in another: rejected for the unsolved
variable

Both blocks declare `x : Map int b`; `dead` solves `b` to `int`, `entry` leaves it unsolved.
`checkStoredTyVarsSolved` rejects the unsolved `b` before the comparison at solved types. -/

private def partialPgm :=
#strata
program Core;

procedure P(out r : int)
cfg entry {
  entry: { var x : Map int bool; r := 0; return; }
  dead: { var x : Map int bool; var w : Map int int; x := w; return; }
};
#end

/--
info: error: Procedure 'P': local 'x' is declared at type variable 'b', which is not a type parameter of the procedure
-/
#guard_msgs in
#eval (Std.format (Core.typeCheck .default
  (declareAtVar (translatePgm partialPgm) toVarBool).stripMetaData))

/-! ## A synonym with a parameter `a`, at a type parameter `a` and at `int`: accepted -/

private def synonymPgm :=
#strata
program Core;

type Box (a : Type) := Map int a;

procedure P<a>(y : a, out r : int)
cfg entry {
  entry: { var x : Box a; var z : Box int; r := 0; return; }
  dead: { var x : Box a; var z : Box int; return; }
};
#end

/--
info: [Strata.Core] Type checking succeeded.

---
info: ok: program Core;

type Box (a : Type) := Map int a;
procedure P<a> (y : a, out r : int)
cfg entry {
  entry: {
    var x : (Map int a);
    var z : (Map int int);
    r := 0;
    return;
  }
  dead: {
    var x : (Map int a);
    var z : (Map int int);
    return;
  }
};
-/
#guard_msgs in
#eval (Std.format (Core.typeCheck .default (translatePgm synonymPgm).stripMetaData))

/-! ## Concrete syntax: a type variable in a declaration of a procedure without type parameters -/

/--
error: Undeclared type or category a.
---
error: Unknown expr identifier x
-/
#guard_msgs in
private def writtenVarPgm :=
#strata
program Core;

procedure P(out r : int)
cfg entry {
  entry: { var x : a := 1; r := x; return; }
};
#end

end Strata.CFGTypeCheckSolvedInits

end
