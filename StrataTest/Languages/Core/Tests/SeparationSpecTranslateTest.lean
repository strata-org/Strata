/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import Strata.Languages.Core.DDMTransform.Grammar
import Strata.Languages.Core.DDMTransform.Translate
import Strata.Languages.Core.DDMTransform.ASTtoCST

/-! Tests of the translation of `spec separation(h)`.

The translation of a `spec separation(h)` block (`translateProcSpec`) reports, as translation
errors and without panicking, a heap variable `h` that is not an inout parameter or not a
`Map K (Option C)`, a program declaring no nullary `None()` into `Option`, a `free` clause, a
`requires` clause that mentions `old(h)`, and one that reads an output that is not an input.
Such a block's clauses are kept as an ordinary contract, so no whole-heap contract
(`Map.sepConj`) is built from them. A `requires` clause may read an inout parameter other than
`h`: the whole-heap postcondition reads it at its `old` value.

The whole-heap contract binds its heaps under names that its clauses do not use
(`Core.SeparationSpec.postNames`, `Core.SeparationSpec.preHeapBinder`), so a parameter named
`f0` is not captured when the postcondition prints.
-/

open Strata Strata.Core

/-- Collect the translation errors for a program. -/
private def transErrors (p : StrataDDM.Program) : Array String :=
  (TransM.run Inhabited.default (translateProgram p)).snd

/-- Whether some contract clause of the translated program calls `Map.sepConj`. -/
private def hasSepConj (p : StrataDDM.Program) : Bool :=
  (TransM.run Inhabited.default (translateProgram p)).fst.decls.any fun d =>
    match d with
    | .proc proc _ => (proc.spec.preconditions ++ proc.spec.postconditions).any fun (_, c) =>
        (Lambda.LExpr.getOps c.expr).any (·.name == "Map.sepConj")
    | _ => false

/-- `h` is an input but not an output. -/
private def notInoutPgm : StrataDDM.Program :=
#strata
program Core;
datatype Option (a : Type) { None(), Some(val: a) };
procedure P(a : int, h : Map int (Option int))
spec separation(h) {
  requires true;
}
{
};
#end

/-- info: #["spec separation(h): `h` is not an inout parameter of P"] -/
#guard_msgs in
#eval transErrors notInoutPgm

/-- info: false -/
#guard_msgs in
#eval hasSepConj notInoutPgm

/-- `h` is not a map to an `Option`. -/
private def notOptionPgm : StrataDDM.Program :=
#strata
program Core;
procedure P(inout h : Map int int)
spec separation(h) {
  requires true;
}
{
};
#end

/-- info: #["spec separation(h): `h` is not a `Map K (Option C)`"] -/
#guard_msgs in
#eval transErrors notOptionPgm

/-- An `Option` datatype without a constructor `None()`, and no function `None()`. -/
private def noNonePgm : StrataDDM.Program :=
#strata
program Core;
datatype Option (a : Type) { Nothing(), Just(val: a) };
procedure P(inout h : Map int (Option int))
spec separation(h) {
  requires true;
}
{
};
#end

/-- info: #["spec separation(h): the program declares no nullary `None()`"] -/
#guard_msgs in
#eval transErrors noNonePgm

/-- A function `None()` that is not into `Option`, and no constructor `None()`. -/
private def noneIntPgm : StrataDDM.Program :=
#strata
program Core;
datatype Option (a : Type) { Nothing(), Just(val: a) };
function None() : int { 0 }
procedure P(inout h : Map int (Option int))
spec separation(h) {
  requires true;
}
{
};
#end

/-- info: #["spec separation(h): the program declares no nullary `None()`"] -/
#guard_msgs in
#eval transErrors noneIntPgm

/-- A `requires` clause that reads an inout parameter the body modifies. The whole-heap
    postcondition reads it at its entry value, `old(n)`, so the block translates. -/
private def modPrePgm : StrataDDM.Program :=
#strata
program Core;
datatype Option (a : Type) { None(), Some(val: a) };
procedure Inc(inout n : int, inout h : Map int (Option int))
spec separation(h) {
  requires [r]: n == 0;
  ensures [e]: n == 1;
}
{
  n := 1;
};
#end

/-- info: (#[], true) -/
#guard_msgs in
#eval (transErrors modPrePgm, hasSepConj modPrePgm)

/-- The names of the free variables of the postconditions of the translated program. -/
private def postReads (p : StrataDDM.Program) : List String :=
  (TransM.run Inhabited.default (translateProgram p)).fst.decls.flatMap fun d =>
    match d with
    | .proc proc _ => proc.spec.postconditions.toList.flatMap fun (_, c) =>
        (c.expr.freeVars.map (·.1.name)).eraseDups
    | _ => []

-- The postcondition reads `n` in the ensures clause, and `old n` in the restated requires clause.
/-- info: ["old n", "h", "n", "old h"] -/
#guard_msgs in
#eval postReads modPrePgm

/-- A `requires` clause that reads an output that is not an input: it has no entry value. -/
private def outPrePgm : StrataDDM.Program :=
#strata
program Core;
datatype Option (a : Type) { None(), Some(val: a) };
procedure P(inout h : Map int (Option int), out y : int)
spec separation(h) {
  requires [r]: y == 0;
}
{
};
#end

/-- info: #["spec separation(h): a requires clause reads the output `y` of P"] -/
#guard_msgs in
#eval transErrors outPrePgm

/-- A `free` clause. -/
private def freePgm : StrataDDM.Program :=
#strata
program Core;
datatype Option (a : Type) { None(), Some(val: a) };
procedure P(inout h : Map int (Option int))
spec separation(h) {
  free requires true;
}
{
};
#end

/-- info: #["spec separation(h): free clauses are not supported"] -/
#guard_msgs in
#eval transErrors freePgm

/-- A `requires` clause that mentions `old(h)`. -/
private def oldInRequiresPgm : StrataDDM.Program :=
#strata
program Core;
datatype Option (a : Type) { None(), Some(val: a) };
procedure P(inout h : Map int (Option int))
spec separation(h) {
  requires h == old(h);
}
{
};
#end

/-- info: #["spec separation(h): a requires clause mentions old(h)"] -/
#guard_msgs in
#eval transErrors oldInRequiresPgm

/-- A well-formed block translates without error, to a whole-heap contract. -/
private def validPgm : StrataDDM.Program :=
#strata
program Core;
datatype Option (a : Type) { None(), Some(val: a) };
procedure P(inout h : Map int (Option int))
spec separation(h) {
  requires true;
}
{
};
#end

/-- info: #[] -/
#guard_msgs in
#eval transErrors validPgm

/-- info: true -/
#guard_msgs in
#eval hasSepConj validPgm

/-- The names of the binders at the root of the postconditions of the translated program. -/
private def postBinders (p : StrataDDM.Program) : List String :=
  (TransM.run Inhabited.default (translateProgram p)).fst.decls.flatMap fun d =>
    match d with
    | .proc proc _ => proc.spec.postconditions.toList.filterMap fun (_, c) =>
        match c.expr with
        | .quant _ _ n _ _ _ => some n
        | _ => none
    | _ => []

/-- A parameter named `f0`, read by the ensures clause. -/
private def f0ParamPgm : StrataDDM.Program :=
#strata
program Core;
datatype Option (a : Type) { None(), Some(val: a) };
procedure P(f0 : int, inout h : Map int (Option int))
spec separation(h) {
  ensures [e1]: h[f0] == old(h)[f0];
}
{
};
#end

/-- info: ["f0_1"] -/
#guard_msgs in
#eval postBinders f0ParamPgm

/-- Without a clash, the binder is `f0`. -/
private def noClashPgm : StrataDDM.Program :=
#strata
program Core;
datatype Option (a : Type) { None(), Some(val: a) };
procedure P(x : int, inout h : Map int (Option int))
spec separation(h) {
  ensures [e1]: h[x] == old(h)[x];
}
{
};
#end

/-- info: ["f0"] -/
#guard_msgs in
#eval postBinders noClashPgm

/-- The names of all binders of an expression. -/
private def binderNames : Lambda.LExpr Core.CoreLParams.mono → List String
  | .abs _ n _ e => n :: binderNames e
  | .quant _ _ n _ tr e => n :: (binderNames tr ++ binderNames e)
  | .app _ e₁ e₂ | .eq _ e₁ e₂ => binderNames e₁ ++ binderNames e₂
  | .ite _ c t e => binderNames c ++ binderNames t ++ binderNames e
  | _ => []

/-- The names of all binders of the contract clauses of the translated program. -/
private def contractBinders (p : StrataDDM.Program) : List String :=
  (TransM.run Inhabited.default (translateProgram p)).fst.decls.flatMap fun d =>
    match d with
    | .proc proc _ => (proc.spec.preconditions ++ proc.spec.postconditions).toList.flatMap
        fun (_, c) => binderNames c.expr
    | _ => []

/-- A heap named `f0`: no binder is named `f0`, so none captures the heap. -/
private def heapF0Pgm : StrataDDM.Program :=
#strata
program Core;
datatype Option (a : Type) { None(), Some(val: a) };
procedure P(x : int, inout f0 : Map int (Option int))
spec separation(f0) {
  requires f0[x] == None();
  ensures [e1]: f0[x] == old(f0)[x];
}
{
};
#end

/-- info: ["h", "r", "f0_1", "p0", "k", "h", "r", "f", "r'"] -/
#guard_msgs in
#eval contractBinders heapF0Pgm

/-- A heap named `r`: no binder is named `r`, so none captures the heap. -/
private def heapRPgm : StrataDDM.Program :=
#strata
program Core;
datatype Option (a : Type) { None(), Some(val: a) };
procedure P(x : int, inout r : Map int (Option int))
spec separation(r) {
  requires r[x] == None();
  ensures [e1]: r[x] == old(r)[x];
}
{
};
#end

/-- info: ["h", "r", "f0", "p0", "k", "h", "r_1", "f", "r'"] -/
#guard_msgs in
#eval contractBinders heapRPgm

/-- `separation` is an ordinary identifier: a function, a parameter and a label of that name. -/
private def separationNamePgm : StrataDDM.Program :=
#strata
program Core;
function separation(x : int) : int { x }
procedure P(separation : int, out y : int)
spec {
  ensures [separation]: y == separation;
}
{
  y := separation;
};
#end

/-- info: #[] -/
#guard_msgs in
#eval transErrors separationNamePgm

/-- An empty block is translated to no clause. -/
private def emptyPgm : StrataDDM.Program :=
#strata
program Core;
datatype Option (a : Type) { None(), Some(val: a) };
procedure P(inout h : Map int (Option int))
spec separation(h) {
}
{
};
#end

/-- info: (#[], false) -/
#guard_msgs in
#eval (transErrors emptyPgm, hasSepConj emptyPgm)

/-! ## Printing a `spec separation(h)` contract back

`Core.formatProgram` prints a contract generated from a `spec separation(h)` block back as that
block (`Core.SeparationSpec.separationBlock?`), not as the whole-heap clauses. Several requires
clauses print as their join, under the first label. Parsing the printed program again gives the
same contract (`Core.SeparationSpec.separationSpec_separationBlock?`), so printing it once more
gives the same text. A hand-written contract that uses `Map.sepConj` prints as written. -/

/-- The printed form of the translation of a program. -/
private def printed (p : StrataDDM.Program) : String :=
  toString (Core.formatProgram (TransM.run Inhabited.default (translateProgram p)).fst)

/-- A `spec separation(h)` block with two requires clauses and an inout parameter. -/
private def incPgm : StrataDDM.Program :=
#strata
program Core;
datatype Option (a : Type) { None(), Some(val: a) };
procedure Inc(inout n : int, inout h : Map int (Option int))
spec separation(h) {
  requires [n_zero]: n == 0;
  requires [cell]: h[0] == Some(1);
  ensures [n_pos]: int.gt(n, 0);
}
{
  n := 1;
};
#end

/--
info: program Core;

datatype Option (a : Type) {
  None(),
  Some(val : a)
};
procedure Inc (inout n : int, inout h : Map int (Option int))
spec separation(h) {
  requires [n_zero]: n == 0 && h[0] == Some(1);
  ensures [n_pos]: int.gt(n, 0);
  } {
  n := 1;
};
-/
#guard_msgs in
#eval IO.println (printed incPgm)

/-- The printed form of `incPgm`, parsed again. -/
private def incPrintedPgm : StrataDDM.Program :=
#strata
program Core;

datatype Option (a : Type) {
  None(),
  Some(val : a)
};
procedure Inc (inout n : int, inout h : Map int (Option int))
spec separation(h) {
  requires [n_zero]: n == 0 && h[0] == Some(1);
  ensures [n_pos]: int.gt(n, 0);
  } {
  n := 1;
};
#end

-- The printed program translates without error, to the same contract: it prints the same.
#guard (transErrors incPrintedPgm).isEmpty && printed incPrintedPgm == printed incPgm

/-- A hand-written contract with `Map.sepConj`, in an ordinary `spec`. -/
private def handPgm : StrataDDM.Program :=
#strata
program Core;
datatype Option (a : Type) { None(), Some(val: a) };
procedure P(inout h : Map int (Option int))
spec {
  requires [r]: Map.sepConj(h, fun a : Map int (Option int) => true,
    fun b : Map int (Option int) => true, None());
}
{
};
#end

/-- Whether the text `s` contains the text `t`. -/
private def hasText (s t : String) : Bool := (s.splitOn t).length > 1

-- It prints as an ordinary `spec`, not as `spec separation(h)`.
#guard !(hasText (printed handPgm) "spec separation") && hasText (printed handPgm) "spec {"
