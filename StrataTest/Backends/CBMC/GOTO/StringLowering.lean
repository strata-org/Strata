/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import Strata.Backends.CBMC.GOTO.CoreToGOTOPipeline
import Strata.Languages.Core.Verifier
import StrataTest.Util.OutsideAlphabet

/-! # String operations through `inlineCoreToGotoFiles`

Core programs parsed from text, so that error positions are line and column
in that text, translated by `procedureToGotoCtx` and `emitProc` as
`inlineCoreToGotoFiles` does:

- the operations and values the translation rejects for CBMC (`Re.Loop` with a bound
  that is not a solver-accepted natural-number literal, `Str.Contains`,
  `Str.IndexOf`, a string constant with a non-ASCII code point or raw `\u`
  prefix, Core's `$Str.OutsideAlphabet` sentinel, and an unsupported quantifier
  binder) are errors at the rejected expression's position in statements and
  reached function bodies, including ones applied only from an unread local, a
  loop invariant or a quantified expression; a rejected axiom is omitted with a
  warning only when Core's irrelevant-axiom analysis does not reach it from the
  procedure and the procedure has no `cover`; an axiom with an unsupported
  universal or existential binder is omitted with a warning for a no-cover
  assertion route;
- a reached function whose only rejected construct is an unsupported universal
  binder stays uninterpreted with a warning on a no-cover assertion route;
- a procedure with a `cover` rejects any axiom or reached function body that
  cannot be encoded, because dropping an assumption or choosing an arbitrary
  function interpretation could create a false witness;
- a `cover` is an error at the cover when the procedure or any function or
  procedure it calls applies an uninterpreted string operator;
- an assignment or a function result computed by `concat`, `substring` or
  `replace` is emitted through a fresh nondeterministic temporary and an
  assumption (`CProverGOTO.lowerStringAssigns`), and other assignments are not.
-/

open Strata
open StrataDDM.Elab (LoadedDialects)

/-- Parse `text` as the Core file `strings.core.st` and type-check it: the typed
program and its type environment, or `"parse error"` or `"type error"`. -/
def typedProgram (text : String) (outsideAlphabet : Bool := false) :
    IO (Except String (Core.Program × Core.Expression.TyEnv)) := do
  let inputCtx := Lean.Parser.mkInputContext text "strings.core.st"
  let dctx := LoadedDialects.builtin.addDialect! Core
  let .ok pgm := StrataDDM.Elab.elabProgram dctx (← Lean.mkEmptyEnvironment 0) inputCtx
    | return .error "parse error"
  let (program, _) := Core.getProgram pgm inputCtx
  let program := if outsideAlphabet then Core.Tests.withOutsideAlphabet program else program
  return (typeCheckCore program).mapError fun _ => "type error"

/-- Parse `text` as the Core file `strings.core.st` and translate its procedure
`main` as `coreToGotoFiles` does, without writing files; the error, or the GOTO
functions' instructions as `name: TYPE TYPE ...` lines and the names of the
symbols containing `$strtmp`. -/
def translate (text : String) (outsideAlphabet : Bool := false) : IO String := do
  let (tcPgm, Env) ← match ← typedProgram text outsideAlphabet with
    | .ok r => pure r
    | .error e => return e
  let some p := tcPgm.decls.findSome? (·.getProc?) | return "no procedure"
  let sourceText := some text
  let axiomCache := _root_.Core.IrrelevantAxioms.Cache.build tcPgm
  let (axioms, axiomWarnings) := cbmcAxiomsForProcedure tcPgm axiomCache p sourceText
  match procedureToGotoCtx Env p sourceText (axioms := axioms) with
  | .error e => return toString e
  | .ok ctx =>
    let .ok extra := collectExtraSymbols tcPgm | return "symbol error"
    let funcs := tcPgm.decls.flatMap fun d => match d with | .func f _ => [f] | _ => []
    match ← (emitProc "main" ctx (Lean.toJson extra) (moduleName := "strings")
        (topLevelFuncs := funcs) (Env := Env) (sourceText := sourceText)).toBaseIO with
    | .error e => return toString e
    | .ok (symtab, goto) =>
      let .arr fns := goto.getObjValD "functions" | return "no functions"
      let lines := fns.toList.map fun f =>
        let types := match f.getObjValD "instructions" with
          | .arr is => is.toList.map fun i =>
            (i.getObjValD "instructionId").getStr?.toOption.getD "?"
          | _ => []
        s!"{(f.getObjValD "name").getStr?.toOption.getD "?"}: {" ".intercalate types}"
      let names : List String := match symtab.getObjValD "symbolTable" with
        | .obj m => m.toList.map fun (k, _) => k
        | _ => []
      let temps := names.filter fun n => (n.splitOn "$strtmp").length > 1
      return "\n".intercalate (axiomWarnings ++ lines ++ [s!"temporaries: {temps}"])

-- Function applications and symbols in specification annotations are part of
-- the emitted program too; warnings and symbol-table collection must see them.
#guard
  let lt : CProverGOTO.Expr :=
    { id := .functionApplication "Str.Lt", type := .Boolean }
  let guard := CProverGOTO.Expr.true
    |>.setNamedField "#spec_loop_invariant" lt
    |>.setNamedField "#spec_decreases" (CProverGOTO.Expr.symbol "i" .Integer)
  let program : CProverGOTO.Program :=
    { name := "main", instructions := #[{ type := .GOTO, guard := guard }] }
  (CProverGOTO.collectFnApps program).map (·.name) == ["Str.Lt"] &&
    (CProverGOTO.collectSymbolRefs program).map (·.name) == ["i"]

-- A loop whose body contains a call uses `coreStmtsToGoto`, not the generic
-- statement translator. That route must emit the same one-component decreases
-- tuple.
/-- info: true -/
#guard_msgs in
#eval do
  let text := "program Core;
procedure step(inout i : bv W32) {
  i := bv{32}(3);
};
procedure main() {
  var i : bv W32 := bv{32}(0);
  var s : string;
  while (bv32.uLt(i, bv{32}(3)))
    decreases int.add(str.len(str.concat(s, s)), 1)
    invariant true
  {
    call step(inout i);
  }
  assert [after]: true;
};"
  match ← typedProgram text with
  | .error _ => return false
  | .ok (tcPgm, Env) =>
    let procs : List Core.Procedure := tcPgm.decls.filterMap Core.Decl.getProc?
    let some p := procs.find? fun (p : Core.Procedure) =>
        Core.CoreIdent.toPretty p.header.name == "main"
      | return false
    match procedureToGotoCtx Env p (sourceText := some text) with
    | .error _ => return false
    | .ok ctx =>
      let instructions := ctx.program.instructions.toList
      let calls := instructions.any fun (i : CProverGOTO.Instruction) =>
        i.type == CProverGOTO.InstructionType.FUNCTION_CALL
      let decreases : List CProverGOTO.Expr := instructions.filterMap fun
          (i : CProverGOTO.Instruction) => i.guard.getNamedField "#spec_decreases"
      return calls && match decreases with
        | [measure] =>
          measure.id == CProverGOTO.Expr.Identifier.multiary .Tuple &&
            measure.operands.length == 1
        | _ => false

-- Rejected operations: an error at the statement, or at the operation in a
-- function body or an axiom.

/--
info: strings.core.st(4, 2): Re.Loop bounds must be natural-number literals no greater than 4294967295 to translate to CBMC, got 1 and main::1::n
-/
#guard_msgs in
#eval do IO.println (← translate "program Core;
procedure main() {
  var n : int;
  assert [a]: str.in.re(\"ab\", re.loop(re.range(\"a\", \"z\"), 1, n));
};")

/--
info: strings.core.st(4, 2): Str.IndexOf cannot be translated to CBMC 6.11.0: its built-in aborts CBMC's simplifier (https://github.com/diffblue/cbmc/pull/9133) and no exact encoding in the other built-ins is known
-/
#guard_msgs in
#eval do IO.println (← translate "program Core;
procedure main() {
  var s : string;
  assert [a]: (str.indexof(s, \"a\", 0) == 0);
};")

/--
info: strings.core.st(4, 2): Str.Contains is currently unsupported by the CBMC translation
-/
#guard_msgs in
#eval do IO.println (← translate "program Core;
procedure main() {
  var s : string;
  assert [a]: str.contains(s, \"a\");
};")

-- A function body: an error, not an uninterpreted function. Core's SMT route
-- accepts the `inline` form after partial evaluation; the GOTO translation does
-- no partial evaluation, so it rejects both.
/--
info: strings.core.st(2, 32): function rep: Re.Loop bounds must be natural-number literals no greater than 4294967295 to translate to CBMC, got 1 and n
-/
#guard_msgs in
#eval do IO.println (← translate "program Core;
function rep(n : int) : regex { re.loop(str.to.re(\"a\"), 1, n) }
procedure main() {
  assert [a]: str.in.re(\"aa\", rep(2));
};")

/--
info: strings.core.st(2, 39): function rep: Re.Loop bounds must be natural-number literals no greater than 4294967295 to translate to CBMC, got 1 and n
-/
#guard_msgs in
#eval do IO.println (← translate "program Core;
inline function rep(n : int) : regex { re.loop(str.to.re(\"a\"), 1, n) }
procedure main() {
  assert [a]: str.in.re(\"aa\", rep(2));
};")

/--
info: strings.core.st(2, 35): function first: Str.IndexOf cannot be translated to CBMC 6.11.0: its built-in aborts CBMC's simplifier (https://github.com/diffblue/cbmc/pull/9133) and no exact encoding in the other built-ins is known
-/
#guard_msgs in
#eval do IO.println (← translate "program Core;
function first(s : string) : int { str.indexof(s, \"a\", 0) }
procedure main() {
  assert [a]: (first(\"ba\") == 1);
};")

/--
info: warning: strings.core.st(2, 36): function f: universal quantifier binder type string cannot be encoded by CBMC's SMT2 backend; its body is not emitted and its applications remain uninterpreted
main: ASSERT END_FUNCTION
temporaries: []
-/
#guard_msgs in
#eval do IO.println (← translate "program Core;
function f(n : int) : bool { forall s : string :: int.lt(str.len(s), n) }
procedure main() {
  assert [a]: f(0);
};")

-- A function reached only from a contract is excluded from body hoisting, but
-- leaving its universal-only body uninterpreted must still produce the warning.
/--
info: warning: strings.core.st(2, 36): function f: universal quantifier binder type string cannot be encoded by CBMC's SMT2 backend; its body is not emitted and its applications remain uninterpreted
main: ASSERT END_FUNCTION
temporaries: []
-/
#guard_msgs in
#eval do IO.println (← translate "program Core;
function f(n : int) : bool { forall s : string :: int.lt(str.len(s), n) }
procedure main()
spec {
  requires f(0);
} {
  assert [a]: true;
};")

-- Covers keep the strict rule: an arbitrary interpretation could create a
-- false witness.
/--
info: strings.core.st(2, 36): function f: universal quantifier binder type string cannot be encoded by CBMC's SMT2 backend
-/
#guard_msgs in
#eval do IO.println (← translate "program Core;
function f(n : int) : bool { forall s : string :: int.lt(str.len(s), n) }
procedure main() {
  cover [c]: f(0);
};")

/--
info: strings.core.st(2, 36): function f: existential quantifier binder type string cannot be encoded by CBMC's SMT2 backend
-/
#guard_msgs in
#eval do IO.println (← translate "program Core;
function f(n : int) : bool { exists s : string :: int.lt(str.len(s), n) }
procedure main() {
  var b : bool := f(0);
  cover [c]: b;
};")

-- Core's outside-alphabet sentinel is rejected in a reached function body rather than leaving
-- the function uninterpreted.
/--
info: strings.core.st(2, 31): function f: [fnToGotoID] a string literal with a code point at or above 0x30000 is not supported: Core's strings are SMT-LIB strings
-/
#guard_msgs in
#eval do IO.println (← translate "program Core;
function f(n : int) : string { \"ab\" }
procedure main() {
  assert [bad]: (str.len(f(1)) == 3);
};" true)

-- The same sentinel in an irrelevant axiom is omitted with a warning, consistently with the
-- other rejected string forms.
/--
info: warning: strings.core.st(3, 44): axiom outside: [fnToGotoID] a string literal with a code point at or above 0x30000 is not supported: Core's strings are SMT-LIB strings; omitted because Core's irrelevant-axiom analysis does not reach it from procedure main
main: DECL ASSIGN ASSUME ASSERT ASSERT END_FUNCTION
temporaries: []
-/
#guard_msgs in
#eval do IO.println (← translate "program Core;
function g(n : int) : string;
axiom [outside]: (forall n : int :: g(n) == \"ab\");
procedure main() {
  var x : int;
  assume (x == 1);
  assert [int_bad]: (x == 2);
  assert [int_ok]: (x == 1);
};" true)

-- A function referenced only by a quantifier trigger is not emitted or checked.
/--
info: main: DECL FUNCTION_CALL ASSERT END_FUNCTION
h: SET_RETURN_VALUE END_FUNCTION
temporaries: []
-/
#guard_msgs in
#eval do IO.println (← translate "program Core;
function k(i : int) : int { str.indexof(\"ab\", \"a\", i) }
function h(i : int) : bool { forall j : int :: { k(j) } j == j }
procedure main() {
  assert [a]: h(0);
};")

-- A procedure assertion's trigger does not make a rejected axiom relevant.
/--
info: warning: strings.core.st(3, 40): axiom axk: Str.IndexOf cannot be translated to CBMC 6.11.0: its built-in aborts CBMC's simplifier (https://github.com/diffblue/cbmc/pull/9133) and no exact encoding in the other built-ins is known; omitted because Core's irrelevant-axiom analysis does not reach it from procedure main
main: ASSERT END_FUNCTION
temporaries: []
-/
#guard_msgs in
#eval do IO.println (← translate "program Core;
function k(i : int) : int;
axiom [axk]: (forall i : int :: k(i) == str.indexof(\"ab\", \"a\", i));
procedure main() {
  assert [a]: (forall i : int :: { k(i) } i == i);
};")

/--
info: warning: strings.core.st(2, 13): axiom ax: Str.IndexOf cannot be translated to CBMC 6.11.0: its built-in aborts CBMC's simplifier (https://github.com/diffblue/cbmc/pull/9133) and no exact encoding in the other built-ins is known; omitted because Core's irrelevant-axiom analysis does not reach it from procedure main
main: ASSERT END_FUNCTION
temporaries: []
-/
#guard_msgs in
#eval do IO.println (← translate "program Core;
axiom [ax]: (str.indexof(\"ab\", \"b\", 0) == 1);
procedure main() {
  assert [a]: true;
};")

-- Core's irrelevant-axiom analysis lets the CBMC route omit a rejected axiom
-- that none of this procedure's assertions reaches.
/--
info: warning: strings.core.st(3, 20): axiom ax: universal quantifier binder type string cannot be encoded by CBMC's SMT2 backend; omitted because dropping an assumption over-approximates assertion checking for procedure main
main: DECL ASSIGN ASSUME ASSERT ASSERT END_FUNCTION
temporaries: []
-/
#guard_msgs in
#eval do IO.println (← translate "program Core;
function g(s : string) : int;
axiom [ax]: (forall s : string :: g(s) == str.indexof(s, \"a\", 0));
procedure main() {
  var x : int;
  assume (x == 1);
  assert [int_bad]: (x == 2);
  assert [int_ok]: (x == 1);
};")

-- An axiom with a quantifier binder the SMT2 backend cannot encode is skipped
-- before translating its rejected body, even when an assertion reaches it.
/--
info: warning: strings.core.st(4, 20): axiom ax: universal quantifier binder type string cannot be encoded by CBMC's SMT2 backend; omitted because dropping an assumption over-approximates assertion checking for procedure main
main: DECL FUNCTION_CALL ASSERT END_FUNCTION
f: SET_RETURN_VALUE END_FUNCTION
temporaries: []
-/
#guard_msgs in
#eval do IO.println (← translate "program Core;
function g(s : string) : int;
function f(s : string) : int { g(s) }
axiom [ax]: (forall s : string :: g(s) == str.indexof(s, \"a\", 0));
procedure main() {
  assert [a]: (f(\"ba\") == 1);
};")

-- Without a cover, unsupported existential axioms are omitted with a warning:
-- dropping an assumption over-approximates assertion checking.
/--
info: warning: strings.core.st(3, 20): axiom ax: existential quantifier binder type string cannot be encoded by CBMC's SMT2 backend; omitted because dropping an assumption over-approximates assertion checking for procedure main
main: ASSERT END_FUNCTION
temporaries: []
-/
#guard_msgs in
#eval do IO.println (← translate "program Core;
function p(s : string) : bool;
axiom [ax]: (exists s : string :: p(s));
procedure main() {
  assert [a]: true;
};")

/--
info: strings.core.st(3, 20): axiom ax: existential quantifier binder type string cannot be encoded by CBMC's SMT2 backend
-/
#guard_msgs in
#eval do IO.println (← translate "program Core;
function p(s : string) : bool;
axiom [ax]: (exists s : string :: p(s));
procedure main() {
  var x : int;
  cover [c]: (x == 1);
};")

-- A procedure with a cover cannot drop any axiom: doing so could create a witness.
/--
info: strings.core.st(3, 20): axiom ax: universal quantifier binder type string cannot be encoded by CBMC's SMT2 backend
-/
#guard_msgs in
#eval do IO.println (← translate "program Core;
function p(s : string) : bool;
axiom [ax]: (forall s : string :: p(s) == false);
procedure main() {
  var s : string;
  cover [c]: p(s);
};")

/--
info: strings.core.st(2, 13): axiom ax: string constants with non-ASCII code points are not supported by the CBMC 6.11 translation because CBMC changes their SMT-LIB meaning
-/
#guard_msgs in
#eval do IO.println (← translate "program Core;
axiom [ax]: (\"é\" == \"é\");
procedure main() {
  var x : int;
  cover [c]: (x == 1);
};")

-- A rejected axiom over a supported binder remains an error when a procedure
-- with a cover keeps every axiom.
/--
info: strings.core.st(3, 20): axiom ax: Str.IndexOf cannot be translated to CBMC 6.11.0: its built-in aborts CBMC's simplifier (https://github.com/diffblue/cbmc/pull/9133) and no exact encoding in the other built-ins is known
-/
#guard_msgs in
#eval do IO.println (← translate "program Core;
function g(i : int) : int;
axiom [ax]: (forall i : int :: g(i) == str.indexof(\"ab\", \"a\", i));
procedure main() {
  var x : int;
  cover [c]: (x == 1);
};")

/--
info: warning: Str.Lt has no CBMC 6.11 built-in and is emitted as an uninterpreted function, so an assertion over it can fail spuriously
strings.core.st(4, 2): cover c: the procedure applies Str.Lt, which CBMC 6.11 does not interpret, so a witness CBMC reports for this cover may not exist
-/
#guard_msgs in
#eval do IO.println (← translate "program Core;
procedure main() {
  var s : string;
  cover [c]: str.lt(s, \"a\");
};")

-- Assignments and results computed by `concat`, `substring` or `replace` go
-- through a temporary; `str.len` and `str.at` in an assertion do not.

/--
info: main: DECL ASSIGN DECL DECL ASSIGN ASSUME ASSIGN DECL ASSIGN ASSUME ASSIGN DECL ASSIGN ASSERT END_FUNCTION
temporaries: [main::1::$strtmp0, main::1::$strtmp1]
-/
#guard_msgs in
#eval do IO.println (← translate "program Core;
procedure main() {
  var s : string;
  var t : string := str.concat(s, \"b\");
  t := str.substr(t, 0, 1);
  var n : int := str.len(t);
  assert [a]: (str.at(t, 0) == \"b\");
};")

/--
info: main: DECL FUNCTION_CALL ASSERT END_FUNCTION
bang: DECL ASSIGN ASSUME SET_RETURN_VALUE END_FUNCTION
temporaries: [bang::1::$strtmp0]
-/
#guard_msgs in
#eval do IO.println (← translate "program Core;
function bang(s : string) : string { str.concat(s, \"!\") }
procedure main() {
  assert [a]: (bang(\"a\") == \"a!\");
};")

-- A `cover` in a procedure whose emitted programs apply an uninterpreted string
-- operator anywhere is an error at the cover, whether the operator reaches it
-- through a variable, an assumption or a hoisted function.

/--
info: warning: Str.Lt has no CBMC 6.11 built-in and is emitted as an uninterpreted function, so an assertion over it can fail spuriously
strings.core.st(6, 2): cover c_lt: the procedure applies Str.Lt, which CBMC 6.11 does not interpret, so a witness CBMC reports for this cover may not exist
-/
#guard_msgs in
#eval do IO.println (← translate "program Core;
procedure main() {
  var s : string;
  assume (s == \"b\");
  var b : bool := str.lt(s, \"a\");
  cover [c_lt]: b;
};")

/--
info: warning: Str.Lt has no CBMC 6.11 built-in and is emitted as an uninterpreted function, so an assertion over it can fail spuriously
strings.core.st(6, 2): cover reach: the procedure applies Str.Lt, which CBMC 6.11 does not interpret, so a witness CBMC reports for this cover may not exist
-/
#guard_msgs in
#eval do IO.println (← translate "program Core;
procedure main() {
  var s : string;
  assume (s == \"b\");
  assume str.lt(s, \"a\");
  cover [reach]: true;
};")

/--
info: warning: Str.FromInt has no CBMC 6.11 built-in and is emitted as an uninterpreted function, so an assertion over it can fail spuriously
strings.core.st(4, 2): cover c_fn: the procedure applies Str.FromInt, which CBMC 6.11 does not interpret, so a witness CBMC reports for this cover may not exist
-/
#guard_msgs in
#eval do IO.println (← translate "program Core;
function show(n : int) : string { str.from_int(n) }
procedure main() {
  cover [c_fn]: (show(5) == \"7\");
};")

-- Without an uninterpreted operator the same covers translate.
/--
info: main: DECL ASSIGN ASSUME DECL ASSIGN ASSERT END_FUNCTION
temporaries: []
-/
#guard_msgs in
#eval do IO.println (← translate "program Core;
procedure main() {
  var s : string;
  assume (s == \"b\");
  var b : bool := str.prefixof(s, \"a\");
  cover [c_pre]: b;
};")

-- A rejected operation in a function the procedure reaches only from a loop
-- invariant or a quantified assertion, where hoisting leaves the application in
-- place, is still an error at the operation.

/--
info: strings.core.st(2, 34): function find: Str.IndexOf cannot be translated to CBMC 6.11.0: its built-in aborts CBMC's simplifier (https://github.com/diffblue/cbmc/pull/9133) and no exact encoding in the other built-ins is known
-/
#guard_msgs in
#eval do IO.println (← translate "program Core;
function find(s : string) : int { str.indexof(s, \"a\", 0) }
procedure main() {
  var i : int := 0;
  while (int.lt(i, 2))
    invariant int.ge(find(\"ba\"), 0)
  {
    i := int.add(i, 1);
  }
  assert [a]: (i == 2);
};")

/--
info: strings.core.st(2, 34): function find: Str.IndexOf cannot be translated to CBMC 6.11.0: its built-in aborts CBMC's simplifier (https://github.com/diffblue/cbmc/pull/9133) and no exact encoding in the other built-ins is known
-/
#guard_msgs in
#eval do IO.println (← translate "program Core;
function find(s : string) : int { str.indexof(s, \"a\", 0) }
procedure main() {
  assert [a]: forall n : int :: int.ge(find(\"ba\"), int.neg(1)) || int.gt(n, 0);
};")

/--
info: strings.core.st(2, 32): function rep: Re.Loop bounds must be natural-number literals no greater than 4294967295 to translate to CBMC, got 1 and n
-/
#guard_msgs in
#eval do IO.println (← translate "program Core;
function rep(n : int) : regex { re.loop(str.to.re(\"a\"), 1, n) }
procedure main() {
  var i : int := 0;
  while (int.lt(i, 2))
    invariant str.in.re(\"a\", rep(2))
  {
    i := int.add(i, 1);
  }
  assert [a]: (i == 2);
};")

-- The lowering's temporaries are fresh against the program's locals: with
-- locals `$strtmp0` and `$strtmp2`, the two new temporaries are `$strtmp1` and
-- `$strtmp3`.
/--
info: main: DECL ASSIGN DECL ASSIGN DECL DECL ASSIGN ASSUME ASSIGN DECL DECL ASSIGN ASSUME ASSIGN ASSERT END_FUNCTION
temporaries: [main::1::$strtmp0, main::1::$strtmp1, main::1::$strtmp2, main::1::$strtmp3]
-/
#guard_msgs in
#eval do IO.println (← translate "program Core;
procedure main() {
  var $strtmp0 : string := \"zz\";
  var $strtmp2 : string := \"yy\";
  var c : string := str.concat(\"a\", \"b\");
  var d : string := str.concat(c, \"c\");
  assert [a]: ($strtmp0 == \"zz\");
};")

/-- Parse `text` as `strings.core.st` and emit every procedure and every function
with a body as separate GOTO functions, as `strataLaurel laurelAnalyzeToGoto`
does, then apply its checks: the warning, if any, on its own line, followed by
the cover error or `"translated"`. -/
def translateAllProcs (text : String) : IO String := do
  let (tcPgm, Env) ← match ← typedProgram text with
    | .ok r => pure r
    | .error e => return e
  let sourceText := some text
  let mut procJsons : List
      (String × List String × CoreToGOTO.CProverGOTO.Json) := []
  for p in tcPgm.decls.filterMap (·.getProc?) do
    match procedureToGotoCtx Env p sourceText with
    | .error e => return toString e
    | .ok ctx =>
      let .ok json := CoreToGOTO.CProverGOTO.Context.toJson
        (Core.CoreIdent.toPretty p.header.name) ctx | return "json error"
      procJsons := procJsons ++
        [(Core.CoreIdent.toPretty p.header.name, ctx.covers, json)]
  let mut funcJsons : List (String × CoreToGOTO.CProverGOTO.Json) := []
  for f in tcPgm.decls.filterMap (·.getFunc?) do
    if f.body.isNone then continue
    let name := Core.CoreIdent.toPretty f.name
    match functionToGotoCtx Env f sourceText with
    | .error e => return toString e
    | .ok ctx =>
      let .ok json := CoreToGOTO.CProverGOTO.Context.toJson name ctx | return "json error"
      funcJsons := funcJsons ++ [(name, json)]
  let (warning, coverError) := CoreToGOTO.uninterpretedStringOpsPerProc procJsons funcJsons
  return "\n".intercalate (warning.toList ++ [coverError.getD "translated"])

-- Several procedures: the cover check is per procedure. Procedure `b` applies
-- `Str.Lt` but has no cover, so `a`'s cover translates; the warning names it.
/--
info: warning: Str.Lt has no CBMC 6.11 built-in and is emitted as an uninterpreted function, so an assertion over it can fail spuriously
translated
-/
#guard_msgs in
#eval do IO.println (← translateAllProcs "program Core;
procedure a() {
  var s : string;
  assume (s == \"b\");
  cover [c_a]: str.prefixof(\"b\", s);
};
procedure b() {
  var s : string;
  assert [lt]: str.lt(s, \"a\");
};")

-- `a` reaches `Str.Lt` through `outer`, which calls `inner`; `b` has none.
/--
info: warning: Str.Lt has no CBMC 6.11 built-in and is emitted as an uninterpreted function, so an assertion over it can fail spuriously
strings.core.st(6, 2): cover c_a: the procedure applies Str.Lt, which CBMC 6.11 does not interpret, so a witness CBMC reports for this cover may not exist
-/
#guard_msgs in
#eval do IO.println (← translateAllProcs "program Core;
function inner(s : string) : bool { str.lt(s, \"a\") }
function outer(s : string) : bool { inner(s) }
procedure a() {
  var s : string;
  cover [c_a]: outer(s);
};
procedure b() {
  var s : string;
  cover [c_b]: str.prefixof(\"b\", s);
};")

-- `main` reaches `Str.Lt` through its call to procedure `b`.
/--
info: warning: Str.Lt has no CBMC 6.11 built-in and is emitted as an uninterpreted function, so an assertion over it can fail spuriously
strings.core.st(10, 2): cover c_main: the procedure applies Str.Lt, which CBMC 6.11 does not interpret, so a witness CBMC reports for this cover may not exist
-/
#guard_msgs in
#eval do IO.println (← translateAllProcs "program Core;
procedure b(out r : bool) {
  var s : string;
  assume (s == \"b\");
  r := str.lt(s, \"a\");
};
procedure main() {
  var r : bool;
  call b(out r);
  cover [c_main]: r;
};")

-- A caller can compute a covered callee's argument with an uninterpreted
-- operation. The callee's cover must be checked in that caller context.
/--
info: warning: Str.ToInt has no CBMC 6.11 built-in and is emitted as an uninterpreted function, so an assertion over it can fail spuriously
strings.core.st(3, 2): cover c_a: the procedure applies Str.ToInt, which CBMC 6.11 does not interpret, so a witness CBMC reports for this cover may not exist
-/
#guard_msgs in
#eval do IO.println (← translateAllProcs "program Core;
procedure a(x : int) {
  cover [c_a]: (x == 5);
};
procedure main() {
  call a(str.to_int(\"abc\"));
};")

-- An assertion over `Str.Lt`, with no cover: the warning, and the program translates.
/--
info: warning: Str.Lt has no CBMC 6.11 built-in and is emitted as an uninterpreted function, so an assertion over it can fail spuriously
translated
-/
#guard_msgs in
#eval do IO.println (← translateAllProcs "program Core;
procedure a() {
  var s : string;
  assert [lt]: str.lt(s, \"a\");
};")

-- Several procedures and a function apply uninterpreted operators: one warning,
-- naming each operator once.
/--
info: warning: Str.Lt, Str.FromInt have no CBMC 6.11 built-in and are emitted as uninterpreted functions, so an assertion over them can fail spuriously
translated
-/
#guard_msgs in
#eval do IO.println (← translateAllProcs "program Core;
function show(n : int) : string { str.from_int(n) }
procedure a() {
  var s : string;
  assert [lt_a]: str.lt(s, \"a\");
};
procedure b() {
  var s : string;
  assert [lt_b]: str.lt(s, \"b\");
  assert [show_b]: (show(1) == \"1\");
};")

-- No uninterpreted operator: no warning. A function no procedure reaches does
-- not count.
/-- info: translated -/
#guard_msgs in
#eval do IO.println (← translateAllProcs "program Core;
function unused(s : string) : bool { str.lt(s, \"a\") }
procedure a() {
  var s : string;
  assert [pre]: str.prefixof(\"b\", s);
};")
