/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import Strata.Backends.CBMC.GOTO.CoreToGOTOPipeline
import Strata.Languages.Core.Verifier

/-! # String operations through `inlineCoreToGotoFiles`

Core programs parsed from text, so that error positions are line and column
in that text, translated by `procedureToGotoCtx` and `emitProc` as
`inlineCoreToGotoFiles` does:

- the operations and values the translation rejects for CBMC (`Re.Loop` with a bound
  that is not a solver-accepted natural-number literal, `Str.Contains`,
  `Str.IndexOf`, a string constant with a non-ASCII code point or raw `\u`
  prefix, a string of a carrier other than SMT-LIB's or a string validity predicate or
  conversion, and an unsupported quantifier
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
def typedProgram (text : String) (fileName : String := "strings.core.st") :
    IO (Except String (Core.Program × Core.Expression.TyEnv)) := do
  let inputCtx := Lean.Parser.mkInputContext text fileName
  let dctx := LoadedDialects.builtin.addDialect! Core
  let .ok pgm := StrataDDM.Elab.elabProgram dctx (← Lean.mkEmptyEnvironment 0) inputCtx
    | return .error "parse error"
  let (program, _) := Core.getProgram pgm inputCtx
  return (typeCheckCore program).mapError fun _ => "type error"

/-- Parse `text` as the Core file `strings.core.st` and translate its procedure
`main` as `coreToGotoFiles` does, without writing files; the error, or the GOTO
functions' instructions as `name: TYPE TYPE ...` lines and the names of the
symbols containing `$strtmp`. -/
def translate (text : String) : IO String := do
  let (tcPgm, Env) ← match ← typedProgram text with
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

private def procedureRejectionIsKnown (text : String)
    (fileName : String := "strings.core.st") : IO (Option Bool) := do
  let .ok (tcPgm, Env) ← typedProgram text (fileName := fileName)
    | throw (IO.userError "classifier fixture did not type check")
  let some p := tcPgm.decls.findSome? (·.getProc?)
    | throw (IO.userError "classifier fixture has no procedure")
  let cache := _root_.Core.IrrelevantAxioms.Cache.build tcPgm
  let (axioms, _) := cbmcAxiomsForProcedure tcPgm cache p (some text)
  let distincts := tcPgm.decls.filterMap fun
    | .distinct name es _ => some (name, es)
    | _ => none
  match procedureToGotoCtx Env p (some text) (axioms := axioms) (distincts := distincts) with
  | .error e => return some (procedureErrorIsCbmcKnownLimitation p axioms distincts (some text) e)
  | .ok _ => return none

private def functionRejectionIsKnown (text : String)
    (fileName : String := "strings.core.st") : IO (Option Bool) := do
  let .ok (tcPgm, Env) ← typedProgram text (fileName := fileName)
    | throw (IO.userError "classifier fixture did not type check")
  let some f := tcPgm.decls.findSome? fun
      | .func f _ => if f.body.isSome then some f else none
      | _ => none
    | throw (IO.userError "classifier fixture has no function")
  match functionToGotoCtx Env f (some text) with
  | .error e => return some (functionErrorIsCbmcKnownLimitation f (some text) e)
  | .ok _ => return none

-- Procedure refusals name the source variables, as the source expressions are
-- checked before local and formal symbols are renamed.
/-- info: some true -/
#guard_msgs in
#eval procedureRejectionIsKnown "program Core;
procedure main() {
  var n : int;
  assert [a]: str.in.re(\"ab\", re.loop(re.range(\"a\", \"z\"), 1, n));
};"

/-- info: some true -/
#guard_msgs in
#eval procedureRejectionIsKnown "program Core;
procedure main(n : int) {
  assert [a]: str.in.re(\"ab\", re.loop(re.range(\"a\", \"z\"), 1, n));
};"

-- Source file names may contain the delimiter used after formatted positions.
/-- info: some true -/
#guard_msgs in
#eval procedureRejectionIsKnown "program Core;
procedure main(n : int) {
  assert [a]: str.in.re(\"ab\", re.loop(re.range(\"a\", \"z\"), 1, n));
};" "a): b.core.st"

-- Nested statements use their own source metadata when the error is wrapped.
/-- info: some true -/
#guard_msgs in
#eval procedureRejectionIsKnown "program Core;
procedure main() {
  var n : int;
  if (true) {
    assert [a]: str.in.re(\"ab\", re.loop(re.range(\"a\", \"z\"), 1, n));
  } else {
  }
};" "a): b.core.st"

-- Quoted identifiers may contain the words used between rendered bounds.
/-- info: some true -/
#guard_msgs in
#eval procedureRejectionIsKnown "program Core;
procedure main() {
  var «a and b» : int;
  assert [a]: str.in.re(\"ab\", re.loop(re.range(\"a\", \"z\"), 1, «a and b»));
};"

-- A bound name may itself contain the complete diagnostic marker.
/-- info: some true -/
#guard_msgs in
#eval procedureRejectionIsKnown "program Core;
procedure main() {
  var «Re.Loop bounds must be natural-number literals no greater than 4294967295 to translate to CBMC, got 1» : int;
  assert [a]: str.in.re(\"ab\", re.loop(re.range(\"a\", \"z\"), 1, «Re.Loop bounds must be natural-number literals no greater than 4294967295 to translate to CBMC, got 1»));
};"

-- `old x` is checked as written, before the inout name is renamed.
/-- info: some true -/
#guard_msgs in
#eval procedureRejectionIsKnown "program Core;
procedure main(inout x : int) {
  x := 1;
  assert [a]: str.in.re(\"ab\", re.loop(re.range(\"a\", \"z\"), 1, old x));
};"

-- Function rejections report source formal names;
-- `functionErrorIsCbmcKnownLimitation` must recognize that diagnostic.
/-- info: some true -/
#guard_msgs in
#eval functionRejectionIsKnown "program Core;
function f(n : int) : regex { re.loop(str.to.re(\"a\"), 1, n) }
procedure main() { assert [a]: true; };"

/-- info: some true -/
#guard_msgs in
#eval functionRejectionIsKnown "program Core;
function f(n : int) : regex { re.loop(str.to.re(\"a\"), 1, n) }
procedure main() { assert [a]: true; };" "a): b.core.st"

/-- info: some true -/
#guard_msgs in
#eval functionRejectionIsKnown "program Core;
function f(«a and b» : int) : regex { re.loop(str.to.re(\"a\"), 1, «a and b») }
procedure main() { assert [a]: true; };"

/-- info: some true -/
#guard_msgs in
#eval functionRejectionIsKnown "program Core;
function f(«Re.Loop bounds must be natural-number literals no greater than 4294967295 to translate to CBMC, got 1» : int) : regex {
  re.loop(str.to.re(\"a\"), 1, «Re.Loop bounds must be natural-number literals no greater than 4294967295 to translate to CBMC, got 1»)
}
procedure main() { assert [a]: true; };"

/-- The error `functionToGotoCtx` reports for the first function with a body in
`text`, and whether `functionErrorIsCbmcKnownLimitation` classifies it as a
known limitation. -/
private def functionRejection (text : String) : IO String := do
  let .ok (tcPgm, Env) ← typedProgram text
    | throw (IO.userError "classifier fixture did not type check")
  let some f := tcPgm.decls.findSome? fun
      | .func f _ => if f.body.isSome then some f else none
      | _ => none
    | throw (IO.userError "classifier fixture has no function")
  match functionToGotoCtx Env f (some text) with
  | .error e => return s!"{functionErrorIsCbmcKnownLimitation f (some text) e}: {e}"
  | .ok _ => return "translated"

-- Source rejections are checked before translating a function body, so a
-- rejection later in the expression wins over an unrelated translator error.
/--
info: true: strings.core.st(2, 89): function f: Re.Loop bounds must be natural-number literals no greater than 4294967295 to translate to CBMC, got 1 and n
-/
#guard_msgs in
#eval do IO.println (← functionRejection "program Core;
function f(n : int, s : string) : bool { (fun t : string => t)(s) == \"a\" && str.in.re(s, re.loop(str.to.re(\"a\"), 1, n)) }
procedure main() { assert [a]: true; };")

-- Source-level string-carrier rejections retain their source and function context.
/--
info: true: strings.core.st(2, 32): function f: [toGotoExpr] the string type cpString is not supported; only SMT-LIB's strings are
-/
#guard_msgs in
#eval do IO.println (← functionRejection "program Core;
function f() : bool { cpstr.len(cp\"abc\") == 3 }
procedure main() { assert [a]: true; };")

-- Function-body translator errors retain the same context and string-carrier
-- type errors remain known limitations.
/--
info: true: strings.core.st(3, 28): function f: [toGotoType] the string type cpString is not supported; only SMT-LIB's strings are
-/
#guard_msgs in
#eval do IO.println (← functionRejection "program Core;
function g(n : int) : cpString;
function f(n : int) : int { cpstr.len(g(n)) }
procedure main() { assert [a]: true; };")

-- Diagnostic text in source data does not turn an unrelated translator error
-- into a known limitation.
/-- info: some false -/
#guard_msgs in
#eval functionRejectionIsKnown "program Core;
function f() : string {
  (fun t : string => t)(\"Re.Loop bounds must be natural-number literals no greater than 4294967295 to translate to CBMC, got 1 and n\")
}
procedure main() { assert [a]: true; };"

-- A function body with two different rejected operations reports the first
-- one in source order, and classifies it as a known limitation, whether the
-- operations are nested, on both sides of `&&`, or in `if` branches.
/--
info: true: strings.core.st(3, 2): function f: Str.IndexOf cannot be translated to CBMC 6.11.0: its built-in aborts CBMC's simplifier (https://github.com/diffblue/cbmc/pull/9133)
-/
#guard_msgs in
#eval do IO.println (← functionRejection "program Core;
function f(n : int, s : string) : bool {
  str.indexof(s, \"a\", 0) == 0 && str.in.re(s, re.loop(str.to.re(\"a\"), 1, n))
}
procedure main() { assert [a]: true; };")

/--
info: true: strings.core.st(3, 15): function f: Re.Loop bounds must be natural-number literals no greater than 4294967295 to translate to CBMC, got 1 and n
-/
#guard_msgs in
#eval do IO.println (← functionRejection "program Core;
function f(n : int, s : string) : bool {
  str.in.re(s, re.loop(str.to.re(\"a\"), 1, n)) && str.indexof(s, \"a\", 0) == 0
}
procedure main() { assert [a]: true; };")

/--
info: true: strings.core.st(3, 15): function f: Re.Loop bounds must be natural-number literals no greater than 4294967295 to translate to CBMC, got 1 and a non-literal expression
-/
#guard_msgs in
#eval do IO.println (← functionRejection "program Core;
function f(n : int, s : string) : bool {
  str.in.re(s, re.loop(str.to.re(\"a\"), 1, str.indexof(s, \"a\", n)))
}
procedure main() { assert [a]: true; };")

/--
info: true: strings.core.st(3, 2): function f: Str.IndexOf cannot be translated to CBMC 6.11.0: its built-in aborts CBMC's simplifier (https://github.com/diffblue/cbmc/pull/9133)
-/
#guard_msgs in
#eval do IO.println (← functionRejection "program Core;
function f(n : int, s : string) : bool {
  str.indexof(s, if str.in.re(s, re.loop(str.to.re(\"a\"), 1, n)) then \"a\" else \"b\", 0) == 0
}
procedure main() { assert [a]: true; };")

/--
info: true: strings.core.st(3, 17): function f: Str.IndexOf cannot be translated to CBMC 6.11.0: its built-in aborts CBMC's simplifier (https://github.com/diffblue/cbmc/pull/9133)
-/
#guard_msgs in
#eval do IO.println (← functionRejection "program Core;
function f(n : int, s : string) : bool {
  if n == 0 then str.indexof(s, \"a\", 0) == 0
  else str.in.re(s, re.loop(str.to.re(\"a\"), 1, n))
}
procedure main() { assert [a]: true; };")

/--
info: true: strings.core.st(3, 18): function f: Re.Loop bounds must be natural-number literals no greater than 4294967295 to translate to CBMC, got 1 and n
-/
#guard_msgs in
#eval do IO.println (← functionRejection "program Core;
function f(n : int, s : string) : bool {
  if str.in.re(s, re.loop(str.to.re(\"a\"), 1, n)) then str.indexof(s, \"a\", 0) == 0
  else str.contains(s, \"a\")
}
procedure main() { assert [a]: true; };")

-- Header type failures happen before expression translation. The procedure
-- classifier must recognize the exact `toGotoType` error for nested input and
-- output types as a known limitation.
/-- info: some true -/
#guard_msgs in
#eval procedureRejectionIsKnown "program Core;
procedure main(x : Map cpString u8String) {
  assert [a]: true;
};"

/-- info: some true -/
#guard_msgs in
#eval procedureRejectionIsKnown "program Core;
procedure main(out x : u32String) {
};"

-- Only string-carrier refusals are known limitations: other `toGotoType`
-- failures, such as a function-typed parameter, stay internal on the
-- procedure and function routes.
/-- info: some false -/
#guard_msgs in
#eval procedureRejectionIsKnown "program Core;
procedure main(f : int -> int) {
  assert [a]: true;
};"

/-- info: some false -/
#guard_msgs in
#eval functionRejectionIsKnown "program Core;
function f(g : int -> int) : bool { true }
procedure main() { assert [a]: true; };"

-- The function classifier recognizes carrier refusals in parameter and return
-- types.
/-- info: some true -/
#guard_msgs in
#eval functionRejectionIsKnown "program Core;
function f() : cpString { cp\"a\" }
procedure main() { assert [a]: true; };"

-- An operator's result type is translated when the operator is applied, so a
-- carrier that occurs only there is a known limitation on the procedure route,
-- for a declared function and for a built-in operator.
/-- info: some true -/
#guard_msgs in
#eval procedureRejectionIsKnown "program Core;
function g(n : int) : cpString;
procedure main() {
  assert [a]: cpstr.len(g(1)) == 3;
};"

/-- info: some true -/
#guard_msgs in
#eval procedureRejectionIsKnown "program Core;
procedure main() {
  assert [a]: cpstr.len(cpstr.from_int(1)) == 1;
};"

-- The function route translates operator result types in its body the same way.
/-- info: some true -/
#guard_msgs in
#eval functionRejectionIsKnown "program Core;
function g(n : int) : cpString;
function f(n : int) : int { cpstr.len(g(n)) }
procedure main() { assert [a]: true; };"

-- An unrelated translation failure reached first remains internal on both
-- routes, even though the expression also applies an operator with a carrier
-- result type.
/-- info: some false -/
#guard_msgs in
#eval procedureRejectionIsKnown "program Core;
function f7(a : int, b : int, c : int, d : int, e : int, f : int, g : int) : bool;
function g(n : int) : cpString;
procedure main() {
  assert [a]: f7(1, 2, 3, 4, 5, 6, 7) || cpstr.len(g(1)) == 3;
};"

/-- info: some false -/
#guard_msgs in
#eval functionRejectionIsKnown "program Core;
function f7(a : int, b : int, c : int, d : int, e : int, f : int, g : int) : bool;
function g(n : int) : cpString;
function f(n : int) : bool { f7(1, 2, 3, 4, 5, 6, 7) || cpstr.len(g(n)) == 3 }
procedure main() { assert [a]: true; };"

-- The shared type-error probe requires exact equality; an internal diagnostic
-- that merely ends in a real `toGotoType` error remains internal.
#guard Lambda.gotoTypeErrorMatches [.u8String] [""]
  (Lambda.strCarrierTypeError .bytes)
#guard !Lambda.gotoTypeErrorMatches [.u8String] [""]
  f!"internal translation failure: {Lambda.strCarrierTypeError .bytes}"
#guard !Lambda.gotoTypeErrorMatches [.arrow .int .int] [""]
  f!"[toGotoType] Function types not supported in GOTO translation"

-- A rejected operation later in a function body is reported before an unrelated
-- translation failure encountered first.
/-- info: some true -/
#guard_msgs in
#eval functionRejectionIsKnown "program Core;
function f7(a : int, b : int, c : int, d : int, e : int, f : int, g : int) : bool;
function f(n : int) : bool {
  f7(1, 2, 3, 4, 5, 6, 7) && str.in.re(\"a\", re.loop(str.to.re(\"a\"), 1, n))
}
procedure main() { assert [a]: true; };" "[functionToGotoCtx]x.core.st"

/-- The error `procedureToGotoCtx` reports for the first procedure in `text`,
and whether `procedureErrorIsCbmcKnownLimitation` classifies it as a known
limitation. -/
private def procedureRejection (text : String) : IO String := do
  let .ok (tcPgm, Env) ← typedProgram text
    | throw (IO.userError "classifier fixture did not type check")
  let some p := tcPgm.decls.findSome? (·.getProc?)
    | throw (IO.userError "classifier fixture has no procedure")
  match procedureToGotoCtx Env p (some text) with
  | .error e => return s!"{procedureErrorIsCbmcKnownLimitation p [] [] (some text) e}: {e}"
  | .ok _ => return "translated"

-- Seven-argument applications are not implemented. Their internal errors must
-- not become known limitations merely because a string argument contains a
-- `Re.Loop` diagnostic as data, with its source position or a source name.
/-- info: some false -/
#guard_msgs in
#eval procedureRejectionIsKnown "program Core;
function f7(a : string, b : int, c : int, d : int, e : int, f : int, g : int) : bool;
procedure main() {
  var n : int;
  assert [q]: f7(\"strings.core.st(4, 2): Re.Loop bounds must be natural-number literals no greater than 4294967295 to translate to CBMC, got 1 and n\", 1, 2, 3, 4, 5, 6);
};"

/-- info: some false -/
#guard_msgs in
#eval procedureRejectionIsKnown "program Core;
function g7(a : int, b : int, c : int, d : int, e : int, f : int, g : string) : bool;
procedure main() {
  var «z\")» : int;
  assert [q]: g7(1, 2, 3, 4, 5, 6, \"Re.Loop bounds must be natural-number literals no greater than 4294967295 to translate to CBMC, got 1 and z\");
};" "[procedureToGotoCtx]x.core.st"

-- A rejected operation is reported, on source names, before an unrelated
-- internal error that the translation would meet first.
/--
info: true: strings.core.st(6, 2): Re.Loop bounds must be natural-number literals no greater than 4294967295 to translate to CBMC, got 1 and n
-/
#guard_msgs in
#eval do IO.println (← procedureRejection "program Core;
function f7(a : string, b : int, c : int, d : int, e : int, f : int, g : int) : bool;
procedure main() {
  var n : int;
  assert [q]: f7(\"Re.Loop bounds must be natural-number literals no greater than 4294967295 to translate to CBMC, got \", 1, 2, 3, 4, 5, 6);
  assert [a]: str.in.re(\"ab\", re.loop(re.range(\"a\", \"z\"), 1, n));
};")

/--
info: true: strings.core.st(6, 2): Re.Loop bounds must be natural-number literals no greater than 4294967295 to translate to CBMC, got 1 and z")
-/
#guard_msgs in
#eval do IO.println (← procedureRejection "program Core;
function g7(a : int, b : int, c : int, d : int, e : int, f : int, g : string) : bool;
procedure main() {
  var «z\")» : int;
  assert [q]: g7(1, 2, 3, 4, 5, 6, \"Re.Loop bounds must be natural-number literals no greater than 4294967295 to translate to CBMC, got 1 and z\");
  assert [a]: str.in.re(\"ab\", re.loop(re.range(\"a\", \"z\"), 1, «z\")»));
};")

-- Refusals name source variables: formals, outputs, locals and `old` operands.
-- The first rejected operation in source order is reported: contract clauses
-- before the body (free clauses are not translated), an `if` condition before
-- its branches, and nested
-- statements at their own position.
/--
info: true: strings.core.st(4, 2): Re.Loop bounds must be natural-number literals no greater than 4294967295 to translate to CBMC, got 1 and old x
-/
#guard_msgs in
#eval do IO.println (← procedureRejection "program Core;
procedure main(inout x : int) {
  x := 1;
  assert [a]: str.in.re(\"ab\", re.loop(re.range(\"a\", \"z\"), 1, old x));
};")

/--
info: true: strings.core.st(5, 2): Re.Loop bounds must be natural-number literals no greater than 4294967295 to translate to CBMC, got 1 and r
-/
#guard_msgs in
#eval do IO.println (← procedureRejection "program Core;
procedure main(n : int, out r : int)
spec {
  free requires (str.in.re(\"ab\", re.loop(re.range(\"a\", \"z\"), 1, n)));
  ensures (str.in.re(\"ab\", re.loop(re.range(\"a\", \"z\"), 1, r)));
} {
  assert [a]: str.in.re(\"ab\", re.loop(re.range(\"a\", \"z\"), 1, n));
};")

/--
info: true: strings.core.st(4, 2): Str.IndexOf cannot be translated to CBMC 6.11.0: its built-in aborts CBMC's simplifier (https://github.com/diffblue/cbmc/pull/9133)
-/
#guard_msgs in
#eval do IO.println (← procedureRejection "program Core;
procedure main(n : int, s : string) {
  var k : int;
  if (str.indexof(s, \"a\", 0) == k) {
    assert [a]: str.in.re(s, re.loop(re.range(\"a\", \"z\"), 1, n));
  } else {
  }
};")

/--
info: true: strings.core.st(5, 4): Re.Loop bounds must be natural-number literals no greater than 4294967295 to translate to CBMC, got 1 and k
-/
#guard_msgs in
#eval do IO.println (← procedureRejection "program Core;
procedure main(n : int, s : string) {
  var k : int;
  if (n == 0) {
    assert [a]: str.in.re(s, re.loop(re.range(\"a\", \"z\"), 1, k)) && str.indexof(s, \"a\", 0) == 0;
  } else {
    assert [b]: str.contains(s, \"a\");
  }
};")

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
info: strings.core.st(4, 2): Re.Loop bounds must be natural-number literals no greater than 4294967295 to translate to CBMC, got 1 and n
-/
#guard_msgs in
#eval do IO.println (← translate "program Core;
procedure main() {
  var n : int;
  assert [a]: str.in.re(\"ab\", re.loop(re.range(\"a\", \"z\"), 1, n));
};")

/--
info: strings.core.st(4, 2): Str.IndexOf cannot be translated to CBMC 6.11.0: its built-in aborts CBMC's simplifier (https://github.com/diffblue/cbmc/pull/9133)
-/
#guard_msgs in
#eval do IO.println (← translate "program Core;
procedure main() {
  var s : string;
  assert [a]: (str.indexof(s, \"a\", 0) == 0);
};")

/--
info: strings.core.st(4, 2): Str.Contains cannot be translated to CBMC 6.11.0: its built-in aborts CBMC's simplifier (https://github.com/diffblue/cbmc/pull/9133)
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
info: strings.core.st(2, 35): function first: Str.IndexOf cannot be translated to CBMC 6.11.0: its built-in aborts CBMC's simplifier (https://github.com/diffblue/cbmc/pull/9133)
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

-- A string of another carrier (here the `cpString` of a string outside SMT-LIB's alphabet) is
-- rejected where a reached function returns it, rather than leaving the function uninterpreted.
/--
info: strings.core.st(4, 2): [toGotoType] the string type cpString is not supported; only SMT-LIB's strings are
-/
#guard_msgs in
#eval do IO.println (← translate "program Core;
function f(n : int) : cpString { cp\"a\\u{e0001}b\" }
procedure main() {
  assert [bad]: (cpstr.len(f(1)) == 3);
};")

-- The same string in an irrelevant axiom is omitted with a warning, consistently with the
-- other rejected string forms.
/--
info: warning: strings.core.st(3, 44): axiom outside: [toGotoExpr] the string type cpString is not supported; only SMT-LIB's strings are; omitted because Core's irrelevant-axiom analysis does not reach it from procedure main
main: DECL ASSIGN ASSUME ASSERT ASSERT END_FUNCTION
temporaries: []
-/
#guard_msgs in
#eval do IO.println (← translate "program Core;
function g(n : int) : cpString;
axiom [outside]: (forall n : int :: g(n) == cp\"a\\u{e0001}b\");
procedure main() {
  var x : int;
  assume (x == 1);
  assert [int_bad]: (x == 2);
  assert [int_ok]: (x == 1);
};")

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
info: warning: strings.core.st(3, 40): axiom axk: Str.IndexOf cannot be translated to CBMC 6.11.0: its built-in aborts CBMC's simplifier (https://github.com/diffblue/cbmc/pull/9133); omitted because Core's irrelevant-axiom analysis does not reach it from procedure main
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
info: warning: strings.core.st(2, 13): axiom ax: Str.IndexOf cannot be translated to CBMC 6.11.0: its built-in aborts CBMC's simplifier (https://github.com/diffblue/cbmc/pull/9133); omitted because Core's irrelevant-axiom analysis does not reach it from procedure main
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

-- The classifier follows the axiom translator's binder-first error order even
-- when another rejected operation appears first in the expression.
/-- info: some true -/
#guard_msgs in
#eval procedureRejectionIsKnown "program Core;
function g(s : string) : int;
axiom [ax]: str.contains(\"a\", \"b\") || (forall s : string :: g(s) == 0);
procedure main() {
  var x : int;
  cover [c]: (x == 1);
};" "a): b.core.st"

-- A later known rejection in an axiom must not replace an unrelated internal
-- translation failure encountered first.
/-- info: some false -/
#guard_msgs in
#eval procedureRejectionIsKnown "program Core;
function f7(a : int, b : int, c : int, d : int, e : int, f : int, g : int) : bool;
axiom [ax]: (forall n : int ::
  f7(1, 2, 3, 4, 5, 6, 7) || str.in.re(\"a\", re.loop(str.to.re(\"a\"), 1, n)));
procedure main() {
  var x : int;
  cover [c]: (x == 1);
};"

-- A carrier type that occurs only in an axiom is rejected while translating
-- that axiom. The classifier must recognize the exact `toGotoType` error with
-- the axiom's prefix, here for the result type of `g`.
/-- info: some true -/
#guard_msgs in
#eval procedureRejectionIsKnown "program Core;
function g(n : int) : cpString;
axiom [ax]: (forall n : int :: cpstr.len(g(n)) == 3);
procedure main() {
  var x : int;
  x := cpstr.len(g(1));
  assert [a]: x == 3;
};"

-- A quantifier binder of a carrier type is translated with `toGotoType` too.
/-- info: some true -/
#guard_msgs in
#eval procedureRejectionIsKnown "program Core;
function h(s : u8String) : int;
axiom [ax]: (forall s : u8String :: h(s) == 3);
procedure main() {
  var x : int;
  x := h(u8\"a\");
  assert [a]: x == 3;
};"

-- Distinct declarations translate each constant at its declared type.
/-- info: some true -/
#guard_msgs in
#eval procedureRejectionIsKnown "program Core;
const a : cpString;
const b : cpString;
distinct [ab]: [a, b];
procedure main() {
  assert [t]: true;
};"

-- An unrelated translation failure reached first in the same axiom remains
-- internal, even though the axiom also contains a carrier type.
/-- info: some false -/
#guard_msgs in
#eval procedureRejectionIsKnown "program Core;
function f7(a : int, b : int, c : int, d : int, e : int, f : int, g : int) : bool;
function g(n : int) : cpString;
axiom [ax]: (forall n : int :: f7(1, 2, 3, 4, 5, 6, 7) || cpstr.len(g(n)) == 3);
procedure main() {
  var x : int;
  x := cpstr.len(g(1));
  assert [a]: x == 3;
};"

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
info: strings.core.st(3, 20): axiom ax: Str.IndexOf cannot be translated to CBMC 6.11.0: its built-in aborts CBMC's simplifier (https://github.com/diffblue/cbmc/pull/9133)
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
info: strings.core.st(2, 34): function find: Str.IndexOf cannot be translated to CBMC 6.11.0: its built-in aborts CBMC's simplifier (https://github.com/diffblue/cbmc/pull/9133)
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
info: strings.core.st(2, 34): function find: Str.IndexOf cannot be translated to CBMC 6.11.0: its built-in aborts CBMC's simplifier (https://github.com/diffblue/cbmc/pull/9133)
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
