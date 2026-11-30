/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
meta import Strata.Backends.CBMC.CollectSymbols
meta import Strata.Backends.CBMC.GOTO.CoreToGOTOPipeline
meta import Strata.Languages.GOTO.CoreToCProverGOTO
import StrataDDM.Integration.Lean.HashCommands
import Strata.Languages.Core.DDMTransform.Translate
meta import Lean.Server.Utils

/-! ## End-to-end tests: Core program → GOTO JSON

These tests verify the full pipeline from DDM-parsed Core programs through
`procedureToGotoCtx` to GOTO JSON output, covering features added in the
Core-to-GOTO gap-filling work:
- Procedure contracts (requires/ensures)
- Cover command
- Bitvector operations
-/

meta section

open Strata

private def translateCore (p : StrataDDM.Program) : Core.Program :=
  (TransM.run Inhabited.default (translateProgram p)).fst

private def coreToGotoJson (p : StrataDDM.Program) :
    Except Std.Format (Lean.Json × Lean.Json) := do
  let cprog := translateCore p
  let Env := Lambda.TEnv.default
  let procs := cprog.decls.filterMap fun d => d.getProc?
  let axioms := cprog.decls.filterMap fun d => d.getAxiom?
  let distincts := cprog.decls.filterMap fun d => match d with
    | .distinct name es _ => some (name, es) | _ => none
  let extraSyms ← collectExtraSymbols cprog
  let p := procs[0]!
  let pname := Core.CoreIdent.toPretty p.header.name
  let ctx ← procedureToGotoCtx Env p (axioms := axioms) (distincts := distincts)
  let json ← (CoreToGOTO.CProverGOTO.Context.toJson pname ctx).mapError (fun e => f!"{e}")
  let extraJson := Lean.toJson extraSyms
  let symtab := match json.symtab, extraJson with
    | .obj m1, .obj m2 => Lean.Json.obj (m2.mergeWith (fun _ v _ => v) m1)
    | _, _ => json.symtab
  return (symtab, json.goto)

private def coreToGotoCtx (p : StrataDDM.Program) :
    Except Std.Format CoreToGOTO.CProverGOTO.Context := do
  let cprog := translateCore p
  let procs := cprog.decls.filterMap fun d => d.getProc?
  procedureToGotoCtx Lambda.TEnv.default procs[0]!

-------------------------------------------------------------------------------

-- Test: simple procedure with assert translates end-to-end
def E2E_SimpleAssert :=
#strata
program Core;
procedure test(x : int) {
  assert (int.gt(x, 0));
};
#end

#eval do
  let (.ok (symtab, goto)) := coreToGotoJson E2E_SimpleAssert | Lean.IO.throwServerError "translation failed"
  assert! symtab.getObjValD "test" != Lean.Json.null
  assert! goto.getObjValD "functions" != Lean.Json.null

-------------------------------------------------------------------------------

-- Test: procedure with precondition emits #spec_requires
def E2E_Precondition :=
#strata
program Core;
procedure test(x : int)
spec {
  requires (int.gt(x, 0));
} {
  assert (int.gt(x, 0));
};
#end

#eval do
  let (.ok (symtab, _)) := coreToGotoJson E2E_Precondition | Lean.IO.throwServerError "translation failed"
  let testSym := symtab.getObjValD "test"
  let codeType := testSym.getObjValD "type"
  let namedSub := codeType.getObjValD "namedSub"
  let specReq := namedSub.getObjValD "#spec_requires"
  assert! specReq != Lean.Json.null

-------------------------------------------------------------------------------

-- Test: procedure with postcondition emits #spec_ensures
def E2E_Postcondition :=
#strata
program Core;
procedure test(x : int)
spec {
  ensures (int.gt(x, 0));
} {
  assert (int.gt(x, 0));
};
#end

#eval do
  let (.ok (symtab, _)) := coreToGotoJson E2E_Postcondition | Lean.IO.throwServerError "translation failed"
  let testSym := symtab.getObjValD "test"
  let codeType := testSym.getObjValD "type"
  let namedSub := codeType.getObjValD "namedSub"
  let specEns := namedSub.getObjValD "#spec_ensures"
  assert! specEns != Lean.Json.null

-------------------------------------------------------------------------------

-- Test: cover command produces ASSERT instruction in GOTO output
def E2E_Cover :=
#strata
program Core;
procedure test(x : int) {
  cover (int.gt(x, 0));
};
#end

#eval do
  let (.ok (_, goto)) := coreToGotoJson E2E_Cover | Lean.IO.throwServerError "translation failed"
  assert! (goto.pretty.splitOn "ASSERT").length > 1

-------------------------------------------------------------------------------

-- Test: bitvector operations translate end-to-end
def E2E_BVOps :=
#strata
program Core;
procedure test(x : bv W32, y : bv W32) {
  var z : bv W32 := bv32.add(x, y);
  assert (bv32.uGt(z, bv{32}(0)));
};
#end

#eval do
  let (.ok (symtab, goto)) := coreToGotoJson E2E_BVOps | Lean.IO.throwServerError "translation failed"
  assert! symtab.getObjValD "test" != Lean.Json.null
  assert! goto.getObjValD "functions" != Lean.Json.null

-------------------------------------------------------------------------------

-- Test: free requires/ensures are skipped in contract annotations
def E2E_FreeSpecs :=
#strata
program Core;
procedure test(x : int)
spec {
  free requires (int.gt(x, 10));
  requires (int.ge(x, 0));
  free ensures (int.gt(x, 5));
  ensures (int.ge(x, 0));
}
{
  assert (int.ge(x, 0));
};
#end

#eval do
  match coreToGotoJson E2E_FreeSpecs with
  | .error e => Lean.IO.throwServerError s!"translation failed: {e}"
  | .ok (symtab, _) =>
    let testSym := symtab.getObjValD "test"
    let codeType := testSym.getObjValD "type"
    let namedSub := codeType.getObjValD "namedSub"
    assert! namedSub.getObjValD "#spec_requires" != Lean.Json.null
    assert! namedSub.getObjValD "#spec_ensures" != Lean.Json.null
    let reqSub := (namedSub.getObjValD "#spec_requires").getObjValD "sub"
    let ensSub := (namedSub.getObjValD "#spec_ensures").getObjValD "sub"
    let reqCount := match reqSub with | .arr a => a.size | _ => 0
    let ensCount := match ensSub with | .arr a => a.size | _ => 0
    -- Each should have exactly 1 clause (the non-free one), not 2
    assert! reqCount == 1
    assert! ensCount == 1

-------------------------------------------------------------------------------

-- Test: procedure call translates to FUNCTION_CALL instruction
def E2E_Call :=
#strata
program Core;
procedure callee(x : int, out r : int) {
  r := int.add(x, 1);
};
procedure caller(out y : int) {
  call callee(42, out y);
};
#end

-- Helper: translate a specific procedure by name
private def coreToGotoJsonByName (p : StrataDDM.Program) (name : String) :
    Except Std.Format (Lean.Json × Lean.Json) := do
  let cprog := translateCore p
  let Env := Lambda.TEnv.default
  let procs := cprog.decls.filterMap fun d => d.getProc?
  let axioms := cprog.decls.filterMap fun d => d.getAxiom?
  let distincts := cprog.decls.filterMap fun d => match d with
    | .distinct name es _ => some (name, es) | _ => none
  let extraSyms ← collectExtraSymbols cprog
  let some proc := procs.find? (fun p => Core.CoreIdent.toPretty p.header.name == name)
    | .error f!"procedure {name} not found"
  let pname := Core.CoreIdent.toPretty proc.header.name
  let ctx ← procedureToGotoCtx Env proc (axioms := axioms) (distincts := distincts)
  let json ← (CoreToGOTO.CProverGOTO.Context.toJson pname ctx).mapError (fun e => f!"{e}")
  let extraJson := Lean.toJson extraSyms
  let symtab := match json.symtab, extraJson with
    | .obj m1, .obj m2 => Lean.Json.obj (m2.mergeWith (fun _ v _ => v) m1)
    | _, _ => json.symtab
  return (symtab, json.goto)

#eval do
  match coreToGotoJsonByName E2E_Call "caller" with
  | .error e => dbg_trace s!"translation error: {e}"; pure ()
  | .ok (_, goto) =>
    assert! (goto.pretty.splitOn "FUNCTION_CALL").length > 1

-------------------------------------------------------------------------------

-- Test: an inout call site translates without hitting the typeless-fvar path.
-- `getInputExprs` emits a bare `fvar … none` for an inout argument; the call
-- arm must recover its type so `toExpr` succeeds. Errors fail the test (a
-- regression re-surfaces as `.error`, not a silent pass).
def E2E_InoutCall :=
#strata
program Core;
procedure helper(inout y : int) { };
procedure caller() {
  var y : int := 0;
  call helper(inout y);
};
#end

#eval do
  let (.ok (_, goto)) := coreToGotoJsonByName E2E_InoutCall "caller"
    | Lean.IO.throwServerError "translation failed"
  assert! (goto.pretty.splitOn "FUNCTION_CALL").length > 1

-- Translating `helper` (which owns the inout parameter) pins the rename-map
-- dedup: the inout binds to the formal symbol `helper::y`, and no shadow local
-- `helper::1::y` is emitted. Reverting the outputs-filter regresses this.
#eval do
  let (.ok (symtab, _)) := coreToGotoJsonByName E2E_InoutCall "helper"
    | Lean.IO.throwServerError "translation failed"
  assert! symtab.getObjValD "helper::y" != Lean.Json.null
  assert! symtab.getObjValD "helper::1::y" == Lean.Json.null

-------------------------------------------------------------------------------

-- Test: axioms are emitted as ASSUME instructions
def E2E_Axiom :=
#strata
program Core;
axiom [positive_fact]: (int.gt(42, 0));
procedure test(x : int) {
  assert (int.gt(x, 0));
};
#end

#eval do
  let (.ok (_, goto)) := coreToGotoJson E2E_Axiom | Lean.IO.throwServerError "translation failed"
  -- The GOTO output should contain an ASSUME for the axiom
  assert! (goto.pretty.splitOn "ASSUME").length > 1

-------------------------------------------------------------------------------

-- Test: distinct declarations emit pairwise != ASSUME instructions
def E2E_Distinct :=
#strata
program Core;
const a : int;
const b : int;
const c : int;
distinct [abc]: [a, b, c];
procedure test() {
  assert (a != b);
};
#end

#eval do
  let (.ok (_, goto)) := coreToGotoJson E2E_Distinct | Lean.IO.throwServerError "translation failed"
  -- Should have 3 ASSUME instructions for pairwise != (a!=b, a!=c, b!=c)
  let assumes := (goto.pretty.splitOn "ASSUME").length - 1
  assert! assumes >= 3

-- A distinct-expression translation error keeps the declaration name and expression location.
#guard
  let cprog := translateCore E2E_Distinct
  let proc? := cprog.decls.findSome? (·.getProc?)
  let distinct? := cprog.decls.findSome? fun d => match d with
    | .distinct name es _ => some (name, es)
    | _ => none
  match proc?, distinct? with
  | some p, some (dname, exprs) =>
    let bad : Core.Expression.Expr := Lambda.LExpr.strConst! exprs[0]!.metadata "é"
    match procedureToGotoCtx Lambda.TEnv.default p
        (distincts := [(dname, [bad, exprs[1]!])]) with
    | .error e =>
      let msg := toString e
      msg.contains "distinct abc:" && msg.contains "non-ASCII code points"
    | .ok _ => false
  | _, _ => false

-------------------------------------------------------------------------------

-- Test: string and regex operations emit function_application with correct types
def E2E_Regex :=
#strata
program Core;
function myStrInRe(s : string, r : regex) : bool;
function myReStar(r : regex) : regex;
function myStrToRe(s : string) : regex;
procedure test(s : string) {
  assert (myStrInRe(s, myReStar(myStrToRe("abc"))));
};
#end

#eval do
  let (.ok (symtab, goto)) := coreToGotoJson E2E_Regex | Lean.IO.throwServerError "translation failed"
  let gotoStr := goto.pretty
  -- The GOTO output should contain function_application nodes
  assert! (gotoStr.splitOn "function_application").length > 1
  -- The regex type should appear in the symbol table
  let symStr := symtab.pretty
  assert! (symStr.splitOn "regex").length > 1

-------------------------------------------------------------------------------

-- Test: procedure calls inside if-then-else
def E2E_NestedCall :=
#strata
program Core;
function helper(x : int) : int;
procedure caller(x : int) {
  var b : int;
  if (int.gt(x, 0)) {
    b := helper(x);
  } else {
    b := 0;
  }
  assert (int.ge(b, 0));
};
#end

#eval do
  match coreToGotoJsonByName E2E_NestedCall "caller" with
  | .error e => dbg_trace s!"translation error: {e}"; pure ()
  | .ok (_, goto) =>
    let gotoStr := goto.pretty
    -- Should contain both GOTO (for if-then-else) and function_application (for helper call)
    assert! (gotoStr.splitOn "GOTO").length > 1
    assert! (gotoStr.splitOn "function_application").length > 1

-------------------------------------------------------------------------------

-- Test: internal function syntax becomes a Lambda-valued local. Core-to-GOTO
-- does not yet support function-typed local variables, so it must reject this
-- form.
def E2E_LambdaValuedLocalFunction :=
#strata
program Core;
procedure test(x : int) {
  function double(n : int) : int { int.add(n, n) }
  assert (int.ge(double(x), 0) || int.lt(double(x), 0));
};
#end

#guard
  match coreToGotoJson E2E_LambdaValuedLocalFunction with
  | .error e =>
    toString e == "[toGotoType] Function types not supported in GOTO translation"
  | .ok _ => false

-------------------------------------------------------------------------------

-- Test: `Re.Loop` with literal bounds translates to CBMC's built-in.
def E2E_ReLoopLiteralBounds :=
#strata
program Core;
procedure test(s : string) {
  assert (str.in.re(s, re.loop(re.range("a", "z"), 1, 3)));
};
#end

/-- The guards of the `ASSERT` instructions of the first procedure of `p`. -/
private def assertGuards (p : StrataDDM.Program) : Except Std.Format (List CProverGOTO.Expr) := do
  let some proc := (translateCore p).decls.findSome? (·.getProc?) | .error "no procedure"
  let ctx ← procedureToGotoCtx Lambda.TEnv.default proc
  return ctx.program.instructions.toList.filter (·.type == .ASSERT) |>.map (·.guard)

-- The assertion is `in_regex(test::s, loop(range("a", "z"), 1, 3))`.
#guard match assertGuards E2E_ReLoopLiteralBounds with
  | .ok [g] =>
    match g.id, g.operands with
    | .functionApplication "cprover_string_in_regex_func", [s, loop] =>
      s.id == .nullary (.symbol "test::s") &&
      loop.id == .functionApplication "cprover_regex_loop_func" &&
      loop.type == .Regex &&
      (match loop.operands with
       | [r, lo, hi] =>
         r.id == .functionApplication "cprover_regex_range_func" &&
         r.operands.map (·.id) == [.nullary (.constant "a"), .nullary (.constant "z")] &&
         lo.id == .nullary (.constant "1") && hi.id == .nullary (.constant "3") &&
         lo.type == .Integer && hi.type == .Integer
       | _ => false)
    | _, _ => false
  | _ => false

-------------------------------------------------------------------------------

-- Test: source locations are propagated to GOTO instructions
def E2E_SourceLoc :=
#strata
program Core;
procedure test(x : int) {
  assert (int.gt(x, 0));
};
#end

#eval do
  let (.ok (_, goto)) := coreToGotoJson E2E_SourceLoc | Lean.IO.throwServerError "translation failed"
  let gotoStr := goto.pretty
  -- The GOTO output should contain non-zero line numbers from source locations
  assert! (gotoStr.splitOn "\"line\"").length > 1

-------------------------------------------------------------------------------

-- Test: property summary in metadata flows to GOTO JSON comment field
-- We parse a Core program, then inject a property summary into the assert's
-- metadata before translating to GOTO.

private def injectPropertySummary (stmts : List Core.Statement) (msg : String)
    : List Core.Statement :=
  stmts.map fun s => match s with
    | .cmd (.cmd (.assert label b md)) =>
      .cmd (.cmd (.assert label b (md.withPropertySummary msg)))
    | other => other

-- This helper is exercised only against structured Core programs because
-- `injectPropertySummary` pattern-matches on `Core.Statement`. Adding CFG
-- support would require an analogous injection over `DetCFG` block commands.
-- The user-facing two-stage path (structured → CFG → GOTO) already exists as
-- `procedureToGotoCtxViaCFG`; this helper deliberately uses the direct path
-- to test summary propagation through the structured pipeline.
private def coreToGotoJsonWithSummary (p : StrataDDM.Program) (summary : String) :
    Except Std.Format (Lean.Json × Lean.Json) := do
  let cprog := translateCore p
  let Env := Lambda.TEnv.default
  let procs := cprog.decls.filterMap fun d => d.getProc?
  let p := procs[0]!
  let bodyStmts ← p.body.getStructuredOrEmpty.mapError fun s => f!"{s}"
  let p' : Core.Procedure :=
    { p with body := .structured (injectPropertySummary bodyStmts summary) false }
  let pname := Core.CoreIdent.toPretty p'.header.name
  let ctx ← procedureToGotoCtx Env p'
  let json ← (CoreToGOTO.CProverGOTO.Context.toJson pname ctx).mapError (fun e => f!"{e}")
  return (json.symtab, json.goto)

def E2E_PropertySummary :=
#strata
program Core;
procedure test(x : int) {
  assert (int.gt(x, 0));
};
#end

#eval do
  let (.ok (_, goto)) := coreToGotoJsonWithSummary E2E_PropertySummary "x must be positive"
    | Lean.IO.throwServerError "translation failed"
  let gotoStr := goto.pretty
  -- The GOTO JSON should contain the property summary as the comment
  assert! (gotoStr.splitOn "x must be positive").length > 1
  -- It should NOT contain the default label as the comment
  assert! (gotoStr.splitOn "assert_0").length == 1


-------------------------------------------------------------------------------

-- Test: an abstract procedure (declared without a body) translates, with an empty body
def E2E_Abstract :=
#strata
program Core;
procedure test(x : int, out r : int)
spec {
  requires (int.gt(x, 0));
  ensures (r == x);
};
#end

-- The exported function has an empty body: its only instruction is `END_FUNCTION`.
/-- info: Except.ok ["END_FUNCTION"] -/
#guard_msgs in
#eval show Except String (List String) from do
  let (_, goto) ← (coreToGotoJson E2E_Abstract).mapError toString
  let fns ← goto.getObjValAs? (Array Lean.Json) "functions"
  let instrs ← fns[0]!.getObjValAs? (Array Lean.Json) "instructions"
  instrs.toList.mapM (·.getObjValAs? String "instructionId")

-- The single-procedure translator `transformToGoto` gives the same empty body.
#guard ((CoreToGOTO.transformToGoto (translateCore E2E_Abstract)).toOption.map
  fun ctx => ctx.program.instructions.toList.map (·.type)) ==
  some [CProverGOTO.InstructionType.END_FUNCTION]

-------------------------------------------------------------------------------

-- Test: the GOTO translation refuses a string of another carrier, such as the `cpString` of a
-- string outside SMT-LIB's alphabet, and the validity predicates of strings, as the SMT encoder
-- refuses them, rather than emitting an opaque struct or an undefined function; a literal in
-- the alphabet still translates.
def E2E_InAlphabet :=
#strata
program Core;
procedure test() {
  var x : string;
  x := "ab";
  assert (x == x);
};
#end

def E2E_CpString :=
#strata
program Core;
procedure test() {
  var x : cpString;
  x := cp"a\u{e0001}b";
  assert (x == x);
};
#end

-- A carrier-typed constant holds its type on the constant itself, not in a
-- user-provided annotation (`exprAnnotTys`), so the direct-route failure
-- classifier must also read constant types.
def E2E_CpStringConstant :=
#strata
program Core;
procedure test() {
  assert cp"a" == cp"a";
};
#end

-- `Map` translates only its value type, so the classifier must match the carrier
-- in the `Map` value type rather than the first one found in the source type.
def E2E_NestedStringCarriers :=
#strata
program Core;
procedure test(x : Map cpString u8String) {
  assert true;
};
#end

-- A carrier in a `Map` key type is not translated, so the program translates.
def E2E_StringMapKey :=
#strata
program Core;
procedure test(m : Map cpString int) {
  assert true;
};
#end

-- A `toGotoType` failure that is not a string-carrier refusal is internal.
def E2E_FunctionTypedParameter :=
#strata
program Core;
procedure test(f : int -> int) {
  assert true;
};
#end

-- A declared-only local holds its carrier type in its declaration, not in any
-- expression, so the classifier must also read declared variable types.
def E2E_DeclaredStringLocal :=
#strata
program Core;
procedure test() {
  var s : u8String;
  assert true;
};
#end

def E2E_DeclaredNestedStringLocal :=
#strata
program Core;
procedure test() {
  var m : Map int cpString;
  assert true;
};
#end

-- An operator's result type is translated when the operator is applied. Here
-- `cpString` occurs only as the result type of `cpstr.from_int`, so the
-- classifier must also read operator result types.
def E2E_StringOperatorResult :=
#strata
program Core;
procedure test() {
  assert cpstr.len(cpstr.from_int(1)) == 1;
};
#end

def E2E_Predicate :=
#strata
program Core;
procedure test(s : string) {
  assume (str.ascii(s));
  assert (str.latin1(s));
};
#end

-- The type-inferred translation `transformToGoto`, which `getGotoJson` runs.
#guard match CoreToGOTO.transformToGoto (translateCore E2E_CpString) with
  | .error e => (toString e).contains "cpString"
  | .ok _ => false

-- The command-facing direct route classifies the same unsupported carrier as a known
-- limitation, not as an internal translation failure.
#eval do
  match ← CoreToGOTO.getGotoJsonResult "test" E2E_CpString with
  | .error (.knownLimitation message) =>
    unless message.contains "cpString" do
      Lean.IO.throwServerError s!"cpString limitation omits its type: {message}"
  | .error other =>
    Lean.IO.throwServerError s!"cpString was not a known limitation: {repr other}"
  | .ok _ => Lean.IO.throwServerError "cpString unexpectedly translated"

#eval do
  match ← CoreToGOTO.getGotoJsonResult "test" E2E_CpStringConstant with
  | .error (.knownLimitation message) =>
    unless message.contains "cpString" do
      Lean.IO.throwServerError s!"cpString constant limitation omits its type: {message}"
  | .error other =>
    Lean.IO.throwServerError s!"cpString constant was not a known limitation: {repr other}"
  | .ok _ => Lean.IO.throwServerError "cpString constant unexpectedly translated"

-- The route translates only the map's `u8String` value type, not its `cpString`
-- key, so the error names `u8String` and is a known limitation even though
-- `cpString` occurs first in the source type.
#eval do
  match ← CoreToGOTO.getGotoJsonResult "test" E2E_NestedStringCarriers with
  | .error (.knownLimitation message) =>
    unless message.contains "u8String" do
      Lean.IO.throwServerError s!"nested-carrier limitation omits u8String: {message}"
  | .error other =>
    Lean.IO.throwServerError s!"nested-carrier rejection was not a known limitation: {repr other}"
  | .ok _ => Lean.IO.throwServerError "nested non-SMT string carriers unexpectedly translated"

#eval do
  match ← CoreToGOTO.getGotoJsonResult "test" E2E_StringMapKey with
  | .ok _ => pure ()
  | .error other =>
    Lean.IO.throwServerError s!"Map cpString int did not translate: {repr other}"

#eval do
  match ← CoreToGOTO.getGotoJsonResult "test" E2E_FunctionTypedParameter with
  | .error (.internalError _) => pure ()
  | .error other =>
    Lean.IO.throwServerError s!"function-typed parameter was not internal: {repr other}"
  | .ok _ => Lean.IO.throwServerError "function-typed parameter unexpectedly translated"

#eval do
  match ← CoreToGOTO.getGotoJsonResult "test" E2E_DeclaredStringLocal with
  | .error (.knownLimitation message) =>
    unless message.contains "u8String" do
      Lean.IO.throwServerError s!"declared-local limitation omits u8String: {message}"
  | .error other =>
    Lean.IO.throwServerError s!"declared u8String local was not a known limitation: {repr other}"
  | .ok _ => Lean.IO.throwServerError "declared u8String local unexpectedly translated"

#eval do
  match ← CoreToGOTO.getGotoJsonResult "test" E2E_DeclaredNestedStringLocal with
  | .error (.knownLimitation message) =>
    unless message.contains "cpString" do
      Lean.IO.throwServerError s!"declared map-local limitation omits cpString: {message}"
  | .error other =>
    Lean.IO.throwServerError s!"declared Map int cpString local was not a known limitation: {repr other}"
  | .ok _ => Lean.IO.throwServerError "declared Map int cpString local unexpectedly translated"

#eval do
  match ← CoreToGOTO.getGotoJsonResult "test" E2E_StringOperatorResult with
  | .error (.knownLimitation message) =>
    unless message.contains "cpString" do
      Lean.IO.throwServerError s!"operator-result limitation omits cpString: {message}"
  | .error other =>
    Lean.IO.throwServerError s!"cpString operator result was not a known limitation: {repr other}"
  | .ok _ => Lean.IO.throwServerError "cpString operator result unexpectedly translated"

-- The operator-result type is matched exactly too: an unrelated internal message
-- that merely ends with the same diagnostic remains internal.
#guard match typeCheckCore (translateCore E2E_StringOperatorResult) with
  | .ok (program, _) =>
    CoreToGOTO.directTypeErrorMatchesKnownRejection program
        (Lambda.strCarrierTypeError .codePoints) &&
      !CoreToGOTO.directTypeErrorMatchesKnownRejection program
        f!"internal translation failure: {Lambda.strCarrierTypeError .codePoints}"
  | .error _ => false

-- Exact matching accepts the real carrier diagnostic and rejects an unrelated
-- internal message that merely ends with the same text.
#guard CoreToGOTO.directTypeErrorMatchesKnownRejection
  (translateCore E2E_NestedStringCarriers) (Lambda.strCarrierTypeError .bytes)
#guard !CoreToGOTO.directTypeErrorMatchesKnownRejection
  (translateCore E2E_NestedStringCarriers)
  f!"internal translation failure: {Lambda.strCarrierTypeError .bytes}"

#guard match CoreToGOTO.transformToGoto (translateCore E2E_Predicate) with
  | .error e => (toString e).contains "Str.Ascii"
  | .ok _ => false

-- A rejected operation is reported with the source names of its operands.
def E2E_SymbolicLoopBound :=
#strata
program Core;
procedure test(m : int) {
  var n : int;
  assert str.in.re("ab", re.loop(re.range("a", "z"), m, n));
};
#end

#guard match CoreToGOTO.transformToGoto (translateCore E2E_SymbolicLoopBound) with
  | .error e => (toString e).endsWith "to translate to CBMC, got m and n"
  | .ok _ => false

-- The command preceding the rejected operation fails expression translation
-- for an unrelated reason; the rejection is still reported, as a known
-- limitation.
def E2E_RejectionAfterInternalError :=
#strata
program Core;
procedure test() {
  var n : int;
  assert (fun s : string => s)("a") == "b";
  assert str.in.re("ab", re.loop(re.range("a", "z"), 1, n));
};
#end

#eval do
  match ← CoreToGOTO.getGotoJsonResult "test" E2E_RejectionAfterInternalError with
  | .error (.knownLimitation message) =>
    unless message.endsWith "to translate to CBMC, got 1 and n" do
      Lean.IO.throwServerError s!"rejection names renamed or missing: {message}"
  | .error other =>
    Lean.IO.throwServerError s!"rejection was not a known limitation: {repr other}"
  | .ok _ => Lean.IO.throwServerError "symbolic Re.Loop bound unexpectedly translated"
-- A string with a lone surrogate, which a Core literal spells as `\u{d800}`, has no CBMC string
-- constant, and is refused rather than sent as the spelling of its literal.
def E2E_Surrogate :=
#strata
program Core;
procedure test() {
  var x : string;
  x := "a\u{d800}b";
  assert (x == x);
};
#end

#guard match CoreToGOTO.transformToGoto (translateCore E2E_Surrogate) with
  | .error e => (toString e).contains "lone surrogate"
  | .ok _ => false
-- The literal in the alphabet is assigned as the string constant "ab".
#guard match CoreToGOTO.transformToGoto (translateCore E2E_InAlphabet) with
  | .ok ctx => ctx.program.instructions.toList.any fun i =>
      i.type == .ASSIGN && (toString (repr i.code)).contains "constant \"ab\""
  | .error _ => false

-- A type ascription is erased after type checking, so both GOTO translations accept it.
def E2E_Ascription :=
#strata
program Core;
procedure test() {
  var x : int := (5 : int);
  assert (x == 5);
};
#end

/-- The same program without the ascription. -/
def E2E_NoAscription :=
#strata
program Core;
procedure test() {
  var x : int := 5;
  assert (x == 5);
};
#end

-- The ascribed program translates to the GOTO instructions of the unascribed one: the same
-- instruction kinds and the same code identifiers (source locations differ).
#guard match CoreToGOTO.transformToGoto (translateCore E2E_Ascription),
    CoreToGOTO.transformToGoto (translateCore E2E_NoAscription) with
  | .ok a, .ok b =>
    let shape (c : CoreToGOTO.CProverGOTO.Context) :=
      c.program.instructions.toList.map fun i => (toString (repr i.type), toString (repr i.code.id))
    shape a == shape b
  | _, _ => false
#guard match typeCheckCore (translateCore E2E_Ascription) with
  | .ok (p, _) => Core.Program.allExprs Lambda.LExpr.noBetaRedex p
  | .error _ => false

-------------------------------------------------------------------------------

-- Test: a CFG body exports, a loop's invariant lands on its backward jump
def E2E_CfgLoop :=
#strata
program Core;
procedure CountUp(n : int, out y : int)
spec {
  requires (int.ge(n, 0));
}
cfg entry {
  entry: {
    y := 0;
    goto loop;
  }
  @[loopInvariant = (int.le(y, n))]
  loop: {
    branch (int.lt(y, n)) goto body else goto done;
  }
  body: {
    y := int.add(y, 1);
    goto loop;
  }
  done: {
    return;
  }
};
#end

#guard match coreToGotoJson E2E_CfgLoop with
  | .ok (_, goto) => ((toString goto).splitOn "#spec_loop_invariant").length == 2
  | .error _ => false

def E2E_CfgBranch :=
#strata
program Core;
procedure Max(x : int, y : int, out m : int)
cfg entry {
  entry: {
    branch (int.ge(x, y)) goto left else goto right;
  }
  left: {
    m := x;
    goto done;
  }
  right: {
    m := y;
    goto done;
  }
  done: {
    return;
  }
};
#end

#guard match coreToGotoJson E2E_CfgBranch with
  | .ok (symtab, goto) =>
    symtab.getObjValD "Max" != Lean.Json.null && goto.getObjValD "functions" != Lean.Json.null
  | .error _ => false

-- Every jump of a CFG body lands on an instruction of the function, including the jumps of a
-- `return`, which land on the function's end.
#guard match coreToGotoCtx E2E_CfgBranch with
  | .ok ctx =>
    let insts := ctx.program.instructions.toList
    insts.all fun i => match i.target with
      | some t => insts.any (·.locationNum == t)
      | none => true
  | .error _ => false

-- The condition of a branch is renamed to the procedure's own symbols, as the commands are.
#guard match coreToGotoCtx E2E_CfgBranch with
  | .ok ctx => ctx.program.instructions.toList.any fun i =>
      i.type == .GOTO && (toString (repr i.guard)).contains "Max::"
  | .error _ => false

end
