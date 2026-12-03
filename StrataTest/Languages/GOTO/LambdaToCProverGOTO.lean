/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.GOTO.LambdaToCProverGOTO
meta import Strata.Languages.GOTO.SemanticsEval
meta import Lean.Server.Utils

meta section

namespace Lambda

private abbrev TestParams : LExprParams := ⟨Unit, Unit⟩

private instance : Coe String TestParams.Identifier where
  coe s := Identifier.mk s ()

open LTy.Syntax LExpr.Syntax in
/--
info: ok: { id := CProverGOTO.Expr.Identifier.nullary (CProverGOTO.Expr.Identifier.Nullary.constant "1"),
  type := { id := CProverGOTO.Ty.Identifier.primitive (CProverGOTO.Ty.Identifier.Primitive.integer),
            subtypes := [],
            sourceLoc := { file := "", line := 0, column := 0, function := "", workingDir := "", comment := "" } },
  operands := [],
  sourceLoc := { file := "", line := 0, column := 0, function := "", workingDir := "", comment := "" },
  namedFields := [] }
-/
#guard_msgs in
#eval do let ans ← @LExprT.toGotoExpr TestParams.mono _ (.const ⟨(), mty[int]⟩ (LConst.intConst 1))
          return repr ans

-- Test Int.DivT maps to div
#eval do
  let .ok r := fnToGotoID "Int.DivT" | Lean.IO.throwServerError "failed"
  assert! r == CProverGOTO.Expr.Identifier.binary .Div

-- Test Int.ModT maps to mod
#eval do
  let .ok r := fnToGotoID "Int.ModT" | Lean.IO.throwServerError "failed"
  assert! r == CProverGOTO.Expr.Identifier.binary .Mod

-- The separation-logic map functions are refused with this message, not sent as unconstrained
-- functions
#guard ["Map.split", "Map.sepConj", "Map.sepImp"].all fun fn =>
  match fnToGotoID fn with
  | .error e => toString e == s!"[fnToGotoID] {fn} is not supported by the GOTO backend: " ++
      "separation-logic contracts are proved in Lean"
  | .ok _ => false

-- Test BV operators (representative sample across widths)
#eval do
  -- Bv8
  let .ok r := fnToGotoID "Bv8.Add" | Lean.IO.throwServerError "Bv8.Add"
  assert! r == CProverGOTO.Expr.Identifier.multiary .Plus
  let .ok r := fnToGotoID "Bv8.Not" | Lean.IO.throwServerError "Bv8.Not"
  assert! r == CProverGOTO.Expr.Identifier.unary .Bitnot
  -- Bv16
  let .ok r := fnToGotoID "Bv16.Sub" | Lean.IO.throwServerError "Bv16.Sub"
  assert! r == CProverGOTO.Expr.Identifier.binary .Minus
  let .ok r := fnToGotoID "Bv16.And" | Lean.IO.throwServerError "Bv16.And"
  assert! r == CProverGOTO.Expr.Identifier.binary .Bitand
  -- Bv32 (all ops)
  let .ok r := fnToGotoID "Bv32.Add" | Lean.IO.throwServerError "Bv32.Add"
  assert! r == CProverGOTO.Expr.Identifier.multiary .Plus
  let .ok r := fnToGotoID "Bv32.Neg" | Lean.IO.throwServerError "Bv32.Neg"
  assert! r == CProverGOTO.Expr.Identifier.unary .UnaryMinus
  let .ok r := fnToGotoID "Bv32.UDiv" | Lean.IO.throwServerError "Bv32.UDiv"
  assert! r == CProverGOTO.Expr.Identifier.binary .Div
  let .ok r := fnToGotoID "Bv32.Or" | Lean.IO.throwServerError "Bv32.Or"
  assert! r == CProverGOTO.Expr.Identifier.binary .Bitor
  let .ok r := fnToGotoID "Bv32.Xor" | Lean.IO.throwServerError "Bv32.Xor"
  assert! r == CProverGOTO.Expr.Identifier.binary .Bitxor
  let .ok r := fnToGotoID "Bv32.Shl" | Lean.IO.throwServerError "Bv32.Shl"
  assert! r == CProverGOTO.Expr.Identifier.binary .Shl
  let .ok r := fnToGotoID "Bv32.UShr" | Lean.IO.throwServerError "Bv32.UShr"
  assert! r == CProverGOTO.Expr.Identifier.binary .Lshr
  let .ok r := fnToGotoID "Bv32.SShr" | Lean.IO.throwServerError "Bv32.SShr"
  assert! r == CProverGOTO.Expr.Identifier.binary .Ashr
  let .ok r := fnToGotoID "Bv32.ULt" | Lean.IO.throwServerError "Bv32.ULt"
  assert! r == CProverGOTO.Expr.Identifier.binary .Lt
  let .ok r := fnToGotoID "Bv32.SLe" | Lean.IO.throwServerError "Bv32.SLe"
  assert! r == CProverGOTO.Expr.Identifier.binary .Le
  let .ok r := fnToGotoID "Bv32.SGt" | Lean.IO.throwServerError "Bv32.SGt"
  assert! r == CProverGOTO.Expr.Identifier.binary .Gt
  -- Bv64
  let .ok r := fnToGotoID "Bv64.Mul" | Lean.IO.throwServerError "Bv64.Mul"
  assert! r == CProverGOTO.Expr.Identifier.multiary .Mult
  let .ok r := fnToGotoID "Bv64.SDiv" | Lean.IO.throwServerError "Bv64.SDiv"
  assert! r == CProverGOTO.Expr.Identifier.binary .Div
  let .ok r := fnToGotoID "Bv64.UGe" | Lean.IO.throwServerError "Bv64.UGe"
  assert! r == CProverGOTO.Expr.Identifier.binary .Ge

-- Test Real operators
#eval do
  let .ok r := fnToGotoID "Real.Add" | Lean.IO.throwServerError "failed"
  assert! r == CProverGOTO.Expr.Identifier.multiary .Plus
  let .ok r := fnToGotoID "Real.Sub" | Lean.IO.throwServerError "failed"
  assert! r == CProverGOTO.Expr.Identifier.binary .Minus
  let .ok r := fnToGotoID "Real.Mul" | Lean.IO.throwServerError "failed"
  assert! r == CProverGOTO.Expr.Identifier.multiary .Mult
  let .ok r := fnToGotoID "Real.Div" | Lean.IO.throwServerError "failed"
  assert! r == CProverGOTO.Expr.Identifier.binary .Div
  let .ok r := fnToGotoID "Real.Neg" | Lean.IO.throwServerError "failed"
  assert! r == CProverGOTO.Expr.Identifier.unary .UnaryMinus
  let .ok r := fnToGotoID "Real.Lt" | Lean.IO.throwServerError "failed"
  assert! r == CProverGOTO.Expr.Identifier.binary .Lt
  let .ok r := fnToGotoID "Real.Ge" | Lean.IO.throwServerError "failed"
  assert! r == CProverGOTO.Expr.Identifier.binary .Ge

-- Core string and regex operators map to CBMC 6.11's SMT-LIB-native built-ins.
private def cbmcStringBuiltins : List (String × String) := [
  ("Str.Length", "cprover_string_length_func"),
  ("Str.Concat", "cprover_string_concat_func"),
  ("Str.Substr", "cprover_string_substring_func"),
  ("Str.ToRegEx", "cprover_string_to_regex_func"),
  ("Str.InRegEx", "cprover_string_in_regex_func"),
  ("Str.PrefixOf", "cprover_string_is_prefix_func"),
  ("Str.SuffixOf", "cprover_string_is_suffix_func"),
  ("Str.Replace", "cprover_string_replace_func"),
  ("Re.All", "cprover_regex_all_func"),
  ("Re.AllChar", "cprover_regex_allchar_func"),
  ("Re.Range", "cprover_regex_range_func"),
  ("Re.Concat", "cprover_regex_concat_func"),
  ("Re.Star", "cprover_regex_star_func"),
  ("Re.Plus", "cprover_regex_plus_func"),
  ("Re.Loop", "cprover_regex_loop_func"),
  ("Re.Union", "cprover_regex_union_func"),
  ("Re.Inter", "cprover_regex_inter_func"),
  ("Re.Comp", "cprover_regex_comp_func"),
  ("Re.None", "cprover_regex_none_func")]

private def mapsTo (coreName gotoName : String) : Bool :=
  match fnToGotoID coreName with
  | .ok r => r == CProverGOTO.Expr.Identifier.functionApplication gotoName
  | .error _ => false

#guard cbmcStringBuiltins.all fun (c, g) => mapsTo c g

-- CBMC 6.11 has no SMT-LIB built-in for these, so they keep their Core names.
#guard ["Str.Lt", "Str.Le", "Str.ToCode", "Str.FromCode", "Str.FromInt", "Str.ToInt"].all
  fun c => mapsTo c c

-- `Str.Contains` and `Str.IndexOf` are temporarily rejected because their
-- native built-ins abort CBMC 6.11's simplifier; `Str.At` is encoded only as
-- a binary application.
#guard ["Str.Contains", "Str.IndexOf", "Str.At"].all fun c =>
  fnToGotoID c matches .error _

#guard match fnToGotoID "Str.Contains" with
  | .error e => toString e ==
      "Str.Contains cannot be translated to CBMC 6.11.0: its built-in aborts CBMC's \
      simplifier (https://github.com/diffblue/cbmc/pull/9133)"
  | .ok _ => false

open LTy.Syntax in
private def strOp (name : String) (ty : LMonoTy) : LExpr TestParams.mono :=
  .op () (Lambda.Identifier.mk name ()) (some ty)

private def strLit (x : String) : LExpr TestParams.mono := LExpr.strConst! () x

open LTy.Syntax in
private def strVar (x : String) : LExpr TestParams.mono :=
  .fvar () (Lambda.Identifier.mk x ()) (some mty[string])

private def toGoto (e : LExpr TestParams.mono) : Except String CProverGOTO.Expr :=
  (LExpr.toGotoExprCtx (TBase := TestParams) [] e).mapError toString

private def nonAsciiStringError : String :=
  "string constants with non-ASCII code points are not supported by the CBMC 6.11 translation \
    because CBMC changes their SMT-LIB meaning"

private def backslashUStringError : String :=
  "string constants containing a backslash followed by 'u' are not supported by the CBMC 6.11 \
    translation because CBMC reads them as SMT-LIB escapes"

-- Both expression routes reject string constants whose meaning CBMC's SMT2 printer changes.
#guard match toGoto (strLit "é") with
  | .error e => e == nonAsciiStringError
  | .ok _ => false

#guard match toGoto (strLit "\\u{61}") with
  | .error e => e == backslashUStringError
  | .ok _ => false

open LTy.Syntax in
#guard match @LExprT.toGotoExpr TestParams.mono _
    (.const ⟨(), mty[string]⟩ (.strConst .smt (Strata.SmtStr.ofString! "é"))) with
  | .error e => toString e == nonAsciiStringError
  | .ok _ => false

open LTy.Syntax in
#guard match @LExprT.toGotoExpr TestParams.mono _
    (.const ⟨(), mty[string]⟩ (.strConst .smt (Strata.SmtStr.ofString! "\\u{61}"))) with
  | .error e => toString e == backslashUStringError
  | .ok _ => false

open LTy.Syntax in
private def testQuantifier (kind : QuantifierKind) (ty : LMonoTy) : LExpr TestParams.mono :=
  .quant () kind "x" (some ty) (LExpr.noTrigger ()) (.const () (.boolConst true))

open LTy.Syntax in
#guard match (testQuantifier .all mty[string]).findUnsupportedUniversalQuantifierBinder? with
  | some ty => ty == mty[string]
  | none => false

open LTy.Syntax in
#guard match (testQuantifier .exist mty[string]).findUnsupportedExistentialQuantifierBinder? with
  | some ty => ty == mty[string]
  | none => false

open LTy.Syntax in
#guard match toGoto (testQuantifier .all mty[string]) with
  | .error e => e == toString (unsupportedQuantifierBinderError .all (toString (Std.format mty[string])))
  | .ok _ => false

open LTy.Syntax in
#guard match toGoto (testQuantifier .exist mty[string]) with
  | .error e => e == toString (unsupportedQuantifierBinderError .exist (toString (Std.format mty[string])))
  | .ok _ => false

#guard
  let forallString : CProverGOTO.Expr :=
    { id := .binary .Forall, type := .Boolean,
      operands := [.symbol "x" .String, .true] }
  let existsString : CProverGOTO.Expr :=
    { id := .binary .Exists, type := .Boolean,
      operands := [.symbol "x" .String, .true] }
  forallString.findUnsupportedUniversalQuantifierBinder? == some .String &&
    existsString.findUnsupportedExistentialQuantifierBinder? == some .String

private def fnApp (name : String) (g : CProverGOTO.Expr) : Bool :=
  g.id == .functionApplication name

-- `Str.At(s, i)` is `substring(s, i, 1)`, operands in that order.
open LTy.Syntax in
#guard match toGoto (.app () (.app () (strOp "Str.At" mty[string → int → string]) (strVar "s"))
    (.const () (.intConst 2))) with
  | .ok g => fnApp "cprover_string_substring_func" g && g.type == .String &&
    g.operands.map (·.id) ==
      [.nullary (.symbol "s"), .nullary (.constant "2"), .nullary (.constant "1")]
  | .error _ => false

-- `Str.Contains` is temporarily rejected: its native built-in aborts
-- CBMC 6.11's simplifier.
open LTy.Syntax in
#guard match toGoto (.app () (.app () (strOp "Str.Contains" mty[string → string → bool])
    (strVar "s")) (strVar "t")) with
  | .error e => e == toString strContainsError
  | .ok _ => false

-- `Str.IndexOf` is a translation error.
open LTy.Syntax in
#guard match toGoto (.app () (.app () (.app ()
    (strOp "Str.IndexOf" mty[string → string → int → int]) (strVar "s")) (strLit "a"))
    (.const () (.intConst 0))) with
  | .error e => e == toString strIndexOfError
  | .ok _ => false

-- `Re.Loop(r, lo, hi)` translates only when both bounds are natural-number literals.
open LTy.Syntax in
private def reLoopApp (lo hi : LExpr TestParams.mono) : LExpr TestParams.mono :=
  let loopOp : LExpr TestParams.mono :=
    .op () (Lambda.Identifier.mk "Re.Loop" ()) (some mty[regex → int → int → regex])
  let r : LExpr TestParams.mono :=
    .app () (.op () (Lambda.Identifier.mk "Str.ToRegEx" ()) (some mty[string → regex]))
      (LExpr.strConst! () "a")
  .app () (.app () (.app () loopOp r) lo) hi

private def intLit (n : Int) : LExpr TestParams.mono := .const () (.intConst n)

open LTy.Syntax in
private def intVar (x : String) : LExpr TestParams.mono :=
  .fvar () (Lambda.Identifier.mk x ()) (some mty[int])

private def reLoopResult (lo hi : LExpr TestParams.mono) : Except String CProverGOTO.Expr :=
  (LExpr.toGotoExprCtx (TBase := TestParams) [] (reLoopApp lo hi)).mapError toString

#guard match reLoopResult (intLit 1) (intLit 3) with
  | .ok g => g.id == .functionApplication "cprover_regex_loop_func" && g.operands.length == 3
  | .error _ => false

#guard match reLoopResult (intLit 0) (intLit 0) with
  | .ok g => g.id == .functionApplication "cprover_regex_loop_func" &&
    (g.operands.drop 1).map (·.id) ==
      [CProverGOTO.Expr.Identifier.nullary (.constant "0"), .nullary (.constant "0")]
  | .error _ => false

#guard match reLoopResult (intLit 0) (intLit 4294967295) with
  | .ok g => g.id == .functionApplication "cprover_regex_loop_func"
  | .error _ => false

#guard match reLoopResult (intLit 0) (intLit 4294967296) with
  | .error e => e == "Re.Loop bounds must be natural-number literals no greater than \
      4294967295 to translate to CBMC, got 0 and 4294967296"
  | .ok _ => false

#guard match reLoopResult (intLit 1) (intVar "n") with
  | .error e =>
    e == "Re.Loop bounds must be natural-number literals no greater than 4294967295 to translate to CBMC, got 1 and n"
  | .ok _ => false

#guard match reLoopResult (intLit (-1)) (intLit 2) with
  | .error e => e == "Re.Loop bounds must be natural-number literals no greater than \
      4294967295 to translate to CBMC, got -1 and 2"
  | .ok _ => false

#guard match reLoopResult (intVar "m") (intLit 2) with
  | .error e => e == "Re.Loop bounds must be natural-number literals no greater than \
      4294967295 to translate to CBMC, got m and 2"
  | .ok _ => false

-- The same check in the translation of type-annotated expressions.
open LTy.Syntax in
#guard
  let loopOp : LExprT TestParams.mono :=
    .op ⟨(), mty[regex → int → int → regex]⟩ (Lambda.Identifier.mk "Re.Loop" ()) none
  let r : LExprT TestParams.mono := .op ⟨(), mty[regex]⟩ (Lambda.Identifier.mk "Re.All" ()) none
  let n : LExprT TestParams.mono := .fvar ⟨(), mty[int]⟩ (Lambda.Identifier.mk "n" ()) none
  let one : LExprT TestParams.mono := .const ⟨(), mty[int]⟩ (.intConst 1)
  let e : LExprT TestParams.mono :=
    .app ⟨(), mty[regex]⟩
      (.app ⟨(), mty[int → regex]⟩ (.app ⟨(), mty[int → int → regex]⟩ loopOp r) one) n
  match LExprT.toGotoExpr e with
  | .error msg =>
    toString msg == "Re.Loop bounds must be natural-number literals no greater than 4294967295 to translate to CBMC, got 1 and n"
  | .ok _ => false

-- `findCbmcRejected?` returns the nested offending application and its exact
-- diagnostic, and accepts literal bounds in the solver's range.
open LTy.Syntax in
#guard
  let inRe : LExpr TestParams.mono :=
    .op () (Lambda.Identifier.mk "Str.InRegEx" ()) (some mty[string → regex → bool])
  let wrap (re : LExpr TestParams.mono) : LExpr TestParams.mono :=
    .app () (.app () inRe (LExpr.strConst! () "aa")) re
  let rejected := reLoopApp (intLit 1) (intVar "n")
  (match LExpr.findCbmcRejected? (wrap rejected) with
   | some (actual, msg) => actual == rejected &&
      toString msg == "Re.Loop bounds must be natural-number literals no greater than \
        4294967295 to translate to CBMC, got 1 and n"
   | none => false) &&
  (LExpr.findCbmcRejected? (wrap (reLoopApp (intLit 1) (intLit 2)))).isNone

-- Quantifier triggers are not emitted to GOTO, so a rejected operation used
-- only as a trigger does not reject the expression.
open LTy.Syntax in
#guard
  let idx : LExpr TestParams.mono := .app () (.app () (.app ()
    (strOp "Str.IndexOf" mty[string → string → int → int]) (strVar "s")) (strLit "a"))
    (intLit 0)
  let q : LExpr TestParams.mono :=
    .quant () .all "i" (some mty[int]) idx (.const () (.boolConst true))
  (LExpr.findCbmcRejected? q).isNone

-- A procedure without a cover may leave a function whose only unsupported
-- construct is a universal binder uninterpreted. Other rejections and
-- existential binders remain errors.
open LTy.Syntax in
#guard
  let truth : LExpr TestParams.mono := .const () (.boolConst true)
  let universal : LExpr TestParams.mono :=
    .quant () .all "s" (some mty[string]) truth truth
  let existential : LExpr TestParams.mono :=
    .quant () .exist "s" (some mty[string]) truth truth
  let badBody : LExpr TestParams.mono :=
    .eq () (LExpr.strConst! () "é") (LExpr.strConst! () "é")
  let universalWithBadBody : LExpr TestParams.mono :=
    .quant () .all "s" (some mty[string]) truth badBody
  (LExpr.findCbmcRejected? universal).isSome &&
  (LExpr.findCbmcRejected? universal (allowUnsupportedUniversal := true)).isNone &&
  (LExpr.findCbmcRejected? existential (allowUnsupportedUniversal := true)).isSome &&
  (LExpr.findCbmcRejected? universalWithBadBody (allowUnsupportedUniversal := true)).isSome

-- `findCbmcRejected?` finds `Str.Contains`.
open LTy.Syntax in
#guard
  let contains : LExpr TestParams.mono := .app () (.app ()
    (strOp "Str.Contains" mty[string → string → bool]) (strVar "s")) (strLit "a")
  match LExpr.findCbmcRejected? contains with
  | some (actual, msg) => actual == contains && toString msg == toString strContainsError
  | none => false

-- `findCbmcRejected?` finds `Str.IndexOf`.
open LTy.Syntax in
#guard
  let idx : LExpr TestParams.mono := .app () (.app () (.app ()
    (strOp "Str.IndexOf" mty[string → string → int → int]) (strVar "s")) (strLit "a")) (intLit 0)
  match LExpr.findCbmcRejected? (.eq () idx (intLit 0)) with
  | some (_, msg) => toString msg == toString strIndexOfError
  | none => false

-- Test Int.DivT/ModT (truncating, mapped to GOTO div/mod) and BV Concat
-- Int.Div/SafeDiv and Int.Mod/SafeMod are Euclidean and map to sentinel functionApplications.
#eval do
  let .ok r := fnToGotoID "Int.DivT" | Lean.IO.throwServerError "Int.DivT"
  assert! r == CProverGOTO.Expr.Identifier.binary .Div
  let .ok r := fnToGotoID "Int.ModT" | Lean.IO.throwServerError "Int.ModT"
  assert! r == CProverGOTO.Expr.Identifier.binary .Mod
  let .ok r := fnToGotoID "Int.SafeDiv" | Lean.IO.throwServerError "Int.SafeDiv"
  assert! r == CProverGOTO.Expr.Identifier.functionApplication "Int.EuclideanDiv"
  let .ok r := fnToGotoID "Int.SafeMod" | Lean.IO.throwServerError "Int.SafeMod"
  assert! r == CProverGOTO.Expr.Identifier.functionApplication "Int.EuclideanMod"
  let .ok r := fnToGotoID "Bv32.Concat" | Lean.IO.throwServerError "Bv32.Concat"
  assert! r == CProverGOTO.Expr.Identifier.binary .Concatenation
  let .ok r := fnToGotoID "Bv8.Concat" | Lean.IO.throwServerError "Bv8.Concat"
  assert! r == CProverGOTO.Expr.Identifier.binary .Concatenation

-- Test real type mapping
#eval do
  let .ok r := LMonoTy.toGotoType .real | Lean.IO.throwServerError "real type"
  assert! r == CProverGOTO.Ty.Real

-- Test old(expr) maps to unary Old expression
open LTy.Syntax in
#eval do
  -- old(x) where x : int
  -- old is polymorphic: ∀a. a → a, so after type application it's: app (app (op "old" ty) type_arg) x
  let oldOp : LExpr TestParams.mono :=
    .op () (Lambda.Identifier.mk "old" ()) (some mty[int → int → int])
  let typeArg : LExpr TestParams.mono := .const () (.intConst 0)
  let xVar : LExpr TestParams.mono := .fvar () (Lambda.Identifier.mk "x" ()) (some mty[int])
  let oldExpr : LExpr TestParams.mono := .app () (.app () oldOp typeArg) xVar
  let .ok r := LExpr.toGotoExprCtx (TBase := TestParams) [] oldExpr | Lean.IO.throwServerError "old(x) failed"
  assert! r.id == CProverGOTO.Expr.Identifier.unary .Old
  assert! r.operands.length == 1

-- A future programmatic Core producer must not leave a compound `old` for
-- goto-instrument to snapshot after string-assignment lowering has run.
open LTy.Syntax in
#guard
  let oldOp : LExpr TestParams.mono :=
    .op () (Lambda.Identifier.mk "old" ()) (some mty[int → int → int])
  let typeArg : LExpr TestParams.mono := .const () (.intConst 0)
  let addOp : LExpr TestParams.mono :=
    .op () (Lambda.Identifier.mk "Int.Add" ()) (some mty[int → int → int])
  let xVar : LExpr TestParams.mono :=
    .fvar () (Lambda.Identifier.mk "x" ()) (some mty[int])
  let one : LExpr TestParams.mono := .const () (.intConst 1)
  let sum : LExpr TestParams.mono := .app () (.app () addOp xVar) one
  let oldExpr : LExpr TestParams.mono := .app () (.app () oldOp typeArg) sum
  let alreadyOldVar : LExpr TestParams.mono :=
    .fvar () (Lambda.Identifier.mk "old x" ()) (some mty[int])
  let nestedOldExpr : LExpr TestParams.mono :=
    .app () (.app () oldOp typeArg) alreadyOldVar
  match LExpr.findCbmcRejected? oldExpr,
      LExpr.toGotoExprCtx (TBase := TestParams) [] oldExpr,
      LExpr.findCbmcRejected? nestedOldExpr,
      LExpr.toGotoExprCtx (TBase := TestParams) [] nestedOldExpr with
  | some (_, found), .error translated,
      some (_, nestedFound), .error nestedTranslated =>
    toString found == toString oldOperandError &&
      toString translated == toString oldOperandError &&
      toString nestedFound == toString oldOperandError &&
      toString nestedTranslated == toString oldOperandError
  | _, _, _, _ => false

-- Test BV Extract maps to Extractbits
#eval do
  -- fnToGotoID recognizes Extract patterns
  let .ok r := fnToGotoID "Bv32.Extract_31_31" | Lean.IO.throwServerError "Extract_31_31"
  assert! r == CProverGOTO.Expr.Identifier.binary .Extractbits
  let .ok r := fnToGotoID "Bv32.Extract_7_0" | Lean.IO.throwServerError "Extract_7_0"
  assert! r == CProverGOTO.Expr.Identifier.binary .Extractbits
  let .ok r := fnToGotoID "Bv16.Extract_15_15" | Lean.IO.throwServerError "Extract_15_15"
  assert! r == CProverGOTO.Expr.Identifier.binary .Extractbits

-- Test parseBvExtractLo
#eval do
  assert! parseBvExtractLo "Bv32.Extract_7_0" == some 0
  assert! parseBvExtractLo "Bv32.Extract_31_31" == some 31
  assert! parseBvExtractLo "Bv16.Extract_15_15" == some 15
  assert! parseBvExtractLo "Bv16.Extract_7_0" == some 0

-- Test overflow predicate and safe op GOTO translation
#eval do
  -- Overflow predicates → CBMC overflow expressions
  let .ok r := fnToGotoID "Bv32.SAddOverflow" | Lean.IO.throwServerError "SAddOverflow"
  assert! r == CProverGOTO.Expr.Identifier.binary .PlusOverflow
  let .ok r := fnToGotoID "Bv32.SSubOverflow" | Lean.IO.throwServerError "SSubOverflow"
  assert! r == CProverGOTO.Expr.Identifier.binary .MinusOverflow
  let .ok r := fnToGotoID "Bv32.SMulOverflow" | Lean.IO.throwServerError "SMulOverflow"
  assert! r == CProverGOTO.Expr.Identifier.binary .MultOverflow
  let .ok r := fnToGotoID "Bv32.SNegOverflow" | Lean.IO.throwServerError "SNegOverflow"
  assert! r == CProverGOTO.Expr.Identifier.unary .UnaryMinusOverflow
  -- Unsigned overflow predicates
  let .ok r := fnToGotoID "Bv32.UAddOverflow" | Lean.IO.throwServerError "UAddOverflow"
  assert! r == CProverGOTO.Expr.Identifier.binary .PlusOverflow
  -- Safe ops → same as unsafe
  let .ok r := fnToGotoID "Bv32.SafeAdd" | Lean.IO.throwServerError "SafeAdd"
  assert! r == CProverGOTO.Expr.Identifier.multiary .Plus
  let .ok r := fnToGotoID "Bv32.SafeSDiv" | Lean.IO.throwServerError "SafeSDiv"
  assert! r == CProverGOTO.Expr.Identifier.binary .Div
  assert! parseBvExtractLo "Bv32.Add" == none
  assert! parseBvExtractLo "Int.Add" == none

-- Test BV Extract expression translation (unary in Core → binary in GOTO)
open LTy.Syntax in
#eval do
  let extractOp : LExpr TestParams.mono :=
    .op () (Lambda.Identifier.mk "Bv32.Extract_7_0" ()) (some mty[bv32 → bv8])
  let xVar : LExpr TestParams.mono := .fvar () (Lambda.Identifier.mk "x" ()) (some mty[bv32])
  let extractExpr : LExpr TestParams.mono := .app () extractOp xVar
  let .ok r := LExpr.toGotoExprCtx (TBase := TestParams) [] extractExpr | Lean.IO.throwServerError "extract failed"
  assert! r.id == CProverGOTO.Expr.Identifier.binary .Extractbits
  assert! r.operands.length == 2
  -- Second operand should be the index constant (0)
  let idx := r.operands[1]!
  assert! idx.id == CProverGOTO.Expr.Identifier.nullary (.constant "0")

/-! ### Translated division: explicit expected outputs

Translate each Core integer division/modulo operator applied to constants,
evaluate the resulting GOTO expression with `concreteEval`, and compare
against the explicitly expected value. `Int.Div`/`Int.Mod` are Euclidean
(the remainder is always non-negative; via the `mkEuclideanDiv`/
`mkEuclideanMod` expansions), `Int.DivT`/`Int.ModT` truncate toward zero
(the remainder takes the dividend's sign; via bare GOTO `.Div`/`.Mod`).
The mixed-sign rows are the ones where the two rounding modes disagree, so
they pin the rounding of every link in the chain. -/
open LTy.Syntax in
/-- Translate `opName a b` to a GOTO expression and concretely evaluate it. -/
private def evalGotoIntOp (opName : String) (a b : Int) : Option Int :=
  let op : LExpr TestParams.mono :=
    .op () (Lambda.Identifier.mk opName ()) (some mty[int → int → int])
  let e := .app () (.app () op (.const () (.intConst a))) (.const () (.intConst b))
  match LExpr.toGotoExprCtx (TBase := TestParams) [] e with
  | .error _ => none
  | .ok g =>
    match CProverGOTO.Semantics.concreteEval CProverGOTO.Semantics.Store.empty g with
    | some (.int v) => some v
    | _ => none

-- Euclidean division: the remainder is always non-negative.
#guard evalGotoIntOp "Int.Div" 7 2 == some 3
#guard evalGotoIntOp "Int.Div" (-7) 2 == some (-4)
#guard evalGotoIntOp "Int.Div" 7 (-2) == some (-3)
#guard evalGotoIntOp "Int.Div" (-7) (-2) == some 4
#guard evalGotoIntOp "Int.Div" (-1) 3 == some (-1)
#guard evalGotoIntOp "Int.Div" 0 5 == some 0
#guard evalGotoIntOp "Int.Mod" 7 2 == some 1
#guard evalGotoIntOp "Int.Mod" (-7) 2 == some 1
#guard evalGotoIntOp "Int.Mod" 7 (-2) == some 1
#guard evalGotoIntOp "Int.Mod" (-7) (-2) == some 1
#guard evalGotoIntOp "Int.Mod" (-1) 3 == some 2
#guard evalGotoIntOp "Int.Mod" 0 5 == some 0

-- Truncating division: the quotient rounds toward zero, the remainder takes
-- the dividend's sign (C99 semantics; `(a/b)*b + a%b == a`).
#guard evalGotoIntOp "Int.DivT" 7 2 == some 3
#guard evalGotoIntOp "Int.DivT" (-7) 2 == some (-3)
#guard evalGotoIntOp "Int.DivT" 7 (-2) == some (-3)
#guard evalGotoIntOp "Int.DivT" (-7) (-2) == some 3
#guard evalGotoIntOp "Int.DivT" (-1) 3 == some 0
#guard evalGotoIntOp "Int.DivT" 0 5 == some 0
#guard evalGotoIntOp "Int.ModT" 7 2 == some 1
#guard evalGotoIntOp "Int.ModT" (-7) 2 == some (-1)
#guard evalGotoIntOp "Int.ModT" 7 (-2) == some 1
#guard evalGotoIntOp "Int.ModT" (-7) (-2) == some (-1)
#guard evalGotoIntOp "Int.ModT" (-1) 3 == some (-1)
#guard evalGotoIntOp "Int.ModT" 0 5 == some 0

end Lambda
end
