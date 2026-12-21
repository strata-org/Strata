/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.GOTO.CFGToCProverGOTO
meta import Strata.Transform.StructuredToUnstructured
meta import all StrataTest.Languages.GOTO.LambdaToCProverGOTO
import Strata.DL.Lambda.LState

meta section

/-! ## Tests for CFG-to-CProverGOTO translation

These tests verify that `detCFGToGotoTransform` correctly translates
deterministic CFGs into CProverGOTO instruction arrays.
-/

section
open Std (ToFormat Format format)
open Lambda.LTy.Syntax

private abbrev TestParams : Lambda.LExprParams := ⟨Unit, Unit⟩

private abbrev LExprTP : Imperative.PureExpr :=
   { Ident := TestParams.Identifier,
     Location := TestParams.Identifier,
     ofIdent := fun x => x,
     toIdent? := some,
     renameLoc := fun f x => f x,
     Expr := Lambda.LExprTM TestParams,
     Ty := Lambda.LMonoTy,
     ExprMetadata := TestParams.Metadata,
     TyEnv := @Lambda.TEnv TestParams.IDMeta inferInstance inferInstance,
     TyContext := @Lambda.LContext TestParams,
     EqIdent := inferInstanceAs (DecidableEq TestParams.Identifier)
     Factory := Unit,
     Val := Lambda.LExprTM TestParams,
     eval := fun _f _σ e => some e }

private def lookupType (T : LExprTP.TyEnv) (i : LExprTP.Ident) : Except Format CProverGOTO.Ty :=
  match T.context.types.find? i with
  | none => .error f!"Cannot find {i} in the type context!"
  | some ty =>
    if ty.isMonoType then
      let ty := ty.toMonoTypeUnsafe
      ty.toGotoType
    else .error f!"Poly-type unexpected in the context for {i}: {ty}"

private def updateType (T : LExprTP.TyEnv) (i : LExprTP.Ident) (ty : LExprTP.Ty) : LExprTP.TyEnv :=
  T.addInNewestContext (Strata.Util.HMap.ofList [(i, (.forAll [] ty))])

instance : Imperative.ToGoto LExprTP where
  lookupType := lookupType
  updateType := updateType
  identToString := (fun i => i.name)
  toGotoType := Lambda.LMonoTy.toGotoType
  toGotoExpr := Lambda.LExprT.toGotoExpr

instance : Imperative.HasVal LExprTP where
  value _ _ := True
  valueOfTy _ _ _ := True


instance : Imperative.HasFvars LExprTP where
  getFvars _ := []
  getTypedFvars _ := []

instance : Imperative.LawfulHasVal LExprTP where
  valueOfTy_isVal := fun _ _ _ h => h
  value_typed := fun _ _ _ => ⟨.tcons "bool" [], trivial⟩
  valueOfTy_congr := fun _ _ _ _ _ _ _ _ => trivial

instance : Imperative.HasBool LExprTP where
  tt := .const { underlying := (), type := mty[bool] } (.boolConst true)
  ff := .const { underlying := (), type := mty[bool] } (.boolConst false)
  tt_is_not_ff := by simp
  boolTy := .tcons "bool" []
  ttVal _ := .const { underlying := (), type := mty[bool] } (.boolConst true)
  ffVal _ := .const { underlying := (), type := mty[bool] } (.boolConst false)
  ttVal_ne_ffVal _ := by simp
  boolIsValOfTy := fun _ => ⟨trivial, trivial⟩

instance : Imperative.HasIdent LExprTP where
  ident s := ⟨s, ()⟩

private abbrev md : Lambda.Typed Unit := { underlying := (), type := mty[bool] }

instance : Imperative.HasFvar LExprTP where
  mkFvar := (.read md · none)
  mkTypedFvar := fun v ty => .read md v (some ty)
  getFvar
  | .read _ v _ => some v
  | _ => none

instance : Imperative.HasInt LExprTP where
  zero        := .intConst md 0
  intTy       := .tcons "int" []
  isNumeral _ := true
  isNumeralVal _ := true
  zeroIsNumeral := by decide
  numeralHasNoFvars := fun _ _ => rfl

instance : Imperative.HasIntOps LExprTP where
  eq    e1 e2 := .eq md e1 e2
  lt    e1 e2 := .app md (.app md (.op md ⟨"Int.Lt", ()⟩ none) e1) e2

instance : Imperative.HasBoolOps LExprTP where
  not e := .app md (.op md ⟨"Bool.Not", ()⟩ none) e
  and e1 e2 := .app md (.app md (.op md ⟨"Bool.And", ()⟩ none) e1) e2
  or e1 e2 := .app md (.app md (.op md ⟨"Bool.Or", ()⟩ none) e1) e2
  imp e1 e2 := .app md (.app md (.op md ⟨"Bool.Imp", ()⟩ none) e1) e2

-------------------------------------------------------------------------------

/-! ### Test: simple sequential commands -/

private def seqCmds : List (Imperative.Stmt LExprTP (Imperative.Cmd LExprTP)) :=
  [.cmd (.init (Lambda.Identifier.mk "x" ()) mty[bv32]
    (.det (.const { underlying := (), type := mty[bv32] } (.bitvecConst 32 0))) {}),
   .cmd (.set (Lambda.Identifier.mk "x" ())
    (.det (.const { underlying := (), type := mty[bv32] } (.bitvecConst 32 42))) {})]

/--
info: ok: #[LOCATION 0,
 DECL (decl (x : unsignedbv[32])),
 ASSIGN (assign (x : unsignedbv[32]) (0 : unsignedbv[32])),
 ASSIGN (assign (x : unsignedbv[32]) (42 : unsignedbv[32])),
 GOTO 6 [((not(true : bool)) : bool)],
 GOTO 6,
 LOCATION 6]
-/
#guard_msgs in
#eval do
  let cfg := Imperative.stmtsToCFG seqCmds
  let ans ← Imperative.detCFGToGotoTransform Lambda.TEnv.default "test" cfg
  return format ans.instructions

-------------------------------------------------------------------------------

/-! ### Test: if-then-else -/

private def iteCmds : List (Imperative.Stmt LExprTP (Imperative.Cmd LExprTP)) :=
  [.cmd (.init (Lambda.Identifier.mk "x" ()) mty[bv32]
    (.det (.const { underlying := (), type := mty[bv32] } (.bitvecConst 32 0))) {}),
   .ite (.det
     (.const { underlying := (), type := mty[bool] } (.boolConst true)))
     [.cmd (.set (Lambda.Identifier.mk "x" ())
       (.det (.const { underlying := (), type := mty[bv32] } (.bitvecConst 32 10))) {})]
     [.cmd (.set (Lambda.Identifier.mk "x" ())
       (.det (.const { underlying := (), type := mty[bv32] } (.bitvecConst 32 20))) {})]
     {}]

/--
info: ok: #[LOCATION 0,
 DECL (decl (x : unsignedbv[32])),
 ASSIGN (assign (x : unsignedbv[32]) (0 : unsignedbv[32])),
 GOTO 9 [((not(true : bool)) : bool)],
 GOTO 5,
 LOCATION 5,
 ASSIGN (assign (x : unsignedbv[32]) (10 : unsignedbv[32])),
 GOTO 13 [((not(true : bool)) : bool)],
 GOTO 13,
 LOCATION 9,
 ASSIGN (assign (x : unsignedbv[32]) (20 : unsignedbv[32])),
 GOTO 13 [((not(true : bool)) : bool)],
 GOTO 13,
 LOCATION 13]
-/
#guard_msgs in
#eval do
  let cfg := Imperative.stmtsToCFG iteCmds
  let ans ← Imperative.detCFGToGotoTransform Lambda.TEnv.default "test" cfg
  return format ans.instructions

-- Verify all emitted GOTOs have resolved targets
/--
info: ok: ()
-/
#guard_msgs in
#eval do
  let cfg := Imperative.stmtsToCFG iteCmds
  let ans ← Imperative.detCFGToGotoTransform Lambda.TEnv.default "test" cfg
  let gotos := ans.instructions.toList.filter (fun (i : CProverGOTO.Instruction) =>
    i.type == CProverGOTO.InstructionType.GOTO)
  assert! gotos.all (fun (i : CProverGOTO.Instruction) => i.target.isSome)

-------------------------------------------------------------------------------

/-! ### Test: nondeterministic jump

`goto a, b` (`nondetGoto`) is `GOTO [nondet] a; GOTO b`, its guard a nondeterministic Boolean. -/

private def nondetCfg : Imperative.CFG String
    (Imperative.BasicBlock String (Imperative.Cmd LExprTP) LExprTP) :=
  { entry := "entry", blocks := [
      ("entry", { cmds := [], transfer := .nondetGoto "a" "b" {} }),
      ("a", { cmds := [], transfer := .finish {} }),
      ("b", { cmds := [], transfer := .finish {} })] }

/-- info: ok: #[LOCATION 0, GOTO 3 [(nondet : bool)], GOTO 4, LOCATION 3, LOCATION 4] -/
#guard_msgs in
#eval do
  let ans ← Imperative.detCFGToGotoTransform Lambda.TEnv.default "test" nondetCfg
  return format ans.instructions

-------------------------------------------------------------------------------

/-! ### Test: loop -/

private def addBV32 (op1 op2 : Lambda.LExprTM TestParams) : Lambda.LExprTM TestParams :=
  (Lambda.LExpr.app { underlying := (), type := mty[bv32] }
    (Lambda.LExpr.app { underlying := (), type := mty[bv32 → bv32] }
      (.op { underlying := (), type := mty[bv32 → bv32 → bv32] }
        (Lambda.Identifier.mk "Bv32.Add" ()) (some mty[bv32 → bv32 → bv32])) op1)
    op2)

private def loopCmds : List (Imperative.Stmt LExprTP (Imperative.Cmd LExprTP)) :=
  [.cmd (.init (Lambda.Identifier.mk "i" ()) mty[bv32]
    (.det (.const { underlying := (), type := mty[bv32] } (.bitvecConst 32 0))) {}),
   .loop (.det
     (.const { underlying := (), type := mty[bool] } (.boolConst true)))
     none
     []
     [.cmd (.set (Lambda.Identifier.mk "i" ()) (.det (addBV32
       (.read { underlying := (), type := mty[bv32] } (Lambda.Identifier.mk "i" ()) (some mty[bv32]))
       (.const { underlying := (), type := mty[bv32] } (.bitvecConst 32 1)))) {})]
     {}]

/--
info: ok: #[LOCATION 0,
 DECL (decl (i : unsignedbv[32])),
 ASSIGN (assign (i : unsignedbv[32]) (0 : unsignedbv[32])),
 GOTO 5 [((not(true : bool)) : bool)],
 GOTO 5,
 LOCATION 5,
 GOTO 12 [((not(true : bool)) : bool)],
 GOTO 8,
 LOCATION 8,
 ASSIGN (assign (i : unsignedbv[32]) (((i : unsignedbv[32]) + (1 : unsignedbv[32])) : unsignedbv[32])),
 GOTO 5 [((not(true : bool)) : bool)],
 GOTO 5,
 LOCATION 12]
-/
#guard_msgs in
#eval do
  let cfg := Imperative.stmtsToCFG loopCmds
  let ans ← Imperative.detCFGToGotoTransform Lambda.TEnv.default "test" cfg
  return format ans.instructions

-- Verify the loop back-edge: there should be a GOTO targeting the loop entry
/--
info: ok: ()
-/
#guard_msgs in
#eval do
  let cfg := Imperative.stmtsToCFG loopCmds
  let ans ← Imperative.detCFGToGotoTransform Lambda.TEnv.default "test" cfg
  let gotos := ans.instructions.toList.filter (fun (i : CProverGOTO.Instruction) =>
    i.type == CProverGOTO.InstructionType.GOTO && i.target.isSome)
  -- At least one GOTO should jump backwards (target < its own locationNum)
  assert! gotos.any (fun (i : CProverGOTO.Instruction) =>
    i.target.any (· < i.locationNum))

-------------------------------------------------------------------------------

/-! ### Test: empty CFG (single finish block) -/

private def emptyCmds : List (Imperative.Stmt LExprTP (Imperative.Cmd LExprTP)) := []

/--
info: ok: #[LOCATION 0]
-/
#guard_msgs in
#eval do
  let cfg := Imperative.stmtsToCFG emptyCmds
  let ans ← Imperative.detCFGToGotoTransform Lambda.TEnv.default "test" cfg
  return format ans.instructions

-------------------------------------------------------------------------------

/-! ### Test: assert and assume commands -/

private def assertAssumeCmds : List (Imperative.Stmt LExprTP (Imperative.Cmd LExprTP)) :=
  [.cmd (.assume "pre" (.const { underlying := (), type := mty[bool] } (.boolConst true)) {}),
   .cmd (.assert "post" (.const { underlying := (), type := mty[bool] } (.boolConst true)) {})]

/--
info: ok: #[LOCATION 0, ASSUME, ASSERT, GOTO 5 [((not(true : bool)) : bool)], GOTO 5, LOCATION 5]
-/
#guard_msgs in
#eval do
  let cfg := Imperative.stmtsToCFG assertAssumeCmds
  let ans ← Imperative.detCFGToGotoTransform Lambda.TEnv.default "test" cfg
  return format ans.instructions

-------------------------------------------------------------------------------

/-! ### Test: havoc command -/

private def havocCmds : List (Imperative.Stmt LExprTP (Imperative.Cmd LExprTP)) :=
  [.cmd (.init (Lambda.Identifier.mk "x" ()) mty[bv32]
    (.det (.const { underlying := (), type := mty[bv32] } (.bitvecConst 32 0))) {}),
   .cmd (.set (Lambda.Identifier.mk "x" ()) .nondet {})]

/--
info: ok: #[LOCATION 0,
 DECL (decl (x : unsignedbv[32])),
 ASSIGN (assign (x : unsignedbv[32]) (0 : unsignedbv[32])),
 ASSIGN (assign (x : unsignedbv[32]) (nondet : unsignedbv[32])),
 GOTO 6 [((not(true : bool)) : bool)],
 GOTO 6,
 LOCATION 6]
-/
#guard_msgs in
#eval do
  let cfg := Imperative.stmtsToCFG havocCmds
  let ans ← Imperative.detCFGToGotoTransform Lambda.TEnv.default "test" cfg
  return format ans.instructions

-------------------------------------------------------------------------------

/-! ### Test: entry block must be listed first -/

/--
info: error: [detCFGToGotoTransform] Entry label 'second' does not match first block label 'first'. The entry block must be listed first.
-/
#guard_msgs in
#eval do
  -- Construct a CFG where entry label doesn't match the first block
  let cfg : Imperative.CFG String (Imperative.BasicBlock String (Imperative.Cmd LExprTP) LExprTP) :=
    { entry := "second",
      blocks := [("first", { cmds := [], transfer := .finish .empty }),
                 ("second", { cmds := [], transfer := .finish .empty })] }
  let ans ← Imperative.detCFGToGotoTransform Lambda.TEnv.default "test" cfg
  return format ans.instructions

-------------------------------------------------------------------------------

/-! ### Test: all GOTOs have resolved targets (sequential) -/

/--
info: ok: ()
-/
#guard_msgs in
#eval do
  let cfg := Imperative.stmtsToCFG seqCmds
  let ans ← Imperative.detCFGToGotoTransform Lambda.TEnv.default "test" cfg
  let gotos := ans.instructions.toList.filter (fun (i : CProverGOTO.Instruction) =>
    i.type == CProverGOTO.InstructionType.GOTO)
  assert! gotos.all (fun (i : CProverGOTO.Instruction) => i.target.isSome)

-------------------------------------------------------------------------------

/-! ### Test: unresolved label produces an error -/

/--
info: error: [detCFGToGotoTransform] Unresolved label 'also_missing' referenced by GOTO at instruction index 1.
-/
#guard_msgs in
#eval do
  let trueExpr : LExprTP.Expr :=
    .const { underlying := (), type := mty[bool] } (.boolConst true)
  let blk : Imperative.BasicBlock String (Imperative.Cmd LExprTP) LExprTP :=
    { cmds := [], transfer := .condGoto trueExpr "missing_label" "also_missing" .empty }
  let cfg : Imperative.CFG String (Imperative.BasicBlock String (Imperative.Cmd LExprTP) LExprTP) :=
    { entry := "entry", blocks := [("entry", blk)] }
  let ans ← Imperative.detCFGToGotoTransform Lambda.TEnv.default "test" cfg
  return format ans.instructions

-------------------------------------------------------------------------------

/-! ### Test: `detCFGToGotoTransformWith` with a command translator that emits calls

A command type of its own: an `Imperative.Cmd`, or a call `lhs := callee(args)`,
which the translator emits with `emitFunctionCall`. -/

private inductive CallCmd where
  /-- An ordinary command. -/
  | cmd (c : Imperative.Cmd LExprTP)
  /-- `lhs := callee(args)`, or `callee(args)` without a left-hand side. -/
  | call (lhs : Option String) (callee : String) (args : List (Lambda.LExprTM TestParams))

private def callCmdToGoto (c : CallCmd) (trans : Imperative.GotoTransform LExprTP.TyEnv) :
    Except Format (Imperative.GotoTransform LExprTP.TyEnv) :=
  match c with
  | .cmd c => Imperative.Cmd.toGotoInstructions trans.T "test" c trans
  | .call lhs callee args => do
    let args ← args.mapM fun (a : Lambda.LExprTM TestParams) => Lambda.LExprT.toGotoExpr (TBase := TestParams.mono) a
    let lhs : CProverGOTO.Expr := match lhs with
      | some x => .symbol x (.UnsignedBV 32)
      | none => .nil
    let callee := CProverGOTO.Expr.symbol callee
      (CProverGOTO.Ty.mkFunctionType (args.map (·.type)) lhs.type)
    return Imperative.emitFunctionCall lhs callee args .nil trans

/-- `x := 0; x := f(7); if true then g()`, as three blocks: the entry block
    holds the call to `f` and branches, and both branches `finish`. -/
private def callCfg : Imperative.CFG String (Imperative.BasicBlock String CallCmd LExprTP) :=
  let bv32 (n : BitVec 32) : Lambda.LExprTM TestParams :=
    .const { underlying := (), type := mty[bv32] } (.bitvecConst 32 n)
  let trueExpr : LExprTP.Expr :=
    .const { underlying := (), type := mty[bool] } (.boolConst true)
  { entry := "entry",
    blocks := [
      ("entry", { cmds := [.cmd (.init (Lambda.Identifier.mk "x" ()) mty[bv32] (.det (bv32 0)) {}),
                           .call (some "x") "f" [bv32 7]],
                  transfer := .condGoto trueExpr "then" "else" .empty }),
      ("then", { cmds := [.call none "g" []], transfer := .finish .empty }),
      ("else", { cmds := [], transfer := .finish .empty })] }

-- Each call is one `FUNCTION_CALL`; with `finishJumpsToEnd`, each `finish` is a
-- GOTO to the location after the last block (11), where the caller emits the
-- function's exit.
/--
info: ok: #[LOCATION 0,
 DECL (decl (x : unsignedbv[32])),
 ASSIGN (assign (x : unsignedbv[32]) (0 : unsignedbv[32])),
 FUNCTION_CALL (function_call (x : unsignedbv[32]) (f : (code unsignedbv[32] unsignedbv[32])) ((arguments (7 : unsignedbv[32])) : empty)),
 GOTO 9 [((not(true : bool)) : bool)],
 GOTO 6,
 LOCATION 6,
 FUNCTION_CALL (function_call (nil : empty) (g : (code empty)) (arguments : empty)),
 GOTO 11,
 LOCATION 9,
 GOTO 11]
-/
#guard_msgs in
#eval do
  let ans ← Imperative.detCFGToGotoTransformWith Lambda.TEnv.default "test" callCmdToGoto callCfg
    (finishJumpsToEnd := true)
  return format ans.instructions

-- Every instruction, the calls included, takes the next location number.
/--
info: ok: #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
-/
#guard_msgs in
#eval do
  let ans ← Imperative.detCFGToGotoTransformWith Lambda.TEnv.default "test" callCmdToGoto callCfg
    (finishJumpsToEnd := true)
  return ans.instructions.map fun (i : CProverGOTO.Instruction) => i.locationNum

-- Without `finishJumpsToEnd`, a `finish` emits nothing, as in `detCFGToGotoTransform`.
/--
info: ok: #[LOCATION 0,
 DECL (decl (x : unsignedbv[32])),
 ASSIGN (assign (x : unsignedbv[32]) (0 : unsignedbv[32])),
 FUNCTION_CALL (function_call (x : unsignedbv[32]) (f : (code unsignedbv[32] unsignedbv[32])) ((arguments (7 : unsignedbv[32])) : empty)),
 GOTO 8 [((not(true : bool)) : bool)],
 GOTO 6,
 LOCATION 6,
 FUNCTION_CALL (function_call (nil : empty) (g : (code empty)) (arguments : empty)),
 LOCATION 8]
-/
#guard_msgs in
#eval do
  let ans ← Imperative.detCFGToGotoTransformWith Lambda.TEnv.default "test" callCmdToGoto callCfg
  return format ans.instructions

-- On a CFG of `Imperative.Cmd`s, `detCFGToGotoTransform` is `detCFGToGotoTransformWith`
-- with `Cmd.toGotoInstructions` as the command translator.
/-- info: ok: true -/
#guard_msgs in
#eval do
  let cfg := Imperative.stmtsToCFG iteCmds
  let a ← Imperative.detCFGToGotoTransform Lambda.TEnv.default "test" cfg
  let b ← Imperative.detCFGToGotoTransformWith Lambda.TEnv.default "test"
    (fun cmd trans => Imperative.Cmd.toGotoInstructions trans.T "test" cmd trans) cfg
  return toString (format a.instructions) == toString (format b.instructions)

-------------------------------------------------------------------------------

end
end
