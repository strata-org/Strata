/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import all StrataTest.Languages.GOTO.LambdaToCProverGOTO
meta import all Strata.Languages.GOTO.ToCProverGOTO
meta import all Strata.Backends.CBMC.GOTO.InstToJson
import all Strata.DL.Lambda.LState

meta section

-------------------------------------------------------------------------------

/- PoC of mapping Imperative parameterized by an expression language into GOTO
instructions -/

section
open Std (ToFormat Format format)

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

/--
Commands, parameterized by type-annotated Lambda expressions.

We assume in this test that the Lambda expressions are well-typed. In practice,
these should after Lambda's type inference pass.
-/
private abbrev Cmd := Imperative.Cmd LExprTP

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

-------------------------------------------------------------------------------

open Lambda.LTy.Syntax

def ExampleProgram1 : Imperative.Cmds LExprTP :=
  [.init (Lambda.Identifier.mk "s" ()) mty[bv32]
    (.det (.const { underlying := (), type := mty[bv32] } (.bitvecConst 32 0)))
    .empty,
   .set (Lambda.Identifier.mk "s" ())
    (.det (.const { underlying := (), type := mty[bv32] } (.bitvecConst 32 100)))
    .empty]

/--
info: ok: #[DECL (decl (s : unsignedbv[32])),
 ASSIGN (assign (s : unsignedbv[32]) (0 : unsignedbv[32])),
 ASSIGN (assign (s : unsignedbv[32]) (100 : unsignedbv[32]))]
-/
#guard_msgs in
#eval do let ans ← Imperative.Cmds.toGotoTransform Lambda.TEnv.default "one" ExampleProgram1
          return format ans.instructions

-------------------------------------------------------------------------------


/- (100 : bv32) + (200 : bv32) -/
private def addBV32LExpr (op1 op2 : Lambda.LExprTM TestParams) : Lambda.LExprTM TestParams :=
  (Lambda.LExpr.app { underlying := (), type := mty[bv32] }
    (Lambda.LExpr.app { underlying := (), type := mty[bv32 → bv32] }
      (.op { underlying := (), type := mty[bv32 → bv32 → bv32] } (Lambda.Identifier.mk "Bv32.Add" ()) (some mty[bv32 → bv32 → bv32])) op1)
    op2)

def ExampleProgram2 : Imperative.Cmds LExprTP :=
  [.init (Lambda.Identifier.mk "s" ()) mty[bv32]
    (.det (.const { underlying := (), type := mty[bv32] } (.bitvecConst 32 0)))
    .empty,
   .set (Lambda.Identifier.mk "s" ())
    (.det (addBV32LExpr (.const { underlying := (), type := mty[bv32] } (.bitvecConst 32 100))
    (.const { underlying := (), type := mty[bv32] } (.bitvecConst 32 200))))
    .empty]

/--
info: ok: #[DECL (decl (s : unsignedbv[32])),
 ASSIGN (assign (s : unsignedbv[32]) (0 : unsignedbv[32])),
 ASSIGN (assign (s : unsignedbv[32]) (((100 : unsignedbv[32]) + (200 : unsignedbv[32])) : unsignedbv[32]))]
-/
#guard_msgs in
#eval do let ans ← Imperative.Cmds.toGotoTransform Lambda.TEnv.default "two" ExampleProgram2
          return format ans.instructions

-------------------------------------------------------------------------------

-- (FIXME) Is this the right way to deal with non-det. expressions?

def ExampleProgram3 : Imperative.Cmds LExprTP :=
  [.init (Lambda.Identifier.mk "x" ()) mty[bv32]
    (.det (.const { underlying := (), type := mty[bv32] } (.bitvecConst 32 0)))
    .empty,
   .init (Lambda.Identifier.mk "y" ()) mty[bv32]
    (.det (.const { underlying := (), type := mty[bv32] } (.bitvecConst 32 0)))
    .empty,
   .set (Lambda.Identifier.mk "x" ()) .nondet .empty,
   .set (Lambda.Identifier.mk "y" ()) .nondet .empty,
   .init (Lambda.Identifier.mk "z" ()) mty[bv32]
    (.det (addBV32LExpr (.read { underlying := (), type := mty[bv32] } (Lambda.Identifier.mk "x" ()) (some mty[bv32])) (.read { underlying := (), type := mty[bv32] } (Lambda.Identifier.mk "y" ()) (some mty[bv32]))))
    .empty]

/--
info: ok: #[DECL (decl (x : unsignedbv[32])),
 ASSIGN (assign (x : unsignedbv[32]) (0 : unsignedbv[32])),
 DECL (decl (y : unsignedbv[32])),
 ASSIGN (assign (y : unsignedbv[32]) (0 : unsignedbv[32])),
 ASSIGN (assign (x : unsignedbv[32]) (nondet : unsignedbv[32])),
 ASSIGN (assign (y : unsignedbv[32]) (nondet : unsignedbv[32])),
 DECL (decl (z : unsignedbv[32])),
 ASSIGN (assign (z : unsignedbv[32]) (((x : unsignedbv[32]) + (y : unsignedbv[32])) : unsignedbv[32]))]
-/
#guard_msgs in
#eval do let ans ← Imperative.Cmds.toGotoTransform Lambda.TEnv.default "three" ExampleProgram3
          return format ans.instructions

-------------------------------------------------------------------------------

/-! ## Tests for Statement Transformation -/

/-- Test block statement transformation -/
def ExampleStmt1 : List (Imperative.Stmt LExprTP (Imperative.Cmd LExprTP)) :=
  [.block "test_block"
    [.cmd (.init (Lambda.Identifier.mk "x" ()) mty[bv32] (.det (.const { underlying := (), type := mty[bv32] } (.bitvecConst 32 10))) {}),
     .cmd (.set (Lambda.Identifier.mk "x" ()) (.det (.const { underlying := (), type := mty[bv32] } (.bitvecConst 32 20))) {})]
    {}]

/--
info: ok: #[LOCATION 0,
 DECL (decl (x : unsignedbv[32])),
 ASSIGN (assign (x : unsignedbv[32]) (10 : unsignedbv[32])),
 ASSIGN (assign (x : unsignedbv[32]) (20 : unsignedbv[32])),
 LOCATION 4]
-/
#guard_msgs in
#eval do let ans ← Imperative.Stmts.toGotoTransform Lambda.TEnv.default "test1" ExampleStmt1
          return format ans.instructions

-------------------------------------------------------------------------------

/-- Test if-then-else (ite) statement transformation -/
def ExampleStmt2 : List (Imperative.Stmt LExprTP (Imperative.Cmd LExprTP)) :=
  [.cmd (.init (Lambda.Identifier.mk "x" ()) mty[bv32] (.det (.const { underlying := (), type := mty[bv32] } (.bitvecConst 32 0))) {}),
   .cmd (.init (Lambda.Identifier.mk "y" ()) mty[bv32] (.det (.const { underlying := (), type := mty[bv32] } (.bitvecConst 32 0))) {}),
   .ite (.det
     (.const { underlying := (), type := mty[bool] } (.boolConst true)))
     [.cmd (.set (Lambda.Identifier.mk "x" ()) (.det (.const { underlying := (), type := mty[bv32] } (.bitvecConst 32 10))) {})]
     [.cmd (.set (Lambda.Identifier.mk "y" ()) (.det (.const { underlying := (), type := mty[bv32] } (.bitvecConst 32 20))) {})]
     {}]

/--
info: ok: #[DECL (decl (x : unsignedbv[32])),
 ASSIGN (assign (x : unsignedbv[32]) (0 : unsignedbv[32])),
 DECL (decl (y : unsignedbv[32])),
 ASSIGN (assign (y : unsignedbv[32]) (0 : unsignedbv[32])),
 GOTO 7 [((not(true : bool)) : bool)],
 ASSIGN (assign (x : unsignedbv[32]) (10 : unsignedbv[32])),
 GOTO 9,
 LOCATION 7,
 ASSIGN (assign (y : unsignedbv[32]) (20 : unsignedbv[32])),
 LOCATION 9]
-/
#guard_msgs in
#eval do let ans ← Imperative.Stmts.toGotoTransform Lambda.TEnv.default "test2" ExampleStmt2
          return format ans.instructions

-------------------------------------------------------------------------------

/-- Test loop statement transformation -/
def ExampleStmt3 : List (Imperative.Stmt LExprTP (Imperative.Cmd LExprTP)) :=
  [.cmd (.init (Lambda.Identifier.mk "i" ()) mty[bv32] (.det (.const { underlying := (), type := mty[bv32] } (.bitvecConst 32 0))) {}),
   .loop (.det
     (.const { underlying := (), type := mty[bool] } (.boolConst true)))
     none
     []
     [.cmd (.set (Lambda.Identifier.mk "i" ()) (.det (addBV32LExpr
       (.read { underlying := (), type := mty[bv32] } (Lambda.Identifier.mk "i" ()) (some mty[bv32]))
       (.const { underlying := (), type := mty[bv32] } (.bitvecConst 32 1)))) {})]
     {}]

/--
info: ok: #[DECL (decl (i : unsignedbv[32])),
 ASSIGN (assign (i : unsignedbv[32]) (0 : unsignedbv[32])),
 LOCATION 2,
 GOTO 6 [((not(true : bool)) : bool)],
 ASSIGN (assign (i : unsignedbv[32]) (((i : unsignedbv[32]) + (1 : unsignedbv[32])) : unsignedbv[32])),
 GOTO 2,
 LOCATION 6]
-/
#guard_msgs in
#eval do let ans ← Imperative.Stmts.toGotoTransform Lambda.TEnv.default "test3" ExampleStmt3
          return format ans.instructions

-------------------------------------------------------------------------------

/-- Test nested control flow: if inside block -/
def ExampleStmt4 : List (Imperative.Stmt LExprTP (Imperative.Cmd LExprTP)) :=
  [.block "outer"
    [.cmd (.init (Lambda.Identifier.mk "x" ()) mty[bv32] (.det (.const { underlying := (), type := mty[bv32] } (.bitvecConst 32 0))) {}),
     .ite (.det
       (.const { underlying := (), type := mty[bool] } (.boolConst true)))
       [.cmd (.set (Lambda.Identifier.mk "x" ()) (.det (.const { underlying := (), type := mty[bv32] } (.bitvecConst 32 100))) {})]
       []
       {}]
    {}]

/--
info: ok: #[LOCATION 0,
 DECL (decl (x : unsignedbv[32])),
 ASSIGN (assign (x : unsignedbv[32]) (0 : unsignedbv[32])),
 GOTO 6 [((not(true : bool)) : bool)],
 ASSIGN (assign (x : unsignedbv[32]) (100 : unsignedbv[32])),
 GOTO 7,
 LOCATION 6,
 LOCATION 7,
 LOCATION 8]
-/
#guard_msgs in
#eval do let ans ← Imperative.Stmts.toGotoTransform Lambda.TEnv.default "test4" ExampleStmt4
          return format ans.instructions

-------------------------------------------------------------------------------

/-- Test exit statement transformation -/
def ExampleStmt5 : List (Imperative.Stmt LExprTP (Imperative.Cmd LExprTP)) :=
  [.cmd (.init (Lambda.Identifier.mk "x" ()) mty[bv32] (.det (.const { underlying := (), type := mty[bv32] } (.bitvecConst 32 0))) {}),
   .exit "target_label" {},
   .cmd (.set (Lambda.Identifier.mk "x" ()) (.det (.const { underlying := (), type := mty[bv32] } (.bitvecConst 32 10))) {}),
   .block "target_label"
     [.cmd (.set (Lambda.Identifier.mk "x" ()) (.det (.const { underlying := (), type := mty[bv32] } (.bitvecConst 32 20))) {})]
     {}]

/--
info: ok: #[DECL (decl (x : unsignedbv[32])),
 ASSIGN (assign (x : unsignedbv[32]) (0 : unsignedbv[32])),
 GOTO 6,
 ASSIGN (assign (x : unsignedbv[32]) (10 : unsignedbv[32])),
 LOCATION 4,
 ASSIGN (assign (x : unsignedbv[32]) (20 : unsignedbv[32])),
 LOCATION 6]
-/
#guard_msgs in
#eval do let ans ← Imperative.Stmts.toGotoTransform Lambda.TEnv.default "test5" ExampleStmt5
          return format ans.instructions

-------------------------------------------------------------------------------

/-- Test complex nested control flow: loop with if inside -/
def ExampleStmt6 : List (Imperative.Stmt LExprTP (Imperative.Cmd LExprTP)) :=
  [.cmd (.init (Lambda.Identifier.mk "i" ()) mty[bv32] (.det (.const { underlying := (), type := mty[bv32] } (.bitvecConst 32 0))) {}),
   .cmd (.init (Lambda.Identifier.mk "sum" ()) mty[bv32] (.det (.const { underlying := (), type := mty[bv32] } (.bitvecConst 32 0))) {}),
   .loop (.det
     (.const { underlying := (), type := mty[bool] } (.boolConst true)))
     none
     []
     [.ite (.det
       (.const { underlying := (), type := mty[bool] } (.boolConst true)))
       [.cmd (.set (Lambda.Identifier.mk "sum" ()) (.det (addBV32LExpr
         (.read { underlying := (), type := mty[bv32] } (Lambda.Identifier.mk "sum" ()) (some mty[bv32]))
         (.read { underlying := (), type := mty[bv32] } (Lambda.Identifier.mk "i" ()) (some mty[bv32])))) {})]
       []
       {},
      .cmd (.set (Lambda.Identifier.mk "i" ()) (.det (addBV32LExpr
        (.read { underlying := (), type := mty[bv32] } (Lambda.Identifier.mk "i" ()) (some mty[bv32]))
        (.const { underlying := (), type := mty[bv32] } (.bitvecConst 32 1)))) {})]
     {}]

/--
info: ok: #[DECL (decl (i : unsignedbv[32])),
 ASSIGN (assign (i : unsignedbv[32]) (0 : unsignedbv[32])),
 DECL (decl (sum : unsignedbv[32])),
 ASSIGN (assign (sum : unsignedbv[32]) (0 : unsignedbv[32])),
 LOCATION 4,
 GOTO 13 [((not(true : bool)) : bool)],
 GOTO 9 [((not(true : bool)) : bool)],
 ASSIGN (assign (sum : unsignedbv[32]) (((sum : unsignedbv[32]) + (i : unsignedbv[32])) : unsignedbv[32])),
 GOTO 10,
 LOCATION 9,
 LOCATION 10,
 ASSIGN (assign (i : unsignedbv[32]) (((i : unsignedbv[32]) + (1 : unsignedbv[32])) : unsignedbv[32])),
 GOTO 4,
 LOCATION 13]
-/
#guard_msgs in
#eval do let ans ← Imperative.Stmts.toGotoTransform Lambda.TEnv.default "test6" ExampleStmt6
          return format ans.instructions

-------------------------------------------------------------------------------

/-- Test multiple blocks in sequence -/
def ExampleStmt7 : List (Imperative.Stmt LExprTP (Imperative.Cmd LExprTP)) :=
  [.block "block1"
     [.cmd (.init (Lambda.Identifier.mk "x" ()) mty[bv32] (.det (.const { underlying := (), type := mty[bv32] } (.bitvecConst 32 10))) {})]
     {},
   .block "block2"
     [.cmd (.init (Lambda.Identifier.mk "y" ()) mty[bv32] (.det (.const { underlying := (), type := mty[bv32] } (.bitvecConst 32 20))) {})]
     {},
   .block "block3"
     [.cmd (.set (Lambda.Identifier.mk "x" ())
       (.det (addBV32LExpr
         (.read { underlying := (), type := mty[bv32] } (Lambda.Identifier.mk "x" ()) (some mty[bv32]))
         (.read { underlying := (), type := mty[bv32] } (Lambda.Identifier.mk "y" ()) (some mty[bv32])))) {})]
     {}]

/--
info: ok: #[LOCATION 0,
 DECL (decl (x : unsignedbv[32])),
 ASSIGN (assign (x : unsignedbv[32]) (10 : unsignedbv[32])),
 LOCATION 3,
 LOCATION 4,
 DECL (decl (y : unsignedbv[32])),
 ASSIGN (assign (y : unsignedbv[32]) (20 : unsignedbv[32])),
 LOCATION 7,
 LOCATION 8,
 ASSIGN (assign (x : unsignedbv[32]) (((x : unsignedbv[32]) + (y : unsignedbv[32])) : unsignedbv[32])),
 LOCATION 10]
-/
#guard_msgs in
#eval do let ans ← Imperative.Stmts.toGotoTransform Lambda.TEnv.default "test7" ExampleStmt7
          return format ans.instructions

-------------------------------------------------------------------------------

/-- Test empty branches in if-then-else -/
def ExampleStmt8 : List (Imperative.Stmt LExprTP (Imperative.Cmd LExprTP)) :=
  [.cmd (.init (Lambda.Identifier.mk "x" ()) mty[bv32] (.det (.const { underlying := (), type := mty[bv32] } (.bitvecConst 32 0))) {}),
   .ite (.det
     (.const { underlying := (), type := mty[bool] } (.boolConst true)))
     []
     [.cmd (.set (Lambda.Identifier.mk "x" ()) (.det (.const { underlying := (), type := mty[bv32] } (.bitvecConst 32 100))) {})]
     {}]

/--
info: ok: #[DECL (decl (x : unsignedbv[32])),
 ASSIGN (assign (x : unsignedbv[32]) (0 : unsignedbv[32])),
 GOTO 4 [((not(true : bool)) : bool)],
 GOTO 6,
 LOCATION 4,
 ASSIGN (assign (x : unsignedbv[32]) (100 : unsignedbv[32])),
 LOCATION 6]
-/
#guard_msgs in
#eval do let ans ← Imperative.Stmts.toGotoTransform Lambda.TEnv.default "test8" ExampleStmt8
          return format ans.instructions

-------------------------------------------------------------------------------

/-- Test loop with empty body -/
def ExampleStmt9 : List (Imperative.Stmt LExprTP (Imperative.Cmd LExprTP)) :=
  [.loop (.det
     (.const { underlying := (), type := mty[bool] } (.boolConst false)))
     none
     []
     []
     {}]

/--
info: ok: #[LOCATION 0, GOTO 3 [((not(false : bool)) : bool)], GOTO 0, LOCATION 3]
-/
#guard_msgs in
#eval do let ans ← Imperative.Stmts.toGotoTransform Lambda.TEnv.default "test9" ExampleStmt9
          return format ans.instructions

-------------------------------------------------------------------------------

/-- Test assertions and assumptions within control flow -/
def ExampleStmt10 : List (Imperative.Stmt LExprTP (Imperative.Cmd LExprTP)) :=
  [.cmd (.init (Lambda.Identifier.mk "x" ()) mty[bv32] (.det (.const { underlying := (), type := mty[bv32] } (.bitvecConst 32 5))) {}),
   .ite (.det
     (.const { underlying := (), type := mty[bool] } (.boolConst true)))
     [.cmd (.assume "precond" (.const { underlying := (), type := mty[bool] } (.boolConst true)) {}),
      .cmd (.set (Lambda.Identifier.mk "x" ()) (.det (.const { underlying := (), type := mty[bv32] } (.bitvecConst 32 10))) {}),
      .cmd (.assert "postcond" (.const { underlying := (), type := mty[bool] } (.boolConst true)) {})]
     []
     {}]

/--
info: ok: #[DECL (decl (x : unsignedbv[32])),
 ASSIGN (assign (x : unsignedbv[32]) (5 : unsignedbv[32])),
 GOTO 7 [((not(true : bool)) : bool)],
 ASSUME,
 ASSIGN (assign (x : unsignedbv[32]) (10 : unsignedbv[32])),
 ASSERT,
 GOTO 8,
 LOCATION 7,
 LOCATION 8]
-/
#guard_msgs in
#eval do let ans ← Imperative.Stmts.toGotoTransform Lambda.TEnv.default "test10" ExampleStmt10
          return format ans.instructions

-------------------------------------------------------------------------------

/-- Test cover command translates to `ASSERT(¬b)`. -/
def ExampleCover : List (Imperative.Stmt LExprTP (Imperative.Cmd LExprTP)) :=
  [.cmd (.cover "reachable" (.const { underlying := (), type := mty[bool] } (.boolConst true)) {})]

/--
info: ok: #[ASSERT [((not(true : bool)) : bool)]]
-/
#guard_msgs in
#eval do let ans ← Imperative.Stmts.toGotoTransform Lambda.TEnv.default "testCover" ExampleCover
          return format ans.instructions

/-- Test nondeterministic `init` translates to DECL + nondet ASSIGN. -/
def ExampleInitNondet : List (Imperative.Stmt LExprTP (Imperative.Cmd LExprTP)) :=
  [.cmd (.init (Lambda.Identifier.mk "x" ()) mty[bv32] .nondet {})]

/--
info: ok: #[DECL (decl (x : unsignedbv[32])), ASSIGN (assign (x : unsignedbv[32]) (nondet : unsignedbv[32]))]
-/
#guard_msgs in
#eval do let ans ← Imperative.Stmts.toGotoTransform Lambda.TEnv.default "testInitNondet" ExampleInitNondet
          return format ans.instructions

-------------------------------------------------------------------------------

-- Test that contracts are included in the function symbol's code type
/-- info: Except.ok () -/
#guard_msgs in
#eval do
  let reqExpr ← CProverGOTO.exprToJson
    (CProverGOTO.Expr.gt (.symbol "x" .Integer) (.constant "0" .Integer))
  let contracts := [("#spec_requires",
    Lean.Json.mkObj [("id", ""), ("sub", Lean.Json.arr #[reqExpr])])]
  let (_, sym) := CProverGOTO.createFunctionSymbol "test_fn" [("x", .Integer)] .Empty contracts
  let namedSub := sym.type.getObjValD "namedSub"
  let specReq := namedSub.getObjValD "#spec_requires"
  assert! specReq != Lean.Json.null
  match specReq.getObjValD "sub" with
  | .arr a => assert! a.size == 1
  | _ => assert! false

-------------------------------------------------------------------------------

-- Test loop with invariant attaches #spec_loop_invariant to backward GOTO
def ExampleLoopInvariant : List (Imperative.Stmt LExprTP (Imperative.Cmd LExprTP)) :=
  [.cmd (.init (Lambda.Identifier.mk "i" ()) mty[bv32] (.det (.const { underlying := (), type := mty[bv32] } (.bitvecConst 32 0))) {}),
   .loop (.det
     (.const { underlying := (), type := mty[bool] } (.boolConst true)))
     none
     [("inv_true", .const { underlying := (), type := mty[bool] } (.boolConst true))]  -- invariant: true
     [.cmd (.set (Lambda.Identifier.mk "i" ()) (.det (addBV32LExpr
       (.read { underlying := (), type := mty[bv32] } (Lambda.Identifier.mk "i" ()) (some mty[bv32]))
       (.const { underlying := (), type := mty[bv32] } (.bitvecConst 32 1)))) {})]
     {}]

/--
info: ok: #[DECL (decl (i : unsignedbv[32])),
 ASSIGN (assign (i : unsignedbv[32]) (0 : unsignedbv[32])),
 LOCATION 2,
 GOTO 6 [((not(true : bool)) : bool)],
 ASSIGN (assign (i : unsignedbv[32]) (((i : unsignedbv[32]) + (1 : unsignedbv[32])) : unsignedbv[32])),
 GOTO 2,
 LOCATION 6]
-/
#guard_msgs in
#eval do let ans ← Imperative.Stmts.toGotoTransform Lambda.TEnv.default "testInv" ExampleLoopInvariant
          return format ans.instructions

-- The backward GOTO (location 5, targeting location 2) should have the invariant
/-- info: ok: () -/
#guard_msgs in
#eval do
  let ans ← Imperative.Stmts.toGotoTransform Lambda.TEnv.default "testInv" ExampleLoopInvariant
  let backGotos := ans.instructions.toList.filter (fun (i : CProverGOTO.Instruction) =>
    i.type == CProverGOTO.InstructionType.GOTO && i.target == some 2)
  assert! backGotos.length == 1
  let inv := backGotos[0]!.guard.getNamedField "#spec_loop_invariant"
  assert! inv.isSome

-------------------------------------------------------------------------------

-- Test: loop with measure emits #spec_decreases on backward GOTO
private def ExampleLoopMeasure : List (Imperative.Stmt LExprTP (Imperative.Cmd LExprTP)) :=
  open Lambda.LTy.Syntax Lambda.LExpr.Syntax in
  [.cmd (.init (Lambda.Identifier.mk "i" ()) mty[int]
     (.det (.const { underlying := (), type := mty[int] } (.intConst 10))) {}),
   .loop
     -- guard: true
     (.det (.const { underlying := (), type := mty[bool] } (.boolConst true)))
     -- measure: i
     (some (.read { underlying := (), type := mty[int] } (Lambda.Identifier.mk "i" ()) (some mty[int])))
     -- invariants: [true]
     [("inv_true", .const { underlying := (), type := mty[bool] } (.boolConst true))]
     -- body: empty
     []
     {}]

#guard
  match Imperative.Stmts.toGotoTransform Lambda.TEnv.default "testMeas" ExampleLoopMeasure with
  | .error _ => false
  | .ok ans =>
    let backGotos := ans.instructions.toList.filter (fun (i : CProverGOTO.Instruction) =>
      i.type == CProverGOTO.InstructionType.GOTO && i.target == some 2)
    match backGotos with
    | backGoto :: [] =>
      let invariant := backGoto.guard.getNamedField "#spec_loop_invariant"
      let decreases := backGoto.guard.getNamedField "#spec_decreases"
      let measureShape := match decreases with
        | some dec =>
          dec.id == CProverGOTO.Expr.Identifier.multiary .Tuple &&
            dec.type == .Empty &&
            match dec.operands with
            | operand :: [] =>
              operand.id == CProverGOTO.Expr.Identifier.nullary
                (.symbol "i") &&
                operand.type == .Integer && operand.operands.isEmpty
            | _ => false
        | none => false
      invariant.isSome && measureShape
    | _ => false

-------------------------------------------------------------------------------

-- Test: property summary in metadata flows to GOTO assert comment
def ExamplePropertySummary : Imperative.Cmds LExprTP :=
  let md : Imperative.MetaData LExprTP :=
    Imperative.MetaData.empty.withPropertySummary "divisor is non-zero"
  [.assert "assert_0" (.const { underlying := (), type := mty[bool] } (.boolConst true)) md]

/-- info: ok: () -/
#guard_msgs in
#eval do
  let ans ← Imperative.Cmds.toGotoTransform Lambda.TEnv.default "testSummary" ExamplePropertySummary
  let asserts := ans.instructions.toList.filter (fun (i : CProverGOTO.Instruction) =>
    i.type == CProverGOTO.InstructionType.ASSERT)
  assert! asserts.length == 1
  -- The comment should be the property summary, not the label
  assert! asserts[0]!.sourceLoc.comment == "divisor is non-zero"

-- Test: without property summary, the label is used as comment
def ExampleNoPropertySummary : Imperative.Cmds LExprTP :=
  [.assert "my_label" (.const { underlying := (), type := mty[bool] } (.boolConst true)) .empty]

/-- info: ok: () -/
#guard_msgs in
#eval do
  let ans ← Imperative.Cmds.toGotoTransform Lambda.TEnv.default "testNoSummary" ExampleNoPropertySummary
  let asserts := ans.instructions.toList.filter (fun (i : CProverGOTO.Instruction) =>
    i.type == CProverGOTO.InstructionType.ASSERT)
  assert! asserts.length == 1
  assert! asserts[0]!.sourceLoc.comment == "my_label"

-------------------------------------------------------------------------------

end

end
