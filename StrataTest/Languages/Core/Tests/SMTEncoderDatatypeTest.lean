/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.DL.Lambda
meta import Strata.DL.Lambda.LExpr
meta import Strata.DL.Lambda.LState
meta import Strata.DL.Lambda.LTy
meta import Strata.DL.Lambda.TypeFactory
meta import Strata.Languages.SMT.Term
meta import Strata.Languages.SMT.Encoder
meta import Strata.Languages.Core.Env
meta import Strata.Languages.Core.Factory
meta import Strata.Languages.Core.Identifiers
meta import Strata.Languages.Core.Options
meta import Strata.Languages.Core.SMTEncoder
meta import Strata.Languages.Core.Verifier
meta import StrataTest.Languages.SMT.EncodingTestUtils

meta section

open Strata.SMT.TestUtils

/-!
This file contains unit tests for SMT datatype encoding.

These tests render commands to a buffer and compare strings; no solver runs
behind them. So an expectation here is only as good as its agreement with what
a solver accepts — check any change against `cvc5` and `z3` rather than against
the encoder's current output.

The type-parameter lists read `par (|α|)`: `α` is not an ASCII letter, so it is
not a legal SMT-LIB simple symbol, and both solvers reject the unquoted
spelling outright.
-/

namespace Core

section DatatypeTests
private abbrev testLoc : ExprSourceLoc := ExprSourceLoc.synthesized "test"

open Lambda
open Std

/-! ## Test Datatypes -/

/-- Option α = None | Some α -/
def optionDatatype : LDatatype Unit :=
  { name := "TestOption"
    typeArgs := ["α"]
    constrs := [
      { name := ⟨"None", ()⟩, args := [], testerName := "TestOption..isNone" },
      { name := ⟨"Some", ()⟩, args := [(⟨"val", ()⟩, .ftvar "α")], testerName := "TestOption..isSome"  }
    ]
    constrs_ne := by decide }

/-- List α = Nil | Cons α (List |α|) -/
def listDatatype : LDatatype Unit :=
  { name := "TestList"
    typeArgs := ["α"]
    constrs := [
      { name := ⟨"Nil", ()⟩, args := [], testerName := "TestList..isNil" },
      { name := ⟨"Cons", ()⟩, args := [
          (⟨"head", ()⟩, .ftvar "α"),
          (⟨"tail", ()⟩, .tcons "TestList" [.ftvar "α"])
        ], testerName := "TestList..isCons" }
    ]
    constrs_ne := by decide }

/-- Tree α = Leaf | Node α (Tree |α|) (Tree |α|) -/
def treeDatatype : LDatatype Unit :=
  { name := "TestTree"
    typeArgs := ["α"]
    constrs := [
      { name := ⟨"Leaf", ()⟩, args := [], testerName := "TestTree..isLeaf" },
      { name := ⟨"Node", ()⟩, args := [
          (⟨"value", ()⟩, .ftvar "α"),
          (⟨"left", ()⟩, .tcons "TestTree" [.ftvar "α"]),
          (⟨"right", ()⟩, .tcons "TestTree" [.ftvar "α"])
        ], testerName := "TestTree..isNode" }
    ]
    constrs_ne := by decide }
/--
Convert an expression to full SMT string including datatype declarations.
`blocks` is a list of mutual blocks (each block is a list of mutually recursive datatypes).
-/
def toSMTStringWithDatatypeBlocks (e : Core.CoreExpr) (blocks : List (List (LDatatype Unit))) (useArrayTheory : Bool := false): IO String := do
  match Env.init.addDatatypes blocks with
  | .error msg => return s!"Error creating environment: {msg}"
  | .ok env =>
    -- Set the TypeFactory for correct datatype emission ordering, and the flag.
    let ctx := { SMT.Context.default.withTypeFactory env.datatypes with useArrayTheory }
    match toSMTTerm env.factory [] e ctx {} with
    | .error err => return err.pretty
    | .ok (smt, ctx, _) =>
      -- Emit the full SMT output including datatype declarations
      let b ← IO.mkRef { : IO.FS.Stream.Buffer }
      let solver ← Strata.SMT.Solver.bufferWriter b
      let action : Strata.SMT.SolverEncodingM Unit := do
        -- First emit datatypes
        ctx.emitDatatypes
        -- Then encode the term
        let _ ← (Strata.SMT.Encoder.encodeTerm smt).run Strata.SMT.EncoderState.init
        pure ()
      try
        let _ ← runSolverEncoding solver action
        let contents ← b.get
        if h: contents.data.IsValidUTF8 then
          return String.fromUTF8 contents.data h
        else
          return "Invalid UTF-8 in output"
      catch e =>
        return s!"Error: {e}"

/--
Convert an expression to full SMT string including datatype declarations.
Each datatype is treated as its own (non-mutual) block.
-/
def toSMTStringWithDatatypes (e : Core.CoreExpr) (datatypes : List (LDatatype Unit)) (useArrayTheory : Bool := false): IO String :=
  toSMTStringWithDatatypeBlocks e (datatypes.map (fun d => [d])) useArrayTheory

/-! ## Test Cases with Guard Messages -/

-- Test 1: Simple datatype (Option) - zero-argument constructor
/--
info: (declare-datatype TestOption (par (|α|) (
  (None)
  (Some (TestOption..val |α|)))))
; x
(declare-const x (TestOption Int))
-/
#guard_msgs in
#eval format <$> toSMTStringWithDatatypes
  (.read testLoc (⟨"x", ()⟩) (.some (.tcons "TestOption" [.int])))
  [optionDatatype]

-- Test 2: Recursive datatype (List) - using List type
/--
info: (declare-datatype TestList (par (|α|) (
  (Nil)
  (Cons (TestList..head |α|) (TestList..tail (TestList |α|))))))
; xs
(declare-const xs (TestList Int))
-/
#guard_msgs in
#eval format <$> toSMTStringWithDatatypes
  (.read testLoc (⟨"xs", ()⟩) (.some (.tcons "TestList" [.int])))
  [listDatatype]

-- Test 3: Multiple constructors - Tree with Leaf and Node
/--
info: (declare-datatype TestTree (par (|α|) (
  (Leaf)
  (Node (TestTree..value |α|) (TestTree..left (TestTree |α|)) (TestTree..right (TestTree |α|))))))
; tree
(declare-const tree (TestTree Bool))
-/
#guard_msgs in
#eval format <$> toSMTStringWithDatatypes
  (.read testLoc (⟨"tree", ()⟩) (.some (.tcons "TestTree" [.bool])))
  [treeDatatype]

-- Test 4: Parametric datatype instantiation - List Int
/--
info: (declare-datatype TestList (par (|α|) (
  (Nil)
  (Cons (TestList..head |α|) (TestList..tail (TestList |α|))))))
; intList
(declare-const intList (TestList Int))
-/
#guard_msgs in
#eval format <$> toSMTStringWithDatatypes
  (.read testLoc (⟨"intList", ()⟩) (.some (.tcons "TestList" [.int])))
  [listDatatype]

-- Test 5: Parametric datatype instantiation - List Bool (should reuse same datatype)
/--
info: (declare-datatype TestList (par (|α|) (
  (Nil)
  (Cons (TestList..head |α|) (TestList..tail (TestList |α|))))))
; boolList
(declare-const boolList (TestList Bool))
-/
#guard_msgs in
#eval format <$> toSMTStringWithDatatypes
  (.read testLoc (⟨"boolList", ()⟩) (.some (.tcons "TestList" [.bool])))
  [listDatatype]

-- Test 6: Multi-field constructor - Tree with 3 fields
/--
info: (declare-datatype TestTree (par (|α|) (
  (Leaf)
  (Node (TestTree..value |α|) (TestTree..left (TestTree |α|)) (TestTree..right (TestTree |α|))))))
; intTree
(declare-const intTree (TestTree Int))
-/
#guard_msgs in
#eval format <$> toSMTStringWithDatatypes
  (.read testLoc (⟨"intTree", ()⟩) (.some (.tcons "TestTree" [.int])))
  [treeDatatype]

-- Test 7: Nested parametric types - List of Option (should declare both datatypes)
/--
info: (declare-datatype TestOption (par (|α|) (
  (None)
  (Some (TestOption..val |α|)))))
(declare-datatype TestList (par (|α|) (
  (Nil)
  (Cons (TestList..head |α|) (TestList..tail (TestList |α|))))))
; listOfOption
(declare-const listOfOption (TestList (TestOption Int)))
-/
#guard_msgs in
#eval format <$> toSMTStringWithDatatypes
  (.read testLoc (⟨"listOfOption", ()⟩) (.some (.tcons "TestList" [.tcons "TestOption" [.int]])))
  [optionDatatype, listDatatype]

/-! ## Constructor Application Tests -/

-- Test 8: None constructor (zero-argument)
/--
info: (declare-datatype TestOption (par (|α|) (
  (None)
  (Some (TestOption..val |α|)))))
-/
#guard_msgs in
#eval format <$> toSMTStringWithDatatypes
  (.op testLoc (⟨"None", ()⟩) (.some (.tcons "TestOption" [.int])))
  [optionDatatype]

-- Test 9: Some constructor (single-argument)
/--
info: (declare-datatype TestOption (par (|α|) (
  (None)
  (Some (TestOption..val |α|)))))
-/
#guard_msgs in
#eval format <$> toSMTStringWithDatatypes
  (.app testLoc (.op testLoc (⟨"Some",
      ()⟩) (.some (.arrow .int (.tcons "TestOption" [.int])))) (.intConst testLoc 42))
  [optionDatatype]

-- Test 10: Cons constructor (multi-argument)
/--
info: (declare-datatype TestList (par (|α|) (
  (Nil)
  (Cons (TestList..head |α|) (TestList..tail (TestList |α|))))))
-/
#guard_msgs in
#eval format <$> toSMTStringWithDatatypes
  (.app testLoc
    (.app testLoc (.op testLoc (⟨"Cons",
        ()⟩) (.some (.arrow .int (.arrow (.tcons "TestList" [.int]) (.tcons "TestList" [.int])))))
      (.intConst testLoc 1))
    (.op testLoc (⟨"Nil", ()⟩) (.some (.tcons "TestList" [.int]))))
  [listDatatype]

/-! ## Tester Function Tests  -/

-- Test 11: isNone tester
/--
info: (declare-datatype TestOption (par (|α|) (
  (None)
  (Some (TestOption..val |α|)))))
; x
(declare-const x (TestOption Int))
-/
#guard_msgs in
#eval format <$> toSMTStringWithDatatypes
  (.app testLoc (.op testLoc (⟨"TestOption..isNone",
      ()⟩) (.some (.arrow (.tcons "TestOption" [.int]) .bool)))
    (.read testLoc (⟨"x", ()⟩) (.some (.tcons "TestOption" [.int]))))
  [optionDatatype]

-- Test 12: isCons tester
/--
info: (declare-datatype TestList (par (|α|) (
  (Nil)
  (Cons (TestList..head |α|) (TestList..tail (TestList |α|))))))
; xs
(declare-const xs (TestList Int))
-/
#guard_msgs in
#eval format <$> toSMTStringWithDatatypes
  (.app testLoc (.op testLoc (⟨"TestList..isCons",
      ()⟩) (.some (.arrow (.tcons "TestList" [.int]) .bool)))
    (.read testLoc (⟨"xs", ()⟩) (.some (.tcons "TestList" [.int]))))
  [listDatatype]

/-! ## Destructor Function Tests -/

-- Test 13: Some value destructor
/--
info: (declare-datatype TestOption (par (|α|) (
  (None)
  (Some (TestOption..val |α|)))))
; x
(declare-const x (TestOption Int))
-/
#guard_msgs in
#eval format <$> toSMTStringWithDatatypes
  (.app testLoc (.op testLoc (⟨"TestOption..val",
      ()⟩) (.some (.arrow (.tcons "TestOption" [.int]) .int)))
    (.read testLoc (⟨"x", ()⟩) (.some (.tcons "TestOption" [.int]))))
  [optionDatatype]

-- Test 14: Cons head destructor
/--
info: (declare-datatype TestList (par (|α|) (
  (Nil)
  (Cons (TestList..head |α|) (TestList..tail (TestList |α|))))))
; xs
(declare-const xs (TestList Int))
-/
#guard_msgs in
#eval format <$> toSMTStringWithDatatypes
  (.app testLoc (.op testLoc (⟨"TestList..head",
      ()⟩) (.some (.arrow (.tcons "TestList" [.int]) .int)))
    (.read testLoc (⟨"xs", ()⟩) (.some (.tcons "TestList" [.int]))))
  [listDatatype]

-- Test 15: Cons tail destructor
/--
info: (declare-datatype TestList (par (|α|) (
  (Nil)
  (Cons (TestList..head |α|) (TestList..tail (TestList |α|))))))
; xs
(declare-const xs (TestList Int))
-/
#guard_msgs in
#eval format <$> toSMTStringWithDatatypes
  (.app testLoc (.op testLoc (⟨"TestList..tail",
      ()⟩) (.some (.arrow (.tcons "TestList" [.int]) (.tcons "TestList" [.int]))))
    (.read testLoc (⟨"xs", ()⟩) (.some (.tcons "TestList" [.int]))))
  [listDatatype]

/-! ## Dependency Order Tests -/

-- Test 16: Diamond dependency pattern
-- Dependencies: Diamond -> Left, Right
--              Left -> Root
--              Right -> Root

/-- Root = RootValue int -/
def rootDatatype : LDatatype Unit :=
  { name := "Root"
    typeArgs := []
    constrs := [
      { name := ⟨"RootValue", ()⟩, args := [(⟨"value", ()⟩, .int)], testerName := "Root..isRootValue" }
    ]
    constrs_ne := by decide }

/-- Left = LeftValue Root -/
def leftDatatype : LDatatype Unit :=
  { name := "Left"
    typeArgs := []
    constrs := [
      { name := ⟨"LeftValue", ()⟩, args := [(⟨"root", ()⟩, .tcons "Root" [])], testerName := "Left..isLeftValue" }
    ]
    constrs_ne := by decide }

/-- Right = RightValue Root -/
def rightDatatype : LDatatype Unit :=
  { name := "Right"
    typeArgs := []
    constrs := [
      { name := ⟨"RightValue", ()⟩, args := [(⟨"root", ()⟩, .tcons "Root" [])], testerName := "Right..isRightValue" }
    ]
    constrs_ne := by decide }

/-- Diamond = DiamondValue Left Right -/
def diamondDatatype : LDatatype Unit :=
  { name := "Diamond"
    typeArgs := []
    constrs := [
      { name := ⟨"DiamondValue", ()⟩, args := [
          (⟨"left", ()⟩, .tcons "Left" []),
          (⟨"right", ()⟩, .tcons "Right" [])
        ], testerName := "Diamond..isDiamondValue" }
    ]
    constrs_ne := by decide }

/--
info: (declare-datatype Root (
  (RootValue (Root..value Int))))
(declare-datatype Right (
  (RightValue (Right..root Root))))
(declare-datatype Left (
  (LeftValue (Left..root Root))))
(declare-datatype Diamond (
  (DiamondValue (Diamond..left Left) (Diamond..right Right))))
; diamondVar
(declare-const diamondVar Diamond)
-/
#guard_msgs in
#eval format <$> toSMTStringWithDatatypes
  (.read testLoc (⟨"diamondVar", ()⟩) (.some (.tcons "Diamond" [])))
  [rootDatatype, rightDatatype, leftDatatype, diamondDatatype]

-- Test 17: Mutually recursive datatypes (RoseTree/Forest)
-- Should emit declare-datatypes with both types together

/-- RoseTree α = Node α (Forest |α|) -/
def roseTreeDatatype : LDatatype Unit :=
  { name := "RoseTree"
    typeArgs := ["α"]
    constrs := [
      { name := ⟨"Node", ()⟩, args := [
          (⟨"node", ()⟩, .ftvar "α"),
          (⟨"children", ()⟩, .tcons "Forest" [.ftvar "α"])
        ], testerName := "RoseTree$isNode" }
    ]
    constrs_ne := by decide }

/-- Forest α = FNil | FCons (RoseTree |α|) (Forest |α|) -/
def forestDatatype : LDatatype Unit :=
  { name := "Forest"
    typeArgs := ["α"]
    constrs := [
      { name := ⟨"FNil", ()⟩, args := [], testerName := "Forest$isFNil" },
      { name := ⟨"FCons", ()⟩, args := [
          (⟨"hd", ()⟩, .tcons "RoseTree" [.ftvar "α"]),
          (⟨"tl", ()⟩, .tcons "Forest" [.ftvar "α"])
        ], testerName := "Forest$isFCons" }
    ]
    constrs_ne := by decide }

/--
info: (declare-datatypes ((RoseTree 1) (Forest 1))
  ((par (|α|) ((Node (RoseTree..node |α|) (RoseTree..children (Forest |α|)))))
  (par (|α|) ((FNil) (FCons (Forest..hd (RoseTree |α|)) (Forest..tl (Forest |α|)))))))
; tree
(declare-const tree (RoseTree Int))
-/
#guard_msgs in
#eval format <$> toSMTStringWithDatatypeBlocks
  (.read testLoc (⟨"tree", ()⟩) (.some (.tcons "RoseTree" [.int])))
  [[roseTreeDatatype, forestDatatype]]

-- Test 19: Mix of mutual and non-mutual datatypes
-- TestOption (non-mutual), then RoseTree/Forest (mutual)
/--
info: (declare-datatype TestOption (par (|α|) (
  (None)
  (Some (TestOption..val |α|)))))
(declare-datatypes ((RoseTree 1) (Forest 1))
  ((par (|α|) ((Node (RoseTree..node |α|) (RoseTree..children (Forest |α|)))))
  (par (|α|) ((FNil) (FCons (Forest..hd (RoseTree |α|)) (Forest..tl (Forest |α|)))))))
; optionTree
(declare-const optionTree (TestOption (RoseTree Int)))
-/
#guard_msgs in
#eval format <$> toSMTStringWithDatatypeBlocks
  (.read testLoc (⟨"optionTree", ()⟩) (.some (.tcons "TestOption" [.tcons "RoseTree" [.int]])))
  [[optionDatatype], [roseTreeDatatype, forestDatatype]]

/-! ## Recursive Function Axiom Tests -/

/-- IntList = Nil | Cons(hd: int, tl: IntList) -/
def intListDatatype : LDatatype Unit :=
  { name := "IntList", typeArgs := [],
    constrs := [
      { name := "Nil", args := [], testerName := "isNil" },
      { name := "Cons",
        args := [("hd", .int), ("tl", .tcons "IntList" [])],
        testerName := "isCons" }
    ], constrs_ne := rfl }

private def intListTy := LMonoTy.tcons "IntList" []

private def listLenBody : Core.CoreExpr :=
  let xs := LExpr.read testLoc ⟨"xs", ()⟩ (.some intListTy)
  let isNil_xs := LExpr.app testLoc (LExpr.op testLoc ⟨"isNil",
      ()⟩ (.some (LMonoTy.arrow intListTy .bool))) xs
  let tl_xs := LExpr.app testLoc (LExpr.op testLoc ⟨"IntList..tl",
      ()⟩ (.some (LMonoTy.arrow intListTy intListTy))) xs
  let listLen_tl := LExpr.app testLoc (LExpr.op testLoc ⟨"listLen",
      ()⟩ (.some (LMonoTy.arrow intListTy .int))) tl_xs
  let one_plus := LExpr.app testLoc (LExpr.app testLoc (LExpr.op testLoc ⟨"Int.Add",
      ()⟩ (.some (LMonoTy.arrow .int
      (LMonoTy.arrow .int .int)))) (LExpr.intConst testLoc 1)) listLen_tl
  LExpr.ite testLoc isNil_xs (LExpr.intConst testLoc 0) one_plus

private def listLenFunc : Lambda.LFunc CoreLParams :=
  { name := "listLen",
    isRecursive := true,
    inputs := [("xs", intListTy)],
    output := .int,
    body := some listLenBody,
    attr := #[.inlineIfConstr 0] }

/-- Encode an expression in an environment with the given datatypes and recursive function. -/
def toSMTStringWithRecFunc (e : Core.CoreExpr) (blocks : List (List (LDatatype Unit)))
    (func : Lambda.LFunc CoreLParams) : IO String := do
  match Env.init.addDatatypes blocks with
  | .error msg => return s!"Error creating environment: {msg}"
  | .ok baseEnv =>
    match baseEnv.addFactoryFunc func with
    | .error msg => return s!"Error adding function: {msg}"
    | .ok envWithFunc =>
      -- Recursive `@[cases]` axioms are pre-computed by `Core.generateRecursiveAxioms`
      -- (a step of obligation-program construction) rather than on the fly inside
      -- the encoder. Axiom generation needs the function registered so the partial
      -- evaluator can inline it; the resulting axioms travel in `func.axioms`. We
      -- then register the axiom-carrying function in a fresh env, mirroring how the
      -- pipeline rebuilds the env from the obligation program's function decls.
      match Core.generateRecursiveAxioms envWithFunc.datatypes
        envWithFunc.exprEnv.config.factory envWithFunc.exprEval func with
      | .error msg => return s!"Error generating recursive axioms: {msg}"
      | .ok funcWithAxioms =>
      match baseEnv.addFactoryFunc funcWithAxioms with
      | .error msg => return s!"Error adding function: {msg}"
      | .ok env =>
      let ctx := SMT.Context.default.withTypeFactory env.datatypes
      let factory := env.factory
      match (do
          let (smt, ctx, pending) ← toSMTTerm factory [] e ctx {}
          -- Resolve and commit deferred function definitions/axioms (`toSMTOp`
          -- schedules them rather than encoding inline).
          let ctx ← Core.processPendingFnDefs factory ctx pending
          .ok (smt, ctx)) with
      | .error err => return err.pretty
      | .ok (smt, ctx) =>
        let b ← IO.mkRef { : IO.FS.Stream.Buffer }
        let solver ← Strata.SMT.Solver.bufferWriter b
        let action : Strata.SMT.SolverEncodingM Unit := do
          ctx.emitDatatypes
          let (_, estate) ← ctx.ufs.toArray.mapM (Strata.SMT.Encoder.encodeUF ·) |>.run Strata.SMT.EncoderState.init
          let (axmIds, estate) ← ctx.axms.toArray.mapM (Strata.SMT.Encoder.encodeTerm ·) |>.run estate
          for id in axmIds do
            Strata.SMT.Solver.assert id
          let _ ← (Strata.SMT.Encoder.encodeTerm smt).run estate
        try
          let _ ← runSolverEncoding solver action
          let contents ← b.get
          if h: contents.data.IsValidUTF8 then
            return String.fromUTF8 contents.data h
          else
            return "Invalid UTF-8 in output"
        catch e =>
          return s!"Error: {e}"

-- Test: listLen(Nil) — should show datatype, UF declaration, axioms, and the encoded call
/--
info: (declare-datatype IntList (
  (Nil)
  (Cons (IntList..hd Int) (IntList..tl IntList))))
; listLen
(declare-fun listLen (IntList) Int)
(assert (= (listLen (as Nil IntList)) 0))
(assert (forall (($__bv0 Int) ($__bv1 IntList)) (! (= (listLen ((as Cons IntList) $__bv0 $__bv1)) (+ 1 (listLen $__bv1))) :pattern ((listLen ((as Cons IntList) $__bv0 $__bv1))))))
-/
#guard_msgs in
#eval format <$> toSMTStringWithRecFunc
  (.app testLoc (.op testLoc "listLen" (.some (LMonoTy.arrow intListTy .int)))
    (.op testLoc "Nil" (.some intListTy)))
  [[intListDatatype]]
  listLenFunc

/-- Container = MkContainer (data: Map int int) -/
def containerWithMapDatatype : LDatatype Unit :=
  { name := "Container"
    typeArgs := []
    constrs := [
      { name := ⟨"MkContainer", ()⟩,
        args := [(⟨"data", ()⟩, .tcons "Map" [.int, .int])],
        testerName := "Container..isMkContainer" }
    ]
    constrs_ne := by decide }

-- Test: ADT constructor field with Map type should emit Array when useArrayTheory=true
/--
info: (declare-datatype Container (
  (MkContainer (Container..data (Array Int Int)))))
; c
(declare-const c Container)
-/
#guard_msgs in
#eval format <$> toSMTStringWithDatatypes
  (.read testLoc (⟨"c", ()⟩) (.some (.tcons "Container" [])))
  [containerWithMapDatatype] true

-- Test: Same datatype without useArrayTheory should keep Map
/--
info: (declare-datatype Container (
  (MkContainer (Container..data (Map Int Int)))))
; c
(declare-const c Container)
-/
#guard_msgs in
#eval format <$> toSMTStringWithDatatypes
  (.read testLoc (⟨"c", ()⟩) (.some (.tcons "Container" [])))
  [containerWithMapDatatype]

-- Test: ADT testers with Map type should emit Array when useArrayTheory=true
/--
info: (declare-datatype Container (
  (MkContainer (Container..data (Array Int Int)))))
; xs
(declare-const xs Container)
-/
#guard_msgs in
#eval format <$> toSMTStringWithDatatypes
  (.app testLoc (.op testLoc (⟨"Container..isMkContainer",
      ()⟩) (.some (.arrow (.tcons "Container" []) .bool)))
    (.read testLoc (⟨"xs", ()⟩) (.some (.tcons "Container" []))))
  [containerWithMapDatatype] true

-- Test: ADT destructors with Map type should emit Array when useArrayTheory=true
/--
info: (declare-datatype Container (
  (MkContainer (Container..data (Array Int Int)))))
; xs
(declare-const xs Container)
-/
#guard_msgs in
#eval format <$> toSMTStringWithDatatypes
  (.app testLoc (.op testLoc (⟨"Container..data",
      ()⟩) (.some (.arrow (.tcons "Container" []) (.tcons "Map" [.int, .int]))))
    (.read testLoc (⟨"xs", ()⟩) (.some (.tcons "Container" []))))
  [containerWithMapDatatype] true


/-! ## The datatypes handed to the denotation

`SMT.Context.denotedDatatypes` lists the datatypes a query uses for
`Strata.SMT.denoteQuery`: name, constructors, selector symbols and field sorts. -/

/-- IntBox = Box(v : int) -/
def intBoxDatatype : LDatatype Unit :=
  { name := "IntBox"
    typeArgs := []
    constrs := [
      { name := ⟨"Box", ()⟩, args := [(⟨"v", ()⟩, .int)], testerName := "IntBox..isBox" }
    ]
    constrs_ne := by decide }

/-- The denoted datatypes of a context that knows `known` and has used `used`, shown as
    names with constructors and fields. -/
def denotedOf (known used : List (LDatatype Unit)) :
    Except String (Option (List (String × List (String × List (String × Strata.SMT.TermType))))) :=
  match Env.init.addDatatypes (known.map ([·])) with
  | .error msg => .error s!"{msg}"
  | .ok env =>
    let ctx := used.foldl (·.addDatatype ·) (SMT.Context.default.withTypeFactory env.datatypes)
    .ok (ctx.denotedDatatypes.map (·.map fun (d, cs) => (d, cs.map fun c => (c.name, c.args))))

-- A used monomorphic datatype is listed, with its selector symbol and field sort.
/--
info: Except.ok (some [("IntBox", [("Box", [("IntBox..v", Strata.SMT.TermType.prim (Strata.SMT.TermPrimType.int))])])])
-/
#guard_msgs in
#eval denotedOf [intBoxDatatype, optionDatatype] [intBoxDatatype]

-- A datatype the query does not use is not listed.
/-- info: Except.ok (some []) -/
#guard_msgs in
#eval denotedOf [intBoxDatatype, optionDatatype] []

-- A used parametric datatype has no denotation: the list is refused.
/-- info: Except.ok none -/
#guard_msgs in
#eval denotedOf [intBoxDatatype, optionDatatype] [intBoxDatatype, optionDatatype]

/-- List = Nil | Cons(hd : int, tl : List): a name the solvers already define. -/
def builtinNameDatatype : LDatatype Unit :=
  { name := "List"
    typeArgs := []
    constrs := [
      { name := ⟨"Nil", ()⟩, args := [], testerName := "List..isNil" },
      { name := ⟨"Cons", ()⟩, args := [(⟨"hd", ()⟩, .int), (⟨"tl", ()⟩, .tcons "List" [])],
        testerName := "List..isCons" }
    ]
    constrs_ne := by decide }

-- A datatype is listed under the sort name its terms have: the solvers define `List`, so the
-- sort is `$__Strata_List`, in the field `tl` and as the name of the datatype.
/--
info: Except.ok (some [("$__Strata_List",
   [("Nil", []),
    ("Cons",
     [("List..hd", Strata.SMT.TermType.prim (Strata.SMT.TermPrimType.int)),
      ("List..tl", Strata.SMT.TermType.constr "$__Strata_List" [])])])])
-/
#guard_msgs in
#eval denotedOf [builtinNameDatatype] [builtinNameDatatype]

end DatatypeTests

end Core

end
