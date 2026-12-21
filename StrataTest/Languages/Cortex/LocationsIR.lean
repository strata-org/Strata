/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import StrataTest.Languages.Cortex.HandBuilt

/-!
# Cortex expressions that read and write locations, on the IR

The tests of `Locations` run Laurel programs end to end, among them a contract and a quantified
expression that read a field, on the route over the heap API. These build the Cortex program
directly, for the lowering of `HeapExplicit` of such a contract and quantifier, and for an
operator in the receiver of a field read.

Cortex expressions are `LExpr` over `Cortex.Location`. An expression that reads only variables
is a Core expression, and a command that writes only variables is a Core command. The
others have no Core form: the translation to Core refuses them, and the interpreter has no
value for them. Their erasure reads the heap through the heap API of the Cortex semantics.
-/

meta section

namespace Cortex.LocationsIRTest

open Imperative Lambda Cortex.HandBuilt Cortex.Sem

def balance : FieldRef := ⟨"Account", "balance"⟩

/-- The class `Account` with its field `balance : int`. -/
def accountDecl : CompositeDecl :=
  { name := "Account", extending := [], fields := [{ name := "balance", ty := .forAll [] .int }] }

/-- A program with the class `Account`. -/
def accounts : UnorderedProgram := { composites := [accountDecl], procedures := [] }

/-- `x.balance >= 0` for the bound variable `x`. -/
def balanceNonNeg : LocExpr :=
  mkCall "Int.Ge" [.read Core.coreLoc (.field (.bvar Core.coreLoc 0) balance) none, intLit 0]

/-- `forall (Account x) -> x.balance >= 0`. -/
def allNonNegative : LocExpr :=
  .quant Core.coreLoc .all "x" (some (.tcons "Account" [])) (.const Core.coreLoc (.boolConst true))
    balanceNonNeg

/-- `a[i]` for the array variable `a` and the index variable `i`. -/
def elemRead : LocExpr :=
  .read Core.coreLoc (.elem (mkFvar "a") (mkFvar "i")) none

/-- A read of the field of the object `o`. -/
def fieldRead : LocExpr :=
  .read Core.coreLoc (.field (mkFvar "o") balance) none

#guard (LocExpr.toCore? allNonNegative).isNone
#guard (LocExpr.toCore? (mkCall "Int.Ge" [mkFvar "x", intLit 0])).isSome
#guard LocExpr.fvs allNonNegative == []
#guard [heapIdent, ⟨"a", ()⟩, ⟨"i", ()⟩].all (LocExpr.hfvs elemRead).contains
#guard LocExpr.hfvs allNonNegative == [heapIdent]
#guard (Location.field (mkFvar "o") balance).locFvars == [⟨"o", ()⟩]
#guard (Location.field (mkFvar "o") balance).identOf == heapIdent
#guard (Location.field (mkFvar "o") balance).toIdent?.isNone
#guard (Location.var ⟨"x", ()⟩).toIdent? == some ⟨"x", ()⟩
#guard LocExpr.lower accounts fieldRead ==
  readT .int (apiVar heapIdent.name) (apiVar "o") (fieldConst balance .int)
#guard (LExpr.freeVars (LocExpr.lower accounts allNonNegative)).map (·.1) == [heapIdent]
#guard LocExpr.lower accounts elemRead ==
  unsupportedRead Core.coreLoc (.app Core.coreLoc (apiVar "a") (apiVar "i"))

/-- A write of a field of the object `o`. -/
def fieldWrite : IRCmd :=
  .cmd (.set (.field (mkFvar "o") balance) (.det (intLit 5)) .empty)

/--
info: error: a field or element write reached the translation to Core
-/
#guard_msgs in
#eval match Cmd.toCore (match fieldWrite with | .cmd c => c | _ => .assert "" (intLit 0) .empty) with
  | .ok _ => IO.println "translated"
  | .error e => IO.println s!"error: {e}"

/-- A field write is not translated to Core. -/
def writeProgram : UnorderedProgram :=
  mkProg "main" [("o", .tcons "Account" [])] [] "E" [("E", blk [fieldWrite] fin)]

/--
info: translation error: a field or element write reached the translation to Core
-/
#guard_msgs in
#eval report writeProgram

def heapEnv : CortexEnv := fun x =>
  if x.name = "$heap" then some (.read Core.coreLoc (.var ⟨"h0", ()⟩) none)
  else if x.name = "o" then some (.const Core.coreLoc (.intConst 3))
  else none

def noHeapEnv : CortexEnv := fun _ => none

def fieldOfO : LocExpr :=
  .read Core.coreLoc (Location.field (.read Core.coreLoc (Location.var ⟨"o", ()⟩) none) balance) none

def fieldOfThree : LocExpr :=
  .read Core.coreLoc (Location.field (.const Core.coreLoc (.intConst 3)) balance) none

#guard
  (LExpr.eval (TBase := Core.CoreLParams) 20 FactoryG.default heapEnv fieldOfO).fst ==
  LocExpr.heapRead Core.coreLoc (.read Core.coreLoc (Location.var ⟨"h0", ()⟩) none)
    (.const Core.coreLoc (.intConst 3)) balance

#guard
  (LExpr.eval (TBase := Core.CoreLParams) 20 FactoryG.default noHeapEnv fieldOfThree).fst ==
  fieldOfThree

/-- A program whose body asserts `forall (Account x) -> x.balance >= 0`. -/
def forallProgram : UnorderedProgram :=
  { mkProg "main" [] [] "E" [("E", blk [.cmd (.assert "inv" allNonNegative .empty)] fin)] with
    composites := [accountDecl] }

/-- Whether `HeapExplicit` accepts `forallProgram` and its lowering reads the heap in the
assertion, under the quantifier. -/
def forallLowered : Bool :=
  (HeapExplicit.run forallProgram).isOk &&
    match HeapExplicit.pass.run (.unordered forallProgram) with
    | .ok (.unordered p) => p.procedures.any fun pr => pr.body.any fun b =>
        b.cfg.blocks.any fun (_, blk) => blk.cmds.any fun
          | .cmd (.assert _ e _) => (LocExpr.hfvs e).contains heapIdent
          | _ => false
    | _ => false

#guard forallLowered

/-- Whether the lowering of `forallProgram` guards the quantified object to the allocated ones:
the lowered assertion names `Heap.allocated`. -/
def forallGuarded : Bool :=
  match HeapExplicit.pass.run (.unordered forallProgram) with
  | .ok (.unordered p) => p.procedures.any fun pr => pr.body.any fun b =>
      b.cfg.blocks.any fun (_, blk) => blk.cmds.any fun
        | .cmd (.assert _ e _) =>
          (Lambda.LExpr.getOps (T := Core.CoreLParams.mono) e).any (·.name == "Heap.allocated")
        | _ => false
  | _ => false

#guard forallGuarded

/-- `o.balance >= 0` for the input `o`. -/
def oNonNeg : LocExpr := mkCall "Int.Ge" [fieldRead, intLit 0]

/-- A procedure whose precondition and postcondition read the field `balance` of its input. -/
def contractProgram : UnorderedProgram :=
  let base := mkProg "main" [("o", .tcons "Account" [])] [] "E" [("E", blk [] fin)]
  { base with
    composites := [accountDecl]
    procedures := base.procedures.map fun p =>
      { p with requires := [{ cond := oNonNeg }], ensures := [{ label := "post", cond := oNonNeg }] } }

/-- Whether `HeapExplicit` accepts `contractProgram` and its lowered contract reads the heap. -/
def contractLowered : Bool :=
  (HeapExplicit.run contractProgram).isOk &&
    match HeapExplicit.pass.run (.unordered contractProgram) with
    | .ok (.unordered p) => p.procedures.any fun pr =>
        pr.requires.any (fun c => (LocExpr.fvs c.cond).contains heapIdent) &&
        pr.ensures.any (fun c => (LocExpr.fvs c.cond).contains heapIdent)
    | _ => false

#guard contractLowered

/-- The class `Box` with its field `v : int`. -/
def boxDecl : CompositeDecl :=
  { name := "Box", extending := [], fields := [{ name := "v", ty := .forAll [] .int }] }

/-- A function `mkObj : int -> Box`. -/
def mkObjFn : LFunc Core.CoreLParams :=
  { name := ⟨"mkObj", ()⟩, inputs := [(⟨"n", ()⟩, .int)], output := .tcons "Box" [] }

/-- The field `v` of the object `mkObj 0`: the operator `mkObj` only in a receiver. -/
def mkObjReceiver : LocExpr :=
  .read Core.coreLoc (.field (mkCall "mkObj" [intLit 0]) ⟨"Box", "v"⟩) none

/-- `x := (mkObj 0).v`. -/
def viaReceiver : UnorderedProgram :=
  { mkProg "main" [] [] "E"
      [("E", blk [initI "x" 0, .cmd (.set (.var (idn "x")) (.det mkObjReceiver) .empty)] fin)] with
    composites := [boxDecl], functions := [mkObjFn] }

/-- `assert mkObj 0 == mkObj 0`: the same operator in an assertion. -/
def viaAssert : UnorderedProgram :=
  { mkProg "main" [] [] "E"
      [("E", blk [.cmd (.assert "a" (.eq Core.coreLoc (mkCall "mkObj" [intLit 0])
        (mkCall "mkObj" [intLit 0])) .empty)] fin)] with
    composites := [boxDecl], functions := [mkObjFn] }

/-- The tag constructor `Box$TypeTag` as the receiver of a field read. -/
def tagReceiver : UnorderedProgram :=
  { mkProg "main" [] [] "E"
      [("E", blk [initI "x" 0, .cmd (.set (.var (idn "x")) (.det
        (.read Core.coreLoc (.field (.op Core.coreLoc ⟨"Box$TypeTag", ()⟩ none) ⟨"Box", "v"⟩) none))
        .empty)] fin)] with
    composites := [boxDecl] }

/-- `Box$TypeTag` in an assertion. -/
def tagAssert : UnorderedProgram :=
  { mkProg "main" [] [] "E"
      [("E", blk [.cmd (.assert "a" (.eq Core.coreLoc (.op Core.coreLoc ⟨"Box$TypeTag", ()⟩ none)
        (.op Core.coreLoc ⟨"Box$TypeTag", ()⟩ none)) .empty)] fin)] with
    composites := [boxDecl] }

#guard (ProgramNames.usedOps viaReceiver).contains "mkObj"
#guard (ProgramNames.usedOps viaAssert).contains "mkObj"
#guard (ProgramNames.usedOps tagReceiver).contains "Box$TypeTag"
#guard match Interp.refuseRefFunctions viaReceiver with | .error _ => true | .ok _ => false
#guard match Interp.refuseRefFunctions viaAssert with | .error _ => true | .ok _ => false
#guard match LowerCompositesRef.refuseInternalNames tagReceiver with | .error _ => true | .ok _ => false
#guard match LowerCompositesRef.refuseInternalNames tagAssert with | .error _ => true | .ok _ => false
#guard match Interp.prepare viaReceiver with | .error _ => true | .ok _ => false

end Cortex.LocationsIRTest

end
