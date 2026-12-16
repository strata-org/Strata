/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
meta import Strata.Transform.MonomorphizeFunctions
meta import StrataTest.Languages.SMT.EncodingTestUtils
import StrataDDM.Integration.Lean.HashCommands

/-! # Map and set operations marked as SMT-LIB array operations

`select`, `update`, `Set.contains`, `Set.insert` and `Set.remove` carry the mark
`FuncAttr.smtArrayOp`, which says which SMT-LIB array operation each one is. Under the array
theory the SMT encoder sends a marked function to `select` or `store` by that mark alone, and
otherwise declares it with its axioms. These tests pin which functions are marked, the terms
the encoder emits for each, that monomorphized copies and inlined bodies keep the mark, that
the mark changes nothing in evaluation, and that only Core's factory can mark a function.
-/

meta section
namespace Core.SMTArrayOpMarkTest

open Lambda
open Strata.SMT.TestUtils

private def toCore (p : StrataDDM.Program) : Core.Program :=
  (Strata.TransM.run Inhabited.default (Strata.translateProgram p)).fst

/-- Verify `p` with `options` and the caller's functions `moreFns`, keeping the SMT queries: each
    obligation's label and outcome, and the text of all queries, concatenated; or the error the
    verifier reports. -/
private def verifyWithQueries (p : Core.Program) (options : Core.VerifyOptions)
    (moreFns : Lambda.Factory Core.CoreLParams := Lambda.Factory.default) :
    IO (Except String (List (String × String) × String)) :=
  IO.FS.withTempDir fun dir => do
    let options := { options with vcDirectory := some dir }
    match ← (Core.verifyPipeline p dir options (moreFns := moreFns)).toBaseIO with
    | .error e => return .error (toString e)
    | .ok rs =>
      let mut queries := ""
      for f in ← dir.readDir do
        queries := queries ++ (← IO.FS.readFile f.path)
      return .ok (rs.toList.map fun r => (r.obligation.label, r.formatOutcome), queries)

/-- Whether `t` occurs in `s`. -/
private def mentions (s t : String) : Bool := (s.splitOn t).length > 1

/-! ## The marked functions -/

/-- The functions of Core's factory with the mark, and the operation each one is. -/
private def markedFunctions : List (String × String) :=
  Core.Factory.toArray.toList.filterMap fun f =>
    (Strata.DL.Util.FuncAttr.findSmtArrayOp f.attr).map fun op =>
      (f.name.name, toString (repr op))

/--
info: [("select", "Strata.DL.Util.SmtArrayOp.select"),
 ("update", "Strata.DL.Util.SmtArrayOp.store"),
 ("Set.contains", "Strata.DL.Util.SmtArrayOp.select"),
 ("Set.insert", "Strata.DL.Util.SmtArrayOp.storeBool true"),
 ("Set.remove", "Strata.DL.Util.SmtArrayOp.storeBool false")]
-/
#guard_msgs in
#eval IO.println (repr markedFunctions)

/-! ## The terms the encoder emits

Under the array theory, `Set.contains` is `select`, `Set.insert` is `store` of `true` and
`Set.remove` is `store` of `false`. With the default encoding, they are declared functions. -/

private abbrev testLoc : ExprSourceLoc := ExprSourceLoc.synthesized "test"

private def setIntTy : LMonoTy := Core.setTy .int

/-- `op(s, x)` for a set operation `op` of type `Set int → int → ty`. -/
private def setOpApp (op : String) (ty : LMonoTy) : LExpr Core.CoreLParams.mono :=
  .app testLoc (.app testLoc (.op testLoc ⟨op, ()⟩ (.some (.arrow setIntTy (.arrow .int ty))))
    (.fvar testLoc ⟨"s", ()⟩ (.some setIntTy)))
    (.fvar testLoc ⟨"x", ()⟩ (.some .int))

/-- `Set.contains(op(s, x), x)`. -/
private def containsAfter (op : String) : LExpr Core.CoreLParams.mono :=
  .app testLoc (.app testLoc
    (.op testLoc ⟨"Set.contains", ()⟩ (.some (.arrow setIntTy (.arrow .int .bool))))
    (setOpApp op setIntTy))
    (.fvar testLoc ⟨"x", ()⟩ (.some .int))

private def arrayCtx : Core.SMT.Context := { Core.SMT.Context.default with useArrayTheory := true }

/--
info: "; s\n(declare-const s (Array Int Bool))\n; x\n(declare-const x Int)\n(assert (select s x))\n"
-/
#guard_msgs in
#eval toSMTCommandsWithAssert (setOpApp "Set.contains" .bool) (ctx := arrayCtx)
  (factory := Core.Factory)

/--
info: "; s\n(declare-const s (Array Int Bool))\n; x\n(declare-const x Int)\n(assert (select (store s x true) x))\n"
-/
#guard_msgs in
#eval toSMTCommandsWithAssert (containsAfter "Set.insert") (ctx := arrayCtx)
  (factory := Core.Factory)

/--
info: "; s\n(declare-const s (Array Int Bool))\n; x\n(declare-const x Int)\n(assert (select (store s x false) x))\n"
-/
#guard_msgs in
#eval toSMTCommandsWithAssert (containsAfter "Set.remove") (ctx := arrayCtx)
  (factory := Core.Factory)

/-- The mark, not the name, decides: a function named `Set.insert` that is not marked (here,
    Core's `Set.insert` with its mark removed) is declared, even under the array theory. -/
private def unmarkedFactory : @Lambda.Factory Core.CoreLParams :=
  Lambda.Factory.ofArray (Core.Factory.toArray.map fun f =>
    { f with attr := Strata.DL.Util.FuncAttr.withoutFactoryMarks f.attr })

/-- Whether the encoding of `e` with `factory` under the array theory declares `name`. -/
private def declares (factory : @Lambda.Factory Core.CoreLParams) (e : LExpr Core.CoreLParams.mono)
    (name : String) : IO Bool := do
  let out ← toSMTCommandsWithAssert e (ctx := arrayCtx) (factory := factory)
  return mentions out s!"(declare-fun {name} "

/-- info: (false, true) -/
#guard_msgs in
#eval do
  IO.println ((← declares Core.Factory (containsAfter "Set.insert") "Set.insert"),
    (← declares unmarkedFactory (containsAfter "Set.insert") "Set.insert"))

/-! ## The mark changes nothing in evaluation

Core's evaluator reads no `smtArrayOp` mark, so an expression evaluates the same with the
factory as with the factory without the marks. -/

/-- `e` evaluated with `factory`. -/
private def evalWith (factory : @Lambda.Factory Core.CoreLParams)
    (e : LExpr Core.CoreLParams.mono) : String :=
  toString (Std.format (LExpr.eval 100 factory default e).1)

/-- `m[1 := 5][1]` on a map literal, and `Set.contains(Set.remove(Set.insert(s, x), x), x)`. -/
private def evalSamples : List (LExpr Core.CoreLParams.mono) :=
  let mapTy := Core.mapTy .int .int
  let lit : LExpr Core.CoreLParams.mono :=
    .const testLoc (.mapConst .int .int (.intConst 0) #[(.intConst 2, .intConst 3)])
  let upd : LExpr Core.CoreLParams.mono :=
    .app testLoc (.app testLoc (.app testLoc
      (.op testLoc ⟨"update", ()⟩ (.some (.arrow mapTy (.arrow .int (.arrow .int mapTy))))) lit)
      (.intConst testLoc 1)) (.intConst testLoc 5)
  let sel : LExpr Core.CoreLParams.mono :=
    .app testLoc (.app testLoc
      (.op testLoc ⟨"select", ()⟩ (.some (.arrow mapTy (.arrow .int .int)))) upd)
      (.intConst testLoc 1)
  let ins := setOpApp "Set.insert" setIntTy
  let rem : LExpr Core.CoreLParams.mono :=
    .app testLoc (.app testLoc
      (.op testLoc ⟨"Set.remove", ()⟩ (.some (.arrow setIntTy (.arrow .int setIntTy)))) ins)
      (.fvar testLoc ⟨"x", ()⟩ (.some .int))
  let mem : LExpr Core.CoreLParams.mono :=
    .app testLoc (.app testLoc
      (.op testLoc ⟨"Set.contains", ()⟩ (.some (.arrow setIntTy (.arrow .int .bool)))) rem)
      (.fvar testLoc ⟨"x", ()⟩ (.some .int))
  [sel, mem]

/-- info: [5, Set.contains(Set.remove(Set.insert(s, x), x), x)] -/
#guard_msgs in
#eval IO.println (evalSamples.map (evalWith Core.Factory))

#guard evalSamples.map (evalWith Core.Factory) == evalSamples.map (evalWith unmarkedFactory)

/-! ## Whole programs, copies and inlining

With the array theory, the obligations reach SMT-LIB's `select` and `store`, and no map or set
operation is declared. This holds after monomorphization, which runs in every default order
and whose copies of the marked functions keep the mark, and for an operation in a function the
pipeline inlines. With the default encoding, the operations are declared functions with their
axioms. -/

/-- A map updated and read under an uninterpreted function, where no rewrite removes either
    operation, and a set member after an insertion and a removal, at two element types, so
    that monomorphization makes copies of each set operation at both. -/
private def mapSetPgm :=
#strata
program Core;
function f(m : Map int int) : int;
procedure P(m : Map int int, s : Set int, t : Set bool, k : int, x : int,
            out b : bool, out c : bool, out d : bool)
spec {
  requires [given]: f(m[k := 1]) == m[k];
  ensures [storeAndSelect]: int.add(f(m[k := 1]), 1) == int.add(m[k], 1);
  ensures [inserted]: b;
  ensures [removed]: !c;
  ensures [insertedBool]: d;
}
{
  b := Set.contains(Set.insert(s, x), x);
  c := Set.contains(Set.remove(s, x), x);
  d := Set.contains(Set.insert(t, true), true);
};
#end

/-- An `update` in the body of a function the pipeline inlines. -/
private def inlinedUpdatePgm :=
#strata
program Core;
function f(m : Map int int) : int;
inline function setOne(m : Map int int, k : int) : Map int int { m[k := 1] }
procedure P(m : Map int int, k : int)
spec {
  requires [given]: f(setOne(m, k)) == m[k];
  ensures [inlinedStore]: int.add(f(setOne(m, k)), 1) == int.add(m[k], 1);
}
{ };
#end

/-- Verify `p` with `options`, keeping the SMT queries, then print each verdict, which map and
    set operations the queries declare, and whether they use `select` and `store`. -/
private def runQueries (p : Core.Program) (options : Core.VerifyOptions)
    (moreFns : Lambda.Factory Core.CoreLParams := Lambda.Factory.default) : IO Unit := do
  match ← verifyWithQueries p options moreFns with
  | .error e => IO.println s!"verify error: {e}"
  | .ok (rs, queries) =>
    for (label, outcome) in rs do IO.println s!"{label}: {outcome}"
    let has := mentions queries
    let declared := ["select", "update", "Set.contains", "Set.insert", "Set.remove"].filter
      fun n => has s!"(declare-fun {n} " || has s!"(declare-fun |{n}| " || has s!"#{n}#"
    IO.println s!"declares: {declared}, uses select: {has "(select "}, \
      uses store: {has "(store "}"

private def arrayTheory : Core.VerifyOptions :=
  { Core.VerifyOptions.quiet with useArrayTheory := true }

/--
info: storeAndSelect: ✅ pass
inserted: ✅ pass
removed: ✅ pass
insertedBool: ✅ pass
declares: [], uses select: true, uses store: true
-/
#guard_msgs in
#eval runQueries (toCore mapSetPgm) arrayTheory

/--
info: storeAndSelect: ✅ pass
inserted: ✅ pass
removed: ✅ pass
insertedBool: ✅ pass
declares: [select, update, Set.contains, Set.insert, Set.remove], uses select: false, uses store: false
-/
#guard_msgs in
#eval runQueries (toCore mapSetPgm) .quiet

/--
info: inlinedStore: ✅ pass
declares: [], uses select: true, uses store: true
-/
#guard_msgs in
#eval runQueries (toCore inlinedUpdatePgm) arrayTheory

/-- The copies monomorphization makes of the marked functions for `mapSetPgm`, with their marks,
    sorted by name. -/
private def copyMarks : List (String × String) :=
  let p := toCore mapSetPgm
  match Core.typeCheck .quiet p with
  | .error _ => []
  | .ok tc =>
    let seed := { Core.Transform.CoreTransformState.emp with factory := Core.Factory }
    let (_, st) := Core.Transform.runWith tc Core.MonomorphizeFunctions.run seed
    let copies := st.factory.toArray.toList.filterMap fun f =>
      (Strata.DL.Util.FuncAttr.findMonoCopyOf f.attr).bind fun _ =>
        (Strata.DL.Util.FuncAttr.findSmtArrayOp f.attr).map fun op =>
          (f.name.name, toString (repr op))
    copies.mergeSort (·.1 ≤ ·.1)

/--
info: [("$__mono#Set.contains#bool", "Strata.DL.Util.SmtArrayOp.select"),
 ("$__mono#Set.contains#int", "Strata.DL.Util.SmtArrayOp.select"),
 ("$__mono#Set.insert#bool", "Strata.DL.Util.SmtArrayOp.storeBool true"),
 ("$__mono#Set.insert#int", "Strata.DL.Util.SmtArrayOp.storeBool true"),
 ("$__mono#Set.remove#int", "Strata.DL.Util.SmtArrayOp.storeBool false"),
 ("$__mono#select#int#int", "Strata.DL.Util.SmtArrayOp.select"),
 ("$__mono#update#int#int", "Strata.DL.Util.SmtArrayOp.store")]
-/
#guard_msgs in
#eval IO.println (repr copyMarks)

/-! ## Only Core's factory marks a function

A function a program declares with the mark (possible only through the API) has it dropped,
so it is encoded from its own definition: here constantly `7`, so `f(m, k) == 7` holds, whereas
read as `select` it would not. -/

private def userMarkedPgm :=
#strata
program Core;
function f(m : Map int int, k : int) : int { 7 }
procedure P(m : Map int int, k : int, out r : int)
spec { ensures [ownDefinition]: r == 7; }
{ r := f(m, k); };
#end

/-- `p` with the mark `smtArrayOp select` on each function it declares. -/
private def markFunctions (p : Core.Program) : Core.Program :=
  { decls := p.decls.map fun
      | .func f md => .func { f with attr := #[.smtArrayOp .select] } md
      | d => d }

/--
info: ownDefinition: ✅ pass
declares: [], uses select: false, uses store: false
-/
#guard_msgs in
#eval runQueries (markFunctions (toCore userMarkedPgm)) arrayTheory

/-- The same function, supplied by the caller of `Core.verifyPipeline` (its `moreFns`) with the
    mark instead of declared by the program: `verifyPipeline` drops the mark, so it is still
    encoded from its own definition. -/
private def callerMarked : Core.Program × Lambda.Factory Core.CoreLParams :=
  let p := toCore userMarkedPgm
  let fs := p.decls.filterMap fun
    | .func f _ => some ({ toFunc := { f with attr := #[.smtArrayOp .select] } } :
        Lambda.LFunc Core.CoreLParams)
    | _ => none
  ({ decls := p.decls.filter fun | .func _ _ => false | _ => true },
   Lambda.Factory.ofArray fs.toArray)

/--
info: ownDefinition: ✅ pass
declares: [], uses select: false, uses store: false
-/
#guard_msgs in
#eval runQueries callerMarked.1 arrayTheory callerMarked.2

end Core.SMTArrayOpMarkTest
end
