/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.DL.Lambda.RecursiveAxioms
meta import Strata.DL.Lambda
meta import Strata.DL.Lambda.IntBoolFactory

/-!
## Tests for genRecursiveAxioms
-/

meta section
namespace Lambda

open Std (ToFormat Format format)
open LExpr LTy.Syntax LExpr.SyntaxMono

private abbrev TP : LExprParams := ⟨Unit, Unit⟩

private instance : Coe String TP.Identifier where
  coe s := Identifier.mk s ()

private def intListTy : LDatatype Unit :=
  { name := "IntList", typeArgs := [],
    constrs := [
      { name := "Nil", args := [], testerName := "isNil" },
      { name := "Cons",
        args := [("hd", .int), ("tl", .tcons "IntList" [])],
        testerName := "isCons" }
    ], constrs_ne := rfl }

private def listLenBody : LExpr TP.mono :=
  let intListTy := LMonoTy.tcons "IntList" []
  let xs : LExpr TP.mono := LExpr.fvar () ("xs" : TP.Identifier) (.some intListTy)
  let isNil_xs := LExpr.app () (LExpr.op () ("isNil" : TP.Identifier) (.some (LMonoTy.arrow intListTy .bool))) xs
  let tl_xs := LExpr.app () (LExpr.op () ("IntList..tl" : TP.Identifier) (.some (LMonoTy.arrow intListTy intListTy))) xs
  let listLen_tl := LExpr.app () (LExpr.op () ("listLen" : TP.Identifier) (.some (LMonoTy.arrow intListTy .int))) tl_xs
  let one_plus := LExpr.app () (LExpr.app () (LExpr.op () ("Int.Add" : TP.Identifier) (.some (LMonoTy.arrow .int (LMonoTy.arrow .int .int)))) (LExpr.intConst () 1)) listLen_tl
  LExpr.ite () isNil_xs (LExpr.intConst () 0) one_plus

private def listLenFunc : LFunc TP :=
  { name := "listLen",
    isRecursive := true,
    inputs := [("xs", .tcons "IntList" [])],
    output := mty[int],
    body := some listLenBody,
    attr := #[.inlineIfConstr 0] }

private def tf : @TypeFactory Unit := #[[intListTy]]

private def peFactory : @Factory TP :=
  (@IntBoolFactory TP _ _) |>.pushIfNew listLenFunc
private def peState : LState TP :=
  let C := LContext.default (functions := peFactory)
  match C.addTypeFactory tf with
  | .error _ => panic "failed to add type factory"
  | .ok C =>
    match LState.addFactory LState.init C.functions with
    | .error _ => panic "failed to add factory"
    | .ok s => s
private def pe (e : LExpr TP.mono) : LExpr TP.mono := (LExpr.evalWithLState 100 peState e).fst

private def listLenAxioms := genRecursiveAxioms listLenFunc tf peState.config.factory pe ()

-- Nil axiom: ground equation, no quantifier
/-- info: (((~listLen : (arrow IntList int)) (~Nil : IntList)) == #0) -/
#guard_msgs in
#eval do
  match listLenAxioms with
  | .error e => return format e
  | .ok axs => return format axs[0]!

-- Cons axiom: ∀ hd:int, tl:IntList with trigger on listLen(Cons(hd, tl))
/--
info: (∀ (bvar:int) (∀ (bvar:IntList) (((~listLen : (arrow IntList int))
    ((~Cons : (arrow int (arrow IntList IntList)))
     %1
     %0)) == ((~Int.Add : (arrow int (arrow int int))) #1 ((~listLen : (arrow IntList int)) %0)))))
-/
#guard_msgs in
#eval do
  match listLenAxioms with
  | .error e => return format e
  | .ok axs => return format axs[1]!

-- Cons axiom trigger: innermost quantifier has trigger = LHS (listLen(Cons(%1,%0)))
private def extractInnerTrigger : LExpr TP.mono → Option (LExpr TP.mono)
  | .quant _ _ _ _ _ (.quant _ _ _ _ tr _) => some tr
  | _ => none

/-- info: ((~listLen : (arrow IntList int)) ((~Cons : (arrow int (arrow IntList IntList))) %1 %0)) -/
#guard_msgs in
#eval do
  match listLenAxioms with
  | .error e => return format e
  | .ok axs => return format (extractInnerTrigger axs[1]!).get!

/-! ### lookup: recursion on second parameter -/

-- lookup(key: int, xs: IntList) : bool
--   if isNil(xs) then false
--   else if hd(xs) == key then true
--   else lookup(key, tl(xs))
private def lookupBody : LExpr TP.mono :=
  let intListTy := LMonoTy.tcons "IntList" []
  let key : LExpr TP.mono := LExpr.fvar () ("key" : TP.Identifier) (.some .int)
  let xs : LExpr TP.mono := LExpr.fvar () ("xs" : TP.Identifier) (.some intListTy)
  let isNil_xs := LExpr.app () (LExpr.op () ("isNil" : TP.Identifier) (.some (LMonoTy.arrow intListTy .bool))) xs
  let hd_xs := LExpr.app () (LExpr.op () ("IntList..hd" : TP.Identifier) (.some (LMonoTy.arrow intListTy .int))) xs
  let tl_xs := LExpr.app () (LExpr.op () ("IntList..tl" : TP.Identifier) (.some (LMonoTy.arrow intListTy intListTy))) xs
  let hd_eq_key := LExpr.eq () hd_xs key
  let rec_call := LExpr.app () (LExpr.app () (LExpr.op () ("lookup" : TP.Identifier) (.some (LMonoTy.arrow .int (LMonoTy.arrow intListTy .bool)))) key) tl_xs
  LExpr.ite () isNil_xs (LExpr.boolConst () false)
    (LExpr.ite () hd_eq_key (LExpr.boolConst () true) rec_call)

private def lookupFunc : LFunc TP :=
  { name := "lookup",
    isRecursive := true,
    inputs := [("key", .int), ("xs", .tcons "IntList" [])],
    output := mty[bool],
    body := some lookupBody,
    attr := #[.inlineIfConstr 1] }

private def peFactory2 : @Factory TP := IntBoolFactory (T := TP) |>.pushIfNew listLenFunc |>.pushIfNew lookupFunc
private def peState2 : LState TP :=
  let C := LContext.default (functions := peFactory2)
  match C.addTypeFactory tf with
  | .error _ => panic "failed to add type factory"
  | .ok C =>
    match LState.addFactory LState.init C.functions with
    | .error _ => panic "failed to add factory"
    | .ok s => s
private def pe2 (e : LExpr TP.mono) : LExpr TP.mono := (LExpr.evalWithLState 100 peState2 e).fst

-- Check that IntList..tl(Cons(%1,%0)) reduces
private def testDestrReduce : LExpr TP.mono :=
  let cons := LExpr.app () (LExpr.app () (LExpr.op () ("Cons" : TP.Identifier) .none) (.bvar () 1)) (.bvar () 0)
  LExpr.app () (LExpr.op () ("IntList..tl" : TP.Identifier) .none) cons

/-- info: %0 -/
#guard_msgs in
#eval format (pe2 testDestrReduce)

private def lookupAxioms := genRecursiveAxioms lookupFunc tf peState2.config.factory pe2 ()

-- Nil axiom: ∀ key:int. lookup(key, Nil) = false
/--
info: (∀ (bvar:int) (((~lookup : (arrow int (arrow IntList bool))) %0 (~Nil : IntList)) == #false))
-/
#guard_msgs in
#eval do
  match lookupAxioms with
  | .error e => return format e
  | .ok axs => return format axs[0]!

-- Cons axiom: ∀ key:int, hd:int, tl:IntList. lookup(key, Cons(hd,tl)) = ...
/--
info: (∀ (bvar:int) (∀ (bvar:int) (∀ (bvar:IntList) (((~lookup : (arrow int (arrow IntList bool)))
     %2
     ((~Cons : (arrow int (arrow IntList IntList)))
      %1
      %0)) == (if (%1 == %2) then #true else ((~lookup : (arrow int (arrow IntList bool))) %2 %0))))))
-/
#guard_msgs in
#eval do
  match lookupAxioms with
  | .error e => return format e
  | .ok axs => return format axs[1]!

-- Cons axiom trigger: innermost quantifier trigger = lookup(key, Cons(hd, tl))
private def extractInnerTrigger3 : LExpr TP.mono → Option (LExpr TP.mono)
  | .quant _ _ _ _ _ (.quant _ _ _ _ _ (.quant _ _ _ _ tr _)) => some tr
  | _ => none

/--
info: ((~lookup : (arrow int (arrow IntList bool))) %2 ((~Cons : (arrow int (arrow IntList IntList))) %1 %0))
-/
#guard_msgs in
#eval do
  match lookupAxioms with
  | .error e => return format e
  | .ok axs => return format (extractInnerTrigger3 axs[1]!).get!

/-! ### replace: args before and after the recursive parameter -/

-- replace(key: int, xs: IntList, val: int) : IntList
--   if isNil(xs) then Nil
--   else if hd(xs) == key then Cons(val, tl(xs))
--   else Cons(hd(xs), replace(key, tl(xs), val))
private def replaceBody : LExpr TP.mono :=
  let intListTy := LMonoTy.tcons "IntList" []
  let consTy := LMonoTy.arrow .int (LMonoTy.arrow intListTy intListTy)
  let key : LExpr TP.mono := .fvar () ("key" : TP.Identifier) (.some .int)
  let xs  : LExpr TP.mono := .fvar () ("xs" : TP.Identifier) (.some intListTy)
  let val : LExpr TP.mono := .fvar () ("val" : TP.Identifier) (.some .int)
  let isNil_xs := LExpr.app () (.op () ("isNil" : TP.Identifier) (.some (LMonoTy.arrow intListTy .bool))) xs
  let hd_xs := LExpr.app () (.op () ("IntList..hd" : TP.Identifier) (.some (LMonoTy.arrow intListTy .int))) xs
  let tl_xs := LExpr.app () (.op () ("IntList..tl" : TP.Identifier) (.some (LMonoTy.arrow intListTy intListTy))) xs
  let cons (a b : LExpr TP.mono) := LExpr.app () (LExpr.app () (.op () ("Cons" : TP.Identifier) (.some consTy)) a) b
  let rec_call := LExpr.app () (LExpr.app () (LExpr.app () (.op () ("replace" : TP.Identifier) (.some (LMonoTy.arrow .int (LMonoTy.arrow intListTy (LMonoTy.arrow .int intListTy))))) key) tl_xs) val
  .ite () isNil_xs (.op () ("Nil" : TP.Identifier) (.some intListTy))
    (.ite () (.eq () hd_xs key) (cons val tl_xs) (cons hd_xs rec_call))

private def replaceFunc : LFunc TP :=
  { name := "replace",
    isRecursive := true,
    inputs := [("key", .int), ("xs", .tcons "IntList" []), ("val", .int)],
    output := .tcons "IntList" [],
    body := some replaceBody,
    attr := #[.inlineIfConstr 1] }

private def peFactory3 : @Factory TP := peFactory2 |>.pushIfNew replaceFunc
private def peState3 : LState TP :=
  let C := LContext.default (functions := peFactory3)
  match C.addTypeFactory tf with
  | .error _ => panic "failed to add type factory"
  | .ok C =>
    match LState.addFactory LState.init C.functions with
    | .error _ => panic "failed to add factory"
    | .ok s => s
private def pe3 (e : LExpr TP.mono) : LExpr TP.mono := (LExpr.evalWithLState 100 peState3 e).fst

private def replaceAxioms := genRecursiveAxioms replaceFunc tf peState3.config.factory pe3 ()

-- Nil axiom: ∀ key:int, val:int. replace(key, Nil, val) = Nil
/--
info: (∀ (bvar:int) (∀ (bvar:int) (((~replace : (arrow int (arrow IntList (arrow int IntList))))
    %1
    (~Nil : IntList)
    %0) == (~Nil : IntList))))
-/
#guard_msgs in
#eval do
  match replaceAxioms with
  | .error e => return format e
  | .ok axs => return format axs[0]!

-- Cons axiom: ∀ key:int, hd:int, tl:IntList, val:int. replace(key, Cons(hd,tl), val) = ...
/--
info: (∀ (bvar:int) (∀ (bvar:int) (∀ (bvar:int) (∀ (bvar:IntList) (((~replace : (arrow int (arrow IntList (arrow int IntList))))
      %3
      ((~Cons : (arrow int (arrow IntList IntList))) %1 %0)
      %2) == (if (%1 == %3) then ((~Cons : (arrow int (arrow IntList IntList)))
       %2
       %0) else ((~Cons : (arrow int (arrow IntList IntList)))
       %1
       ((~replace : (arrow int (arrow IntList (arrow int IntList)))) %3 %0 %2))))))))
-/
#guard_msgs in
#eval do
  match replaceAxioms with
  | .error e => return format e
  | .ok axs => return format axs[1]!

/-! ### sumList: recursion on an instance of a parametric datatype -/

private def polyListTy : LDatatype Unit :=
  { name := "PList", typeArgs := ["a"],
    constrs := [
      { name := "PNil", args := [], testerName := "isPNil" },
      { name := "PCons",
        args := [("phd", .ftvar "a"), ("ptl", .tcons "PList" [.ftvar "a"])],
        testerName := "isPCons" }
    ], constrs_ne := rfl }

-- sumList(xs: PList int) : int
--   if isPNil(xs) then 0 else phd(xs) + sumList(ptl(xs))
private def sumListBody : LExpr TP.mono :=
  let intPListTy := LMonoTy.tcons "PList" [.int]
  let xs : LExpr TP.mono := .fvar () ("xs" : TP.Identifier) (.some intPListTy)
  let isNil_xs := LExpr.app () (.op () ("isPNil" : TP.Identifier) (.some (LMonoTy.arrow intPListTy .bool))) xs
  let hd_xs := LExpr.app () (.op () ("PList..phd" : TP.Identifier) (.some (LMonoTy.arrow intPListTy .int))) xs
  let tl_xs := LExpr.app () (.op () ("PList..ptl" : TP.Identifier) (.some (LMonoTy.arrow intPListTy intPListTy))) xs
  let rec_call := LExpr.app () (.op () ("sumList" : TP.Identifier) (.some (LMonoTy.arrow intPListTy .int))) tl_xs
  let add := LExpr.app () (LExpr.app () (.op () ("Int.Add" : TP.Identifier) (.some (LMonoTy.arrow .int (LMonoTy.arrow .int .int)))) hd_xs) rec_call
  .ite () isNil_xs (LExpr.intConst () 0) add

private def sumListFunc : LFunc TP :=
  { name := "sumList",
    isRecursive := true,
    inputs := [("xs", .tcons "PList" [.int])],
    output := mty[int],
    body := some sumListBody,
    attr := #[.inlineIfConstr 0] }

private def tf4 : @TypeFactory Unit := #[[polyListTy]]

private def peState4 : LState TP :=
  let C := LContext.default (functions := (@IntBoolFactory TP _ _) |>.pushIfNew sumListFunc)
  match C.addTypeFactory tf4 with
  | .error _ => panic "failed to add type factory"
  | .ok C =>
    match LState.addFactory LState.init C.functions with
    | .error _ => panic "failed to add factory"
    | .ok s => s
private def pe4 (e : LExpr TP.mono) : LExpr TP.mono := (LExpr.evalWithLState 100 peState4 e).fst

private def sumListAxioms := genRecursiveAxioms sumListFunc tf4 peState4.config.factory pe4 ()

-- PNil axiom: the constructor is annotated at the instance `PList int`
/-- info: (((~sumList : (arrow (PList int) int)) (~PNil : (PList int))) == #0) -/
#guard_msgs in
#eval do
  match sumListAxioms with
  | .error e => return format e
  | .ok axs => return format axs[0]!

-- PCons axiom: the constructor, and the quantified fields, are at the instance
/--
info: (∀ (bvar:int) (∀ (bvar:(PList int)) (((~sumList : (arrow (PList int) int))
    ((~PCons : (arrow int (arrow (PList int) (PList int))))
     %1
     %0)) == ((~Int.Add : (arrow int (arrow int int))) %1 ((~sumList : (arrow (PList int) int)) %0)))))
-/
#guard_msgs in
#eval do
  match sumListAxioms with
  | .error e => return format e
  | .ok axs => return format axs[1]!

-- A cases parameter applying the datatype to the wrong number of type arguments is reported
-- as an internal error: type checking rejects such a type, so only a direct caller reaches it
/--
info: Recursive function sumList: internal error: cases parameter type PList applies PList to 0 type arguments, but it takes 1
-/
#guard_msgs in
#eval do
  match genRecursiveAxioms { sumListFunc with inputs := [("xs", .tcons "PList" [])] } tf4 peState4.config.factory pe4 () with
  | .error e => return format e
  | .ok axs => return format axs

end Lambda
end
