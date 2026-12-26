/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Cortex.Expression
public import Strata.Languages.Core.Interpreter

namespace Cortex

open Imperative

public section

/-- The runtime store of Core expressions that a store of Cortex expressions holds: an entry that
    reads a field or an element is undefined. -/
@[expose] def cortexRStoreToCore (σ : RStore CortexExpression) : RStore Core.Expression :=
  fun x => (σ x).bind LocExpr.toCore?

/-- The executable value checks of Cortex expressions: Core's, on the expressions that read only
    variables, and false on the others. -/
@[expose] def cortexReplayValueOps : ReplayValueOps CortexExpression (Lambda.Factory Core.CoreLParams) where
  isValue F v := match LocExpr.toCore? v with
    | some c => Core.replayValueOps.isValue F c
    | none => false
  hasType F v ty := match LocExpr.toCore? v with
    | some c => Core.replayValueOps.hasType F c ty
    | none => false
  sameType F a b := match LocExpr.toCore? a, LocExpr.toCore? b with
    | some x, some y => Core.replayValueOps.sameType F x y
    | _, _ => false

/-- The fuel-bounded evaluator of Cortex expressions: Core's, on the expressions that read only
    variables, and undefined on the others. -/
@[expose] def cortexEvalBounded (fuel : Nat) (F : Lambda.Factory Core.CoreLParams)
    (σ : RStore CortexExpression) (e : LocExpr) : Option LocExpr :=
  match LocExpr.toCore? e with
  | some c => (Core.evalBounded fuel F (cortexRStoreToCore σ) c).map LocExpr.ofCore
  | none => none

/-- The maps of the Cortex interpreter store's entries, ordered by `Core.identCmp`. -/
abbrev StoreWrites := Std.TreeMap Core.CoreIdent (Option LocExpr) Core.identCmp

@[irreducible] def StoreWrites.find? (w : StoreWrites) (x : Core.CoreIdent) : Option (Option LocExpr) :=
  w[x]?

@[irreducible] def StoreWrites.insert (w : StoreWrites) (x : Core.CoreIdent) (e : Option LocExpr) :
    StoreWrites :=
  Std.TreeMap.insert w x e

@[irreducible] def StoreWrites.erase (w : StoreWrites) (x : Core.CoreIdent) : StoreWrites :=
  Std.TreeMap.erase w x

/-- The interpreter's language data for Cortex expressions: Core's, through the expressions that
    read only variables. A field or element read has no value in the interpreter. -/
instance : InterpLang CortexExpression where
  RFactory := Lambda.Factory Core.CoreLParams
  rfactory F := F.factory
  ops := cortexReplayValueOps
  boundedEval := cortexEvalBounded
  denote F r := (LocExpr.toCore? r).bind fun c =>
    if Lambda.LExpr.isValue F.factory c && (c.typeCheckWith F.factory []).isSome then
      Lambda.LExpr.denoteEval F ((fun _ => none) : Lambda.ValStore Core.CoreLParams) c
    else none
  typeOf f v := (LocExpr.toCore? v).bind fun c =>
    (c.typeCheckWith f []).map (Lambda.LTy.forAll [])
  eqModuloMeta a b := match LocExpr.toCore? a, LocExpr.toCore? b with
    | some x, some y => Lambda.LExpr.eqModuloMeta x y
    | _, _ => false
  Writes := StoreWrites
  writesEmpty := ∅
  writesFind? := StoreWrites.find?
  writesInsert := StoreWrites.insert
  writesErase := StoreWrites.erase
  writesFind?_empty _ := by unfold StoreWrites.find?; exact Std.TreeMap.getElem?_emptyc
  writesFind?_insert_self _ _ _ := by
    unfold StoreWrites.find? StoreWrites.insert; exact Std.TreeMap.getElem?_insert_self
  writesFind?_insert_ne _ _ _ _ h := by
    unfold StoreWrites.find? StoreWrites.insert
    rw [Std.TreeMap.getElem?_insert, ite_eq_right (mt Std.LawfulEqCmp.eq_of_compare (Ne.symm h))]
  writesFind?_erase_self _ _ := by
    unfold StoreWrites.find? StoreWrites.erase; exact Std.TreeMap.getElem?_erase_self
  writesFind?_erase_ne _ _ _ h := by
    unfold StoreWrites.find? StoreWrites.erase
    rw [Std.TreeMap.getElem?_erase, ite_eq_right (mt Std.LawfulEqCmp.eq_of_compare (Ne.symm h))]

end

end Cortex
