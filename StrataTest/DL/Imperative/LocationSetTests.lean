/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.DL.Imperative.CmdSemantics
meta import Strata.DL.Imperative.CmdSemanticsProps

meta section

/-! # Tests for `set` to locations that are not variables

A toy language whose state is a variable store together with a separate heap, and whose locations
are variables or fields `r.f` of an object held in a variable `r`. A write to a field changes the
heap and no variable. -/

namespace LocationSetTests
open Imperative

inductive Loc where
  | var (x : String)
  | field (recv fld : String)
  deriving DecidableEq

inductive Ex where
  | lit (n : Nat)
  | var (x : String)

abbrev Heap := Nat → String → Nat

structure St where
  vars : String → Option Nat
  heap : Heap

abbrev TestP : PureExpr :=
  { Ident := String,
    Location := Loc,
    ofIdent := Loc.var,
    toIdent? := fun | .var x => some x | .field .. => none,
    renameLoc := fun f l => match l with | .var x => .var (f x) | .field r fl => .field (f r) fl,
    locFvars := fun | .var _ => [] | .field r _ => [r],
    ofIdent_of_toIdent? := by
      intro l x h
      cases l <;> simp_all,
    toIdent?_renameLoc := by
      intro f l
      cases l <;> rfl,
    locFvars_renameLoc := by
      intro f l
      cases l <;> rfl,
    EqIdent := instDecidableEqString,
    Expr := Ex,
    Ty := Unit,
    ExprMetadata := Unit,
    TyEnv := Unit,
    TyContext := Unit,
    Factory := Unit,
    Val := Nat,
    eval := fun _ σ e => match e with | .lit n => some n | .var x => σ x }

instance : HasVal TestP where
  value _ _ := True
  valueOfTy _ _ _ := True

instance : HasFvar TestP where
  mkFvar := Ex.var
  mkTypedFvar x _ := Ex.var x
  getFvar := fun | .var x => some x | .lit _ => none

instance : HasBool TestP where
  tt := .lit 1
  ff := .lit 0
  tt_is_not_ff := by intro h; cases h
  boolTy := ()
  ttVal _ := 1
  ffVal _ := 0
  ttVal_ne_ffVal _ := by intro h; cases h
  boolIsValOfTy := fun _ => ⟨trivial, trivial⟩

/-- Expressions are evaluated in the variable store of the state. -/
def evalS (f : Unit) (σ : St) (e : Ex) : Option Nat := TestP.eval f σ.vars e

/-- A variable is initialised in the variable store, the heap unchanged. -/
def InitS (σ : St) (x : String) (v : Nat) (σ' : St) : Prop :=
  InitState TestP σ.vars x v σ'.vars ∧ σ'.heap = σ.heap

/-- A variable is updated in the variable store, the heap unchanged. -/
def UpdS (σ : St) (x : String) (v : Nat) (σ' : St) : Prop :=
  UpdateState TestP σ.vars x v σ'.vars ∧ σ'.heap = σ.heap

/-- A write to a field stores the value in the heap at the object the receiver holds, and changes
no variable. -/
def WriteS (_ : Unit) (σ : St) (l : Loc) (v : Nat) (σ' : St) : Prop :=
  match l with
  | .var _ => False
  | .field r fl =>
    ∃ a, σ.vars r = some a ∧ σ'.vars = σ.vars ∧
      σ'.heap = fun a' f' => if a' = a ∧ f' = fl then v else σ.heap a' f'

/-- The commands of the toy language over its state. -/
abbrev EvalS := EvalCmdLocStateE TestP St.vars evalS InitS UpdS WriteS

/-- A write to a field changes no variable, and puts the value in the heap at the object the
receiver holds. -/
theorem field_write_frame {σ σ' : St} {md : MetaData TestP} {evs : Trace TestP} (n : Nat)
    (recv fld : String)
    (h : EvalS () σ (.set (Loc.field recv fld) (.det (.lit n)) md) σ' evs) :
    ∃ a, σ.vars recv = some a ∧ σ'.vars = σ.vars ∧
      σ'.heap = fun a' f' => if a' = a ∧ f' = fld then n else σ.heap a' f' := by
  obtain ⟨v, he, hw, -⟩ := EvalCmdLocStateE.set_loc_inv (P := TestP) rfl h
  obtain rfl : v = n := (Option.some.inj he).symm
  exact hw

/-- Two receivers bound to the same object alias: a write through one is read through the
other. -/
theorem alias_write_read {σ σ' : St} {md : MetaData TestP} {evs : Trace TestP} (n a : Nat)
    (hp : σ.vars "p" = some a) (hq : σ.vars "q" = some a)
    (h : EvalS () σ (.set (Loc.field "p" "balance") (.det (.lit n)) md) σ' evs) :
    σ'.vars "q" = some a ∧ σ'.heap a "balance" = n := by
  obtain ⟨a0, h0, hv, hh⟩ := field_write_frame n "p" "balance" h
  obtain rfl : a0 = a := Option.some.inj (h0.symm.trans hp)
  refine ⟨by rw [hv]; exact hq, ?_⟩
  rw [hh]
  simp

end LocationSetTests

end
