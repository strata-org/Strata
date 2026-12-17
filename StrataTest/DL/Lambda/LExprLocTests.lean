/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.DL.Lambda.LExprEval
meta import Strata.Languages.Cortex.Location

meta section

set_option linter.strata.flexible false

/-!
# Reading locations through the generic evaluator

`LExpr.eval` evaluates a read of a location by evaluating the children of the location and asking
the state, through `LocEnv`, for the value. Here the state is a toy Cortex store, a variable map
and a separate heap of objects with integer fields, and the locations are `Cortex.Location`.
-/

namespace LocTest

open Lambda Cortex

structure Obj where
  fields : FieldRef → Option Int

structure CStore where
  vars : Core.CoreIdent → Option Int
  heap : Nat → Option Obj

def m0 : Core.CoreLParams.mono.base.Metadata := default

def num (i : Int) : LocExpr := .const m0 (.intConst i)

instance : LocEnv Core.CoreLParams Location CStore where
  read σ l cs :=
    match l, cs with
    | .var x, _ => (σ.vars x).map num
    | .field _ f, [.const _ (.intConst a)] =>
      if 0 ≤ a then
        (σ.heap a.toNat).bind fun o => (o.fields f).map num
      else none
    | _, _ => none

def vr (x : String) : LocExpr := .read m0 (.var ⟨x, ()⟩) none

def fieldOf (r : LocExpr) (owner f : String) : LocExpr := .read m0 (.field r ⟨owner, f⟩) none

def account (balance : Int) : Obj :=
  { fields := fun f => if f = ⟨"Account", "balance"⟩ then some balance else none }

def aliasStore : CStore :=
  { vars := fun x =>
      if x.name = "p" then some 0 else if x.name = "q" then some 0 else if x.name = "r" then some 1
      else none
    heap := fun n =>
      if n = 0 then some (account 5) else if n = 1 then some (account 7) else none }

def run (e : LocExpr) : LocExpr :=
  (LExpr.eval (TBase := Core.CoreLParams) 20 FactoryG.default aliasStore e).fst

#guard run (vr "p") == num 0

#guard run (fieldOf (vr "p") "Account" "balance") == num 5

#guard run (fieldOf (vr "q") "Account" "balance") == num 5

#guard run (fieldOf (vr "r") "Account" "balance") == num 7

#guard run (.eq m0 (fieldOf (vr "p") "Account" "balance") (fieldOf (vr "q") "Account" "balance"))
  == .const m0 (.boolConst true)

#guard run (.eq m0 (fieldOf (vr "p") "Account" "balance") (fieldOf (vr "r") "Account" "balance"))
  == .const m0 (.boolConst false)

#guard run (.ite m0 (.eq m0 (fieldOf (vr "q") "Account" "balance") (num 5)) (num 1) (num 2))
  == num 1

#guard run (fieldOf (vr "p") "Account" "missing") == fieldOf (vr "p") "Account" "missing"

end LocTest

end
