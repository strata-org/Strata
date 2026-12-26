/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Imperative.PureExpr
public import Strata.Util.DecidableEq

namespace Imperative

@[expose] public section

/-! ## Deterministic or Non-deterministic Expressions

`ExprOrNondet` represents a value that is either a deterministic expression or
a non-deterministic (arbitrary) choice. This is used in commands where the
right-hand side can be either a concrete expression or a havoc.
-/

/-- A value that is either a deterministic expression or a non-deterministic choice. -/
inductive ExprOrNondet (P : PureExpr) where
  /-- A deterministic expression. -/
  | det (e : P.Expr)
  /-- A non-deterministic (arbitrary) value. -/
  | nondet
  deriving Inhabited

@[grind] def ExprOrNondet.beq [BEq P.Expr] (a b : ExprOrNondet P) : Bool :=
  match a, b with
  | .det e1, .det e2 => e1 == e2
  | .nondet, .nondet => true
  | _, _ => false

instance [BEq P.Expr] : BEq (ExprOrNondet P) where
  beq := ExprOrNondet.beq

/-- The expression of a deterministic value, as a list: empty for a
    non-deterministic one. -/
def ExprOrNondet.toList : ExprOrNondet P → List P.Expr
  | .det e => [e]
  | .nondet => []

/-- The Boolean equality of `ExprOrNondet` values decides their equality. -/
theorem ExprOrNondet.beq_eq {P : PureExpr} [DecidableEq P.Expr]
    (a b : ExprOrNondet P) : ExprOrNondet.beq a b = true ↔ a = b := by
  solve_beq a b

instance [DecidableEq P.Expr] : DecidableEq (ExprOrNondet P) :=
  beq_eq_DecidableEq ExprOrNondet.beq ExprOrNondet.beq_eq

instance [DecidableEq P.Expr] : LawfulBEq (ExprOrNondet P) where
  eq_of_beq h := (ExprOrNondet.beq_eq _ _).mp h
  rfl := (ExprOrNondet.beq_eq _ _).mpr rfl

/-- Get all variables accessed by an `ExprOrNondet`. -/
def ExprOrNondet.getVars {P : PureExpr} [HasFvars P] (e : ExprOrNondet P) : List P.Ident :=
  match e with
  | .det e => HasFvars.getFvars e
  | .nondet => []

/-- Get all operator/function names referenced by an `ExprOrNondet`. -/
def ExprOrNondet.getOps {P : PureExpr} [HasOps P] (e : ExprOrNondet P) : List P.Ident :=
  match e with
  | .det e => HasOps.getOps e
  | .nondet => []

/-- Map a function over the expression in an `ExprOrNondet`. -/
def ExprOrNondet.map {P Q : PureExpr} (f : P.Expr → Q.Expr) : ExprOrNondet P → ExprOrNondet Q
  | .det e => .det (f e)
  | .nondet => .nondet

/-- A right-hand side / guard is deterministic when it is `.det`, not `.nondet`. -/
def ExprOrNondet.isDet {P : PureExpr} : ExprOrNondet P → Bool
  | .det _ => true
  | .nondet => false

/-- The variables a deterministic value `.det e` reads are those of `e`. -/
@[simp] theorem ExprOrNondet.getVars_det {P : PureExpr} [HasFvars P] (e : P.Expr) :
    (ExprOrNondet.det e).getVars = HasFvars.getFvars e := rfl

/-- A nondeterministic value reads no variable. -/
@[simp] theorem ExprOrNondet.getVars_nondet {P : PureExpr} [HasFvars P] :
    (ExprOrNondet.nondet : ExprOrNondet P).getVars = [] := rfl

/-- The operators a deterministic value `.det e` references are those of `e`. -/
@[simp] theorem ExprOrNondet.getOps_det {P : PureExpr} [HasOps P] (e : P.Expr) :
    (ExprOrNondet.det e).getOps = HasOps.getOps e := rfl

/-- A nondeterministic value references no operator. -/
@[simp] theorem ExprOrNondet.getOps_nondet {P : PureExpr} [HasOps P] :
    (ExprOrNondet.nondet : ExprOrNondet P).getOps = [] := rfl

/-- Mapping `f` over a deterministic value `.det e` gives `.det (f e)`. -/
@[simp] theorem ExprOrNondet.map_det {P Q : PureExpr} (f : P.Expr → Q.Expr) (e : P.Expr) :
    (ExprOrNondet.det e).map f = .det (f e) := rfl

/-- Mapping over a nondeterministic value leaves it nondeterministic. -/
@[simp] theorem ExprOrNondet.map_nondet {P Q : PureExpr} (f : P.Expr → Q.Expr) :
    (ExprOrNondet.nondet : ExprOrNondet P).map f = .nondet := rfl

/-- A value `.det e` is deterministic. -/
@[simp] theorem ExprOrNondet.isDet_det {P : PureExpr} (e : P.Expr) :
    (ExprOrNondet.det e).isDet = true := rfl

/-- A nondeterministic value is not deterministic. -/
@[simp] theorem ExprOrNondet.isDet_nondet {P : PureExpr} :
    (ExprOrNondet.nondet : ExprOrNondet P).isDet = false := rfl

/-- The expression list of a deterministic value `.det e` is `[e]`. -/
@[simp] theorem ExprOrNondet.toList_det {P : PureExpr} (e : P.Expr) :
    (ExprOrNondet.det e).toList = [e] := rfl

/-- The expression list of a nondeterministic value is empty. -/
@[simp] theorem ExprOrNondet.toList_nondet {P : PureExpr} :
    (ExprOrNondet.nondet : ExprOrNondet P).toList = [] := rfl

end -- public section

end Imperative
