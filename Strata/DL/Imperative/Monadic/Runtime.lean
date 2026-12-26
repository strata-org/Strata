/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Imperative.StmtCFGCallSemantics

/-! # Run-time layer of the monadic semantics

The monadic semantics of Imperative programs is generic over a *runtime*: the factories,
values and events a run manipulates, the evaluator of expressions, the typing tests of
values, and a choice of values satisfying a test. `Runtime.ofPure P` is the reference runtime,
whose values, evaluator and events are those of `P` and of the relational semantics.

Key definitions: `CheckKind`, `CallMode`, `Runtime`, `Runtime.ofPure`, `RStore`, `REnv`.
-/

namespace Imperative.Monadic

public section

universe u v

/-- The kind of an emitted check: an assertion, a check-only assertion, an assumption or a
    cover. -/
inductive CheckKind where
  | assert | check | assume | cover
deriving DecidableEq, Repr

/-- How a call is run: by running the callee's body, or by replacing it with the callee's
    contract. -/
inductive CallMode where
  | body | contract
deriving DecidableEq, Repr

/-- The run-time layer: factories, values and events, with the evaluator and typing tests. -/
structure Runtime.{u', v'} (P : PureExpr.{u'}) : Type (v' + 1) where
  /-- Factories. -/
  Fac : Type v'
  /-- Values held by stores. -/
  Val : Type v'
  /-- Emitted events. -/
  Event : Type v'
  /-- The expression evaluator. -/
  eval : Fac → (P.Ident → Option Val) → P.Expr → Option Val
  /-- The Boolean a value stands for, if any. -/
  asBool : Fac → Val → Option Bool
  /-- `v` is a value of the factory. -/
  isVal : Fac → Val → Bool
  /-- `v` is a value of the type `ty`. -/
  ofTy : Fac → Val → P.Ty → Bool
  /-- `v` has a type of the value `prev`. -/
  storedTy : Fac → Val → Val → Bool
  /-- A value of the type `ty`, if the type has one. -/
  inhabitant : Fac → P.Ty → Option Val
  /-- A list of values that `ok` accepts, if the runtime gives one. -/
  choose : (List Val → Bool) → Option (List Val)
  /-- The event of a check of the given kind, label, condition and metadata, captured at a
      factory and store. -/
  event : CheckKind → String → P.Expr → MetaData P → Fac → (P.Ident → Option Val) → Event
  /-- The kind of an event. -/
  kind : Event → CheckKind

/-- The reference runtime of `P`: values `P.Val`, the evaluator `P.eval`, events `Event P`, and
    the typing tests of `HasVal`, decided classically; `choose` gives a list of values that the
    predicate accepts whenever one exists. -/
@[expose] noncomputable def Runtime.ofPure (P : PureExpr.{u}) [HasBool P] : Runtime.{u, u} P where
  Fac := P.Factory
  Val := P.Val
  Event := Imperative.Event P
  eval := P.eval
  asBool f v := open Classical in
    if v = HasBool.ttVal f then some true else if v = HasBool.ffVal f then some false else none
  isVal f v := open Classical in decide (HasVal.value f v)
  ofTy f v ty := open Classical in decide (HasVal.valueOfTy f v ty)
  storedTy f prev v := open Classical in
    decide (∃ ty, HasVal.valueOfTy f prev ty ∧ HasVal.valueOfTy f v ty)
  inhabitant f ty := open Classical in
    if h : ∃ v, HasVal.valueOfTy f v ty then some (Classical.choose h) else none
  choose ok := open Classical in
    if h : ∃ ws, ok ws = true then some (Classical.choose h) else none
  event k label expr md f σ := match k with
    | .assert => .assert { factory := f, store := σ, label, expr, metadata := md }
    | .check => .check { factory := f, store := σ, label, expr, metadata := md }
    | .assume => .assume { factory := f, store := σ, label, expr, metadata := md }
    | .cover => .cover { factory := f, store := σ, label, expr, metadata := md }
  kind e := match e with
    | .assert _ => .assert | .check _ => .check | .assume _ => .assume | .cover _ => .cover

/-- Stores over the values of a runtime. -/
abbrev RStore (P : PureExpr.{u}) (R : Runtime.{u, v} P) : Type v := P.Ident → Option R.Val

/-- Execution environments over a runtime: a store and a factory. -/
structure REnv (P : PureExpr.{u}) (R : Runtime.{u, v} P) : Type v where
  /-- The variable store. -/
  store : RStore P R
  /-- The factory. -/
  factory : R.Fac

variable {P : PureExpr.{u}} {R : Runtime.{u, v} P}

/-- Define `x := w`, leaving every other variable untouched (as `SemanticStore.update`). -/
@[expose] def RStore.update (σ : RStore P R) (x : P.Ident) (w : R.Val) : RStore P R :=
  fun y => if y = x then some w else σ y

/-- Project an inner store through a parent store (as `projectStore`). -/
@[expose] def RStore.project (σParent σInner : RStore P R) : RStore P R :=
  fun x => if (σParent x).isSome then σInner x else none

/-- Extend a store with `old` snapshots of `snapshot` (as `Calls.withOldSnapshots`). -/
@[expose] def RStore.withOld [HasOldIdent P] (snapshot : List P.Ident) (σ : RStore P R) :
    RStore P R :=
  fun id =>
    match snapshot.find? (fun g => HasOldIdent.mkOld g == id) with
    | some g => σ g
    | none => σ id

/-- The relational environment of a reference-runtime environment. -/
@[expose] def REnv.toEnv [HasBool P] (ρ : REnv P (Runtime.ofPure P)) : Env P :=
  ⟨ρ.store, ρ.factory⟩

/-- The reference-runtime environment of a relational environment. -/
@[expose] def REnv.ofEnv [HasBool P] (ρ : Env P) : REnv P (Runtime.ofPure P) :=
  ⟨ρ.store, ρ.factory⟩

/-- `REnv.ofEnv` inverts `REnv.toEnv`. -/
@[simp] theorem REnv.ofEnv_toEnv [HasBool P] (ρ : REnv P (Runtime.ofPure P)) :
    REnv.ofEnv ρ.toEnv = ρ := rfl

/-- `REnv.toEnv` inverts `REnv.ofEnv`. -/
@[simp] theorem REnv.toEnv_ofEnv [HasBool P] (ρ : Env P) : (REnv.ofEnv ρ).toEnv = ρ := rfl

end -- public section

end Imperative.Monadic
