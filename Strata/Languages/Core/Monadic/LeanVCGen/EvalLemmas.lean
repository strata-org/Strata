/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.FactoryOpsEvalProps.IntEvalProps
public import Strata.Languages.Core.Monadic.Compositional
public import Strata.Languages.Core.Logic.TraceInterpUsingDenote
public import Strata.DL.Imperative.Monadic.Checks
import all Strata.DL.Lambda.LTy
import all Strata.DL.Lambda.IntBoolFactory
import all Strata.DL.Lambda.Factory
import all Strata.DL.Lambda.LExprWF
import all Strata.DL.Lambda.DenoteEval.LExprDenoteEval
import all Strata.DL.Lambda.Denote.LExprDenote
import all Strata.DL.Lambda.Denote.LExprSemanticsConsistent

/-! # Evaluation equations for Core's Int and Boolean fragment

Equations that compute Core's evaluator (`Expression.eval`, Lambda's denotational evaluator) on
Int and Boolean literals, variables, the Int operators `+ - * div mod < ≤ > ≥`, the Boolean
operators `&& || ==> !`, equality and conditionals. Each equation holds for every store and
rewrites the evaluation of a compound expression to Lean `Int`/`Bool` operations on the
evaluations of its operands, read back as integers (`asInt`) or Booleans (`Ref.asBool`). The
operator equations hold in every runtime factory that resolves the operators to Core's built-in
functions (`CoreOpsResolve`). Operators are matched in the form Core's type checker produces:
`.op m ⟨name, ()⟩ (some τ)` applied by `.app`, with the operator's monomorphic type `τ` written
with `LMonoTy.tcons` (`intIntIntTy`, `intIntBoolTy`, `boolBoolBoolTy`, `boolBoolTy` are reducible
names for these types). The equations are stated on `LExpr.denoteEval`, the form `simp` reduces
`Expression.eval` to; `ref_eval` rewrites `Ref.eval` to it.

It also holds the reference runtime's readings of Booleans, stored types and event kinds
(`ref_asBool_ofBool`, `ref_storedTy_int`, `ref_kind_event`, `ref_kind_assert`), the acceptance of
an assertion whose condition evaluates to `true` by the check reading of the `.deductive` claim
(`chkOf_denote_assert`, `chkOf_denote_event`), and value equations whose proofs are not `rfl`
(`ofInt_tc_eq`, `ofBool_tc_eq`, `ofInt_sort_eq`, `ofBool_sort_eq`).

Key definitions: `asInt`, `CoreOpsResolve`. Key theorems: `eval_fvar_eq`, `eval_intAdd_eq`,
`eval_intDiv_eq`, `eval_intLt_eq`, `eval_boolAnd_eq`, `eval_boolNot_eq`, `eval_eq_eq`,
`eval_ite_eq`.
-/

namespace Core.Monadic

open Imperative Imperative.Monadic Strata.Semantics.Monadic

public section

/-- The reference runtime reads the Boolean value `b` of the factory `f` as `b`. -/
theorem ref_asBool_ofBool (f : Expression.Factory) (b : Bool) :
    Ref.asBool f (Lambda.SemValue.ofBool f.model.tcInterp b) = some b := by
  cases b
  · have hne : Lambda.SemValue.ofBool f.model.tcInterp false ≠
        Lambda.SemValue.ofBool f.model.tcInterp true := by
      intro h
      injection h with _ _ hv
      exact Bool.false_ne_true hv
    simp [Ref, Runtime.ofPure, HasBool.ttVal, HasBool.ffVal, hne]
  · simp [Ref, Runtime.ofPure, HasBool.ttVal]

/-- Two integers of the factory `f` share a stored type. -/
theorem ref_storedTy_int (f : Expression.Factory) (a b : Int) :
    Ref.storedTy f (Lambda.SemValue.ofInt f.model.tcInterp a)
      (Lambda.SemValue.ofInt f.model.tcInterp b) = true := by
  simp only [Ref, Runtime.ofPure, decide_eq_true_eq]
  exact ⟨.forAll [] .int, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

/-- An event built by the reference runtime has the kind it was built with. -/
theorem ref_kind_event (k : CheckKind) (l : String) (e : Expression.Expr)
    (md : Imperative.MetaData Expression) (f : Expression.Factory)
    (σ : Expression.Ident → Option Expression.Val) : Ref.kind (Ref.event k l e md f σ) = k := by
  cases k <;> rfl

/-- An assertion event of the reference runtime has the kind `assert`. -/
theorem ref_kind_assert (c : EventArg Expression) : Ref.kind (.assert c) = .assert := rfl

/-- The check reading of the `.deductive` claim accepts an assertion of a factory over `F` whose
    condition evaluates to `true`. -/
theorem chkOf_denote_assert {F : Lambda.Factory CoreLParams}
    {w : (Core.Logic.DenoteBasedInterp F).World} {c : EventArg Expression}
    (hF : c.factory.factory = F)
    (he : Expression.eval c.factory c.store c.expr = some (HasBool.ttVal c.factory)) :
    chkOf (Core.Logic.DenoteBasedInterp F) w (.assert c) = true := by
  simp only [chkOf, decide_eq_true_eq]
  exact .inl ⟨hF, he⟩

/-- The check reading of the `.deductive` claim accepts an assertion command's event at a factory
    over `F` when its condition evaluates to `true`. -/
theorem chkOf_denote_event {F : Lambda.Factory CoreLParams}
    {w : (Core.Logic.DenoteBasedInterp F).World} {l : String} {e : Expression.Expr}
    {md : Imperative.MetaData Expression} {f : Expression.Factory}
    {σ : Expression.Ident → Option Expression.Val} (hF : f.factory = F)
    (he : Expression.eval f σ e = some (HasBool.ttVal f)) :
    chkOf (Core.Logic.DenoteBasedInterp F) w (Ref.event .assert l e md f σ) = true :=
  chkOf_denote_assert (c := ⟨f, σ, l, e, md⟩) hF he

end -- public section

end Core.Monadic

namespace Core.Monadic.LeanVCGen

open Core Core.Monadic Imperative Imperative.Monadic Lambda

public section

/-! ## Operator types -/

/-- The type `int → int → int` of Core's integer arithmetic operators, as the type checker writes
    it. -/
abbrev intIntIntTy : LMonoTy :=
  .tcons "arrow" [.tcons "int" [], .tcons "arrow" [.tcons "int" [], .tcons "int" []]]

/-- The type `int → int → bool` of Core's integer comparisons, as the type checker writes it. -/
abbrev intIntBoolTy : LMonoTy :=
  .tcons "arrow" [.tcons "int" [], .tcons "arrow" [.tcons "int" [], .tcons "bool" []]]

/-- The type `bool → bool → bool` of Core's binary Boolean connectives, as the type checker writes
    it. -/
abbrev boolBoolBoolTy : LMonoTy :=
  .tcons "arrow" [.tcons "bool" [], .tcons "arrow" [.tcons "bool" [], .tcons "bool" []]]

/-- The type `bool → bool` of Core's negation, as the type checker writes it. -/
abbrev boolBoolTy : LMonoTy := .tcons "arrow" [.tcons "bool" [], .tcons "bool" []]

/-! ## Reading values -/

/-- The integer a value of the factory `f` stands for, if it is an integer. -/
@[expose] noncomputable def asInt (f : Expression.Factory) (v : Expression.Val) : Option Int :=
  open Classical in
  if h : ∃ i, v = SemValue.ofInt f.model.tcInterp i then some h.choose else none

/-- `asInt` reads the integer `i` of the factory `f` as `i`. -/
theorem asInt_ofInt (f : Expression.Factory) (i : Int) :
    asInt f (SemValue.ofInt f.model.tcInterp i) = some i := by
  have h : ∃ j, SemValue.ofInt f.model.tcInterp i = SemValue.ofInt f.model.tcInterp j := ⟨i, rfl⟩
  simp only [asInt, h, ↓reduceDIte, Option.some.injEq]
  exact (SemValue.ofInt_injective h.choose_spec).symm

/-- `asInt` reads exactly the integers of the factory `f`. -/
theorem asInt_eq_some {f : Expression.Factory} {v : Expression.Val} {i : Int} :
    asInt f v = some i ↔ v = SemValue.ofInt f.model.tcInterp i := by
  refine ⟨fun h => ?_, fun h => h ▸ asInt_ofInt f i⟩
  by_cases hv : ∃ j, v = SemValue.ofInt f.model.tcInterp j
  · obtain ⟨j, rfl⟩ := hv
    rw [asInt_ofInt, Option.some.injEq] at h
    exact h ▸ rfl
  · simp [asInt, hv] at h

/-- `Ref.asBool` reads exactly the Booleans of the factory `f`. -/
theorem ref_asBool_eq_some {f : Expression.Factory} {v : Expression.Val} {b : Bool} :
    Ref.asBool f v = some b ↔ v = SemValue.ofBool f.model.tcInterp b := by
  refine ⟨fun h => ?_, fun h => h ▸ ref_asBool_ofBool f b⟩
  simp only [Ref, Runtime.ofPure, HasBool.ttVal, HasBool.ffVal] at h
  split at h
  · cases h; assumption
  · split at h
    · cases h; assumption
    · cases h

/-- The true value of the factory `f` is the Boolean `true`. -/
theorem ttVal_eq (f : Expression.Factory) :
    HasBool.ttVal f = SemValue.ofBool f.model.tcInterp true := rfl

/-- The false value of the factory `f` is the Boolean `false`. -/
theorem ffVal_eq (f : Expression.Factory) :
    HasBool.ffVal f = SemValue.ofBool f.model.tcInterp false := rfl

/-- The reference runtime evaluates with Core's evaluator. -/
theorem ref_eval (f : Expression.Factory) (σ : RStore Expression Ref)
    (e : Expression.Expr) : Ref.eval f σ e = LExpr.denoteEval f σ e := rfl

/-- Integers of one interpretation are equal exactly when they are equal integers. -/
theorem ofInt_inj {tc : TyConstrInterp} {a b : Int} :
    SemValue.ofInt tc a = SemValue.ofInt tc b ↔ a = b :=
  ⟨SemValue.ofInt_injective, (· ▸ rfl)⟩

/-- Booleans of one interpretation are equal exactly when they are equal Booleans. -/
theorem ofBool_inj {tc : TyConstrInterp} {a b : Bool} :
    SemValue.ofBool tc a = SemValue.ofBool tc b ↔ a = b :=
  ⟨SemValue.ofBool_injective, (· ▸ rfl)⟩

/-- An integer value was produced under its interpretation. -/
private theorem ofInt_tc (tc : TyConstrInterp) (a : Int) : (SemValue.ofInt tc a).tc = tc := rfl

/-- A Boolean value was produced under its interpretation. -/
private theorem ofBool_tc (tc : TyConstrInterp) (b : Bool) : (SemValue.ofBool tc b).tc = tc := rfl

/-- An integer value has sort `int`. -/
private theorem ofInt_sort (tc : TyConstrInterp) (a : Int) :
    (SemValue.ofInt tc a).sort = .int := rfl

/-- A Boolean value has sort `bool`. -/
private theorem ofBool_sort (tc : TyConstrInterp) (b : Bool) :
    (SemValue.ofBool tc b).sort = .bool := rfl

/-! ## Operator resolution -/

/-- The factory resolves Core's Int and Boolean operators to Core's built-in functions. -/
structure CoreOpsResolve (fac : @Lambda.Factory CoreLParams) : Prop where
  /-- `Int.Add` is Core's addition. -/
  add : fac["Int.Add"]? = some (Lambda.intAddFunc (T := CoreLParams)).func
  /-- `Int.Sub` is Core's subtraction. -/
  sub : fac["Int.Sub"]? = some (Lambda.intSubFunc (T := CoreLParams)).func
  /-- `Int.Mul` is Core's multiplication. -/
  mul : fac["Int.Mul"]? = some (Lambda.intMulFunc (T := CoreLParams)).func
  /-- `Int.Div` is Core's division. -/
  div : fac["Int.Div"]? = some (Lambda.intDivFunc (T := CoreLParams)).func
  /-- `Int.Mod` is Core's remainder. -/
  mod : fac["Int.Mod"]? = some (Lambda.intModFunc (T := CoreLParams)).func
  /-- `Int.Lt` is Core's `<`. -/
  lt : fac["Int.Lt"]? = some (Lambda.intLtFunc (T := CoreLParams)).func
  /-- `Int.Le` is Core's `≤`. -/
  le : fac["Int.Le"]? = some (Lambda.intLeFunc (T := CoreLParams)).func
  /-- `Int.Gt` is Core's `>`. -/
  gt : fac["Int.Gt"]? = some (Lambda.intGtFunc (T := CoreLParams)).func
  /-- `Int.Ge` is Core's `≥`. -/
  ge : fac["Int.Ge"]? = some (Lambda.intGeFunc (T := CoreLParams)).func
  /-- `Bool.And` is Core's conjunction. -/
  and : fac["Bool.And"]? = some (Lambda.boolAndFunc (T := CoreLParams)).func
  /-- `Bool.Or` is Core's disjunction. -/
  or : fac["Bool.Or"]? = some (Lambda.boolOrFunc (T := CoreLParams)).func
  /-- `Bool.Implies` is Core's implication. -/
  implies : fac["Bool.Implies"]? = some (Lambda.boolImpliesFunc (T := CoreLParams)).func
  /-- `Bool.Not` is Core's negation. -/
  not : fac["Bool.Not"]? = some (Lambda.boolNotFunc (T := CoreLParams)).func

/-! ## Operator applications -/

/-- An evaluated value of sort `int` is an integer of the factory. -/
private theorem ofInt_of_eval {f : Expression.Factory} {σ : CoreStore} {e : Expression.Expr}
    {v : Expression.Val} (h : LExpr.denoteEval f σ e = some v) (hs : v.sort = .int) :
    ∃ i, v = SemValue.ofInt f.model.tcInterp i := by
  obtain ⟨i, hi⟩ := SemValue.exists_ofInt (v := v) (by rw [hs]; rfl)
  exact ⟨i, (LExpr.denoteEval_tc (T := CoreLParams) h) ▸ hi⟩

/-- An evaluated value of sort `bool` is a Boolean of the factory. -/
private theorem ofBool_of_eval {f : Expression.Factory} {σ : CoreStore} {e : Expression.Expr}
    {v : Expression.Val} (h : LExpr.denoteEval f σ e = some v) (hs : v.sort = .bool) :
    ∃ b, v = SemValue.ofBool f.model.tcInterp b := by
  obtain ⟨tc, s, val⟩ := v
  dsimp only at hs
  subst hs
  exact ⟨val, (LExpr.denoteEval_tc (T := CoreLParams) h) ▸ rfl⟩

/-- If an operator annotated `a → b → c`, at ground `a` and `b`, applied to `x` and `y`
    evaluates, then `x` evaluates to a value of sort `a` and `y` to one of sort `b`. -/
private theorem eval_app2_inv {f : Expression.Factory} {σ : CoreStore}
    {m m' m'' : ExpressionMetadata} {o : CoreIdent} {a b c : LMonoTy} (ha : a.IsGround)
    (hb : b.IsGround) {x y : Expression.Expr} {v : Expression.Val}
    (h : LExpr.denoteEval f σ
      (.app m (.app m' (.op m'' o (some (.tcons "arrow" [a, .tcons "arrow" [b, c]]))) x) y) =
      some v) :
    (∃ vx, LExpr.denoteEval f σ x = some vx ∧ vx.sort = a.substTyVars f.tyVarVal) ∧
      ∃ vy, LExpr.denoteEval f σ y = some vy ∧ vy.sort = b.substTyVars f.tyVarVal := by
  obtain ⟨hd, τ, hτ, -, -⟩ := LExpr.denoteEval_eq_some_iff (T := CoreLParams).mp h
  simp only [LExpr.annotateFvars] at hτ
  obtain ⟨bty, hfn, hy⟩ := HasTypeA.app_inv hτ
  obtain ⟨aty, hop, hx⟩ := HasTypeA.app_inv hfn
  have hty := HasTypeA.op_inv hop
  simp only [LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, and_true, true_and] at hty
  obtain ⟨rfl, rfl, -⟩ := hty
  refine ⟨⟨_, LExpr.denoteEval_of_hasTypeA (hd.mono fun z ty hz => ⟨ty, ?_⟩) hx ha, rfl⟩,
    _, LExpr.denoteEval_of_hasTypeA (hd.mono fun z ty hz => ⟨ty, ?_⟩) hy hb, rfl⟩ <;>
    simp [hz]

/-- An operator annotated `int → int → c` applied to `x` and `y` evaluates to `res a b` when `x`
    and `y` evaluate to the integers `a` and `b`, and has no value otherwise, given that
    `res a b` is the operator's interpretation at `a` and `b`. -/
private theorem eval_app2_int_eq {f : Expression.Factory} {σ : CoreStore}
    {m m' m'' : ExpressionMetadata} (name : String) {c : LMonoTy} (hc : c.IsGround)
    {x y : Expression.Expr} (res : Int → Int → Expression.Val)
    (hres : ∀ a b, (⟨f.model.tcInterp, c.substTyVars f.tyVarVal,
      (f.model.opInterp name (LSort.mkArrow (c.substTyVars f.tyVarVal) [.int, .int])
        : Int → Int → SortDenote f.model.tcInterp (c.substTyVars f.tyVarVal)) a b⟩ :
        SemValue) = res a b) :
    LExpr.denoteEval f σ (.app m (.app m' (.op m'' ⟨name, ()⟩
        (some (.tcons "arrow" [.tcons "int" [], .tcons "arrow" [.tcons "int" [], c]]))) x) y) =
      ((LExpr.denoteEval f σ x).bind (asInt f)).bind fun a =>
        ((LExpr.denoteEval f σ y).bind (asInt f)).map fun b => res a b := by
  have hfwd : ∀ a b, LExpr.denoteEval f σ x = some (SemValue.ofInt f.model.tcInterp a) →
      LExpr.denoteEval f σ y = some (SemValue.ofInt f.model.tcInterp b) →
      LExpr.denoteEval f σ (.app m (.app m' (.op m'' ⟨name, ()⟩
        (some (.tcons "arrow" [.tcons "int" [], .tcons "arrow" [.tcons "int" [], c]]))) x) y) =
        some (res a b) := fun a b hx hy =>
    (LExpr.denoteEval_app2_op_int (T := CoreLParams) hc hx hy).trans (congrArg some (hres a b))
  ext v
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, asInt_eq_some]
  constructor
  · intro h
    obtain ⟨⟨vx, hx, hxs⟩, vy, hy, hys⟩ := eval_app2_inv rfl rfl h
    obtain ⟨a, rfl⟩ := ofInt_of_eval hx hxs
    obtain ⟨b, rfl⟩ := ofInt_of_eval hy hys
    exact ⟨a, ⟨_, hx, rfl⟩, b, ⟨_, hy, rfl⟩, Option.some.inj ((hfwd a b hx hy).symm.trans h)⟩
  · rintro ⟨a, ⟨_, hx, rfl⟩, b, ⟨_, hy, rfl⟩, rfl⟩
    exact hfwd a b hx hy

/-- An operator annotated `bool → bool → bool` applied to `x` and `y` evaluates to the Boolean
    `op a b` when `x` and `y` evaluate to the Booleans `a` and `b`, and has no value otherwise,
    given that `op` is the operator's interpretation. -/
private theorem eval_app2_bool_eq {f : Expression.Factory} {σ : CoreStore}
    {m m' m'' : ExpressionMetadata} (name : String) {x y : Expression.Expr}
    (op : Bool → Bool → Bool)
    (hop : ∀ a b, (f.model.opInterp name (LSort.mkArrow .bool [.bool, .bool]) a b : Bool) =
      op a b) :
    LExpr.denoteEval f σ (.app m (.app m' (.op m'' ⟨name, ()⟩ (some boolBoolBoolTy)) x) y) =
      ((LExpr.denoteEval f σ x).bind (Ref.asBool f)).bind fun a =>
        ((LExpr.denoteEval f σ y).bind (Ref.asBool f)).map fun b =>
          SemValue.ofBool f.model.tcInterp (op a b) := by
  have hfwd : ∀ a b, LExpr.denoteEval f σ x = some (SemValue.ofBool f.model.tcInterp a) →
      LExpr.denoteEval f σ y = some (SemValue.ofBool f.model.tcInterp b) →
      LExpr.denoteEval f σ (.app m (.app m' (.op m'' ⟨name, ()⟩ (some boolBoolBoolTy)) x) y) =
        some (SemValue.ofBool f.model.tcInterp (op a b)) := fun a b hx hy =>
    eval_app2_op name (c := .bool) rfl rfl rfl hx hy (hop a b)
  ext v
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, ref_asBool_eq_some]
  constructor
  · intro h
    obtain ⟨⟨vx, hx, hxs⟩, vy, hy, hys⟩ := eval_app2_inv rfl rfl h
    obtain ⟨a, rfl⟩ := ofBool_of_eval hx hxs
    obtain ⟨b, rfl⟩ := ofBool_of_eval hy hys
    exact ⟨a, ⟨_, hx, rfl⟩, b, ⟨_, hy, rfl⟩, Option.some.inj ((hfwd a b hx hy).symm.trans h)⟩
  · rintro ⟨a, ⟨_, hx, rfl⟩, b, ⟨_, hy, rfl⟩, rfl⟩
    exact hfwd a b hx hy

/-! ## Interpretations of the built-in operators -/

/-- In a model of a factory resolving `name` to the guarded integer operation `binaryOp name op
    (· != 0)`, `name` is interpreted as `op` at every nonzero divisor. -/
private theorem intGuarded_opInterp_of_lookup {factory : Lambda.Factory CoreLParams}
    (model : Lambda.Interp factory) (name : String) (op : Int → Int → Int)
    (hlookup : factory[name]? = some (Lambda.binaryOp (T := CoreLParams) (InValTy := Int)
      (OutValTy := Int) ⟨name, ()⟩ op (· != 0)).func)
    (a b : Int) (hb : b ≠ 0) :
    (model.opInterp name (Lambda.LSort.mkArrow .int [.int, .int]) a b : Int) = op a b := by
  have key := opInterp_of_concreteEval model hlookup rfl
    (args := [.intConst coreLoc a, .intConst coreLoc b])
    (res := .intConst coreLoc (op a b)) (by
      show (if (b != 0) = Bool.true then
        some (LExpr.intConst (T := CoreLParams.mono) coreLoc (op a b)) else none) = _
      simp [hb]) (fun _ => .int)
    (fun _ s => @default _ (@Lambda.SortDenote.instInhabited model.tcInterp model.allInhabited s))
    (.cons (.const rfl) (.cons (.const rfl) .nil)) (.const rfl)
    (by simp [LExpr.CtorsIn, LExpr.intConst, LConst.ctorsIn]) (LExpr.ctorsIn_const.2 rfl)
  simp only [LExpr.intConst, denote_const] at key
  repeat erw [denoteArgs] at key
  simp only [denote_const] at key
  exact key.symm

/-- `Int.Div` is interpreted as `/` at every nonzero divisor in a model of a factory resolving it
    to Core's built-in division. -/
private theorem intDiv_opInterp_of_lookup {factory : Lambda.Factory CoreLParams}
    (model : Lambda.Interp factory)
    (hlookup : factory["Int.Div"]? = some (Lambda.intDivFunc (T := CoreLParams)).func)
    (a b : Int) (hb : b ≠ 0) :
    (model.opInterp "Int.Div" (Lambda.LSort.mkArrow .int [.int, .int]) a b : Int) = a / b :=
  intGuarded_opInterp_of_lookup model "Int.Div" _ hlookup a b hb

/-- `Int.Mod` is interpreted as `%` at every nonzero divisor in a model of a factory resolving it
    to Core's built-in remainder. -/
private theorem intMod_opInterp_of_lookup {factory : Lambda.Factory CoreLParams}
    (model : Lambda.Interp factory)
    (hlookup : factory["Int.Mod"]? = some (Lambda.intModFunc (T := CoreLParams)).func)
    (a b : Int) (hb : b ≠ 0) :
    (model.opInterp "Int.Mod" (Lambda.LSort.mkArrow .int [.int, .int]) a b : Int) = a % b :=
  intGuarded_opInterp_of_lookup model "Int.Mod" _ hlookup a b hb

/-- In a model of a factory resolving `name` to the short-circuit connective
    `shortCircuitOp name absorb decided`, `name` is interpreted as the function that returns
    `decided` when its first argument is `absorb`, and its second argument otherwise. -/
private theorem shortCircuit_opInterp_of_lookup {factory : Lambda.Factory CoreLParams}
    (model : Lambda.Interp factory) (name : String) (absorb decided : Bool)
    (hlookup : factory[name]? = some
      (Lambda.shortCircuitOp (T := CoreLParams) ⟨name, ()⟩ absorb decided).func)
    (a b : Bool) :
    (model.opInterp name (Lambda.LSort.mkArrow .bool [.bool, .bool]) a b : Bool) =
      if a = absorb then decided else b := by
  have key := opInterp_of_concreteEval model hlookup rfl
    (args := [.boolConst coreLoc a, .boolConst coreLoc b])
    (res := .boolConst coreLoc (if a = absorb then decided else b))
    (by cases a <;> cases absorb <;> rfl) (fun _ => .int)
    (fun _ s => @default _ (@Lambda.SortDenote.instInhabited model.tcInterp model.allInhabited s))
    (.cons (.const rfl) (.cons (.const rfl) .nil)) (.const rfl)
    (by simp [LExpr.CtorsIn, LExpr.boolConst, LConst.ctorsIn]) (LExpr.ctorsIn_const.2 rfl)
  simp only [LExpr.boolConst, denote_const] at key
  repeat erw [denoteArgs] at key
  simp only [denote_const] at key
  exact key.symm

/-- `Bool.And` is interpreted as `&&` in a model of a factory resolving it to Core's built-in
    conjunction. -/
private theorem boolAnd_opInterp_of_lookup {factory : Lambda.Factory CoreLParams}
    (model : Lambda.Interp factory)
    (hlookup : factory["Bool.And"]? = some (Lambda.boolAndFunc (T := CoreLParams)).func)
    (a b : Bool) :
    (model.opInterp "Bool.And" (Lambda.LSort.mkArrow .bool [.bool, .bool]) a b : Bool) =
      (a && b) := by
  rw [shortCircuit_opInterp_of_lookup model "Bool.And" false false hlookup]
  cases a <;> rfl

/-- `Bool.Or` is interpreted as `||` in a model of a factory resolving it to Core's built-in
    disjunction. -/
private theorem boolOr_opInterp_of_lookup {factory : Lambda.Factory CoreLParams}
    (model : Lambda.Interp factory)
    (hlookup : factory["Bool.Or"]? = some (Lambda.boolOrFunc (T := CoreLParams)).func)
    (a b : Bool) :
    (model.opInterp "Bool.Or" (Lambda.LSort.mkArrow .bool [.bool, .bool]) a b : Bool) =
      (a || b) := by
  rw [shortCircuit_opInterp_of_lookup model "Bool.Or" true true hlookup]
  cases a <;> rfl

/-- `Bool.Implies` is interpreted as `!a || b` in a model of a factory resolving it to Core's
    built-in implication. -/
private theorem boolImplies_opInterp_of_lookup {factory : Lambda.Factory CoreLParams}
    (model : Lambda.Interp factory)
    (hlookup : factory["Bool.Implies"]? = some (Lambda.boolImpliesFunc (T := CoreLParams)).func)
    (a b : Bool) :
    (model.opInterp "Bool.Implies" (Lambda.LSort.mkArrow .bool [.bool, .bool]) a b : Bool) =
      (!a || b) := by
  rw [shortCircuit_opInterp_of_lookup model "Bool.Implies" false true hlookup]
  cases a <;> rfl

/-! ## Evaluation equations -/

/-- `Int.Add` applied to `x` and `y` evaluates to the sum of the integers `x` and `y` evaluate to,
    and has no value when one of them does not evaluate to an integer. -/
theorem eval_intAdd_eq {f : Expression.Factory} (h : CoreOpsResolve f.factory)
    {σ : CoreStore} {m m' m'' : ExpressionMetadata} {x y : Expression.Expr} :
    LExpr.denoteEval f σ (.app m (.app m' (.op m'' ⟨"Int.Add", ()⟩ (some intIntIntTy)) x) y) =
      ((LExpr.denoteEval f σ x).bind (asInt f)).bind fun a =>
        ((LExpr.denoteEval f σ y).bind (asInt f)).map fun b =>
          SemValue.ofInt f.model.tcInterp (a + b) :=
  eval_app2_int_eq "Int.Add" rfl _ fun a b =>
    congrArg (SemValue.ofInt f.model.tcInterp) (intAdd_opInterp_of_lookup f.model h.add a b)

/-- `Int.Sub` applied to `x` and `y` evaluates to the difference of the integers `x` and `y`
    evaluate to, and has no value when one of them does not evaluate to an integer. -/
theorem eval_intSub_eq {f : Expression.Factory} (h : CoreOpsResolve f.factory)
    {σ : CoreStore} {m m' m'' : ExpressionMetadata} {x y : Expression.Expr} :
    LExpr.denoteEval f σ (.app m (.app m' (.op m'' ⟨"Int.Sub", ()⟩ (some intIntIntTy)) x) y) =
      ((LExpr.denoteEval f σ x).bind (asInt f)).bind fun a =>
        ((LExpr.denoteEval f σ y).bind (asInt f)).map fun b =>
          SemValue.ofInt f.model.tcInterp (a - b) :=
  eval_app2_int_eq "Int.Sub" rfl _ fun a b =>
    congrArg (SemValue.ofInt f.model.tcInterp) (intSub_opInterp_of_lookup f.model h.sub a b)

/-- `Int.Mul` applied to `x` and `y` evaluates to the product of the integers `x` and `y` evaluate
    to, and has no value when one of them does not evaluate to an integer. -/
theorem eval_intMul_eq {f : Expression.Factory} (h : CoreOpsResolve f.factory)
    {σ : CoreStore} {m m' m'' : ExpressionMetadata} {x y : Expression.Expr} :
    LExpr.denoteEval f σ (.app m (.app m' (.op m'' ⟨"Int.Mul", ()⟩ (some intIntIntTy)) x) y) =
      ((LExpr.denoteEval f σ x).bind (asInt f)).bind fun a =>
        ((LExpr.denoteEval f σ y).bind (asInt f)).map fun b =>
          SemValue.ofInt f.model.tcInterp (a * b) :=
  eval_app2_int_eq "Int.Mul" rfl _ fun a b =>
    congrArg (SemValue.ofInt f.model.tcInterp) (intMul_opInterp_of_lookup f.model h.mul a b)

/-- `Int.Div` applied to `x` and `y` evaluates to the quotient `a / b` of the integers `a` and `b`
    that `x` and `y` evaluate to when `b ≠ 0`, to the model's choice at `a` and `0` when `b = 0`,
    and has no value when one of them does not evaluate to an integer. -/
theorem eval_intDiv_eq {f : Expression.Factory} (h : CoreOpsResolve f.factory)
    {σ : CoreStore} {m m' m'' : ExpressionMetadata} {x y : Expression.Expr} :
    LExpr.denoteEval f σ (.app m (.app m' (.op m'' ⟨"Int.Div", ()⟩ (some intIntIntTy)) x) y) =
      ((LExpr.denoteEval f σ x).bind (asInt f)).bind fun a =>
        ((LExpr.denoteEval f σ y).bind (asInt f)).map fun b =>
          SemValue.ofInt f.model.tcInterp (if b = 0 then
            (f.model.opInterp "Int.Div" (Lambda.LSort.mkArrow .int [.int, .int]) a (0 : Int) : Int)
          else a / b) :=
  eval_app2_int_eq "Int.Div" rfl _ fun (a b : Int) => congrArg (SemValue.ofInt f.model.tcInterp) (by
    by_cases hb : b = 0
    · subst hb
      simp only [↓reduceIte]
      rfl
    · simp only [hb, ↓reduceIte]
      exact intDiv_opInterp_of_lookup f.model h.div a b hb)

/-- `Int.Mod` applied to `x` and `y` evaluates to the remainder `a % b` of the integers `a` and `b`
    that `x` and `y` evaluate to when `b ≠ 0`, to the model's choice at `a` and `0` when `b = 0`,
    and has no value when one of them does not evaluate to an integer. -/
theorem eval_intMod_eq {f : Expression.Factory} (h : CoreOpsResolve f.factory)
    {σ : CoreStore} {m m' m'' : ExpressionMetadata} {x y : Expression.Expr} :
    LExpr.denoteEval f σ (.app m (.app m' (.op m'' ⟨"Int.Mod", ()⟩ (some intIntIntTy)) x) y) =
      ((LExpr.denoteEval f σ x).bind (asInt f)).bind fun a =>
        ((LExpr.denoteEval f σ y).bind (asInt f)).map fun b =>
          SemValue.ofInt f.model.tcInterp (if b = 0 then
            (f.model.opInterp "Int.Mod" (Lambda.LSort.mkArrow .int [.int, .int]) a (0 : Int) : Int)
          else a % b) :=
  eval_app2_int_eq "Int.Mod" rfl _ fun (a b : Int) => congrArg (SemValue.ofInt f.model.tcInterp) (by
    by_cases hb : b = 0
    · subst hb
      simp only [↓reduceIte]
      rfl
    · simp only [hb, ↓reduceIte]
      exact intMod_opInterp_of_lookup f.model h.mod a b hb)

/-- `Int.Lt` applied to `x` and `y` evaluates to whether `<` holds of the integers `x` and
    `y` evaluate to, and has no value when one of them does not evaluate to an integer. -/
theorem eval_intLt_eq {f : Expression.Factory} (h : CoreOpsResolve f.factory)
    {σ : CoreStore} {m m' m'' : ExpressionMetadata} {x y : Expression.Expr} :
    LExpr.denoteEval f σ (.app m (.app m' (.op m'' ⟨"Int.Lt", ()⟩ (some intIntBoolTy)) x) y) =
      ((LExpr.denoteEval f σ x).bind (asInt f)).bind fun a =>
        ((LExpr.denoteEval f σ y).bind (asInt f)).map fun b =>
          SemValue.ofBool f.model.tcInterp (decide (a < b)) :=
  eval_app2_int_eq "Int.Lt" rfl _ fun a b =>
    congrArg (SemValue.ofBool f.model.tcInterp) (intLt_opInterp_of_lookup f.model h.lt a b)

/-- `Int.Le` applied to `x` and `y` evaluates to whether `≤` holds of the integers `x` and
    `y` evaluate to, and has no value when one of them does not evaluate to an integer. -/
theorem eval_intLe_eq {f : Expression.Factory} (h : CoreOpsResolve f.factory)
    {σ : CoreStore} {m m' m'' : ExpressionMetadata} {x y : Expression.Expr} :
    LExpr.denoteEval f σ (.app m (.app m' (.op m'' ⟨"Int.Le", ()⟩ (some intIntBoolTy)) x) y) =
      ((LExpr.denoteEval f σ x).bind (asInt f)).bind fun a =>
        ((LExpr.denoteEval f σ y).bind (asInt f)).map fun b =>
          SemValue.ofBool f.model.tcInterp (decide (a ≤ b)) :=
  eval_app2_int_eq "Int.Le" rfl _ fun a b =>
    congrArg (SemValue.ofBool f.model.tcInterp) (intLe_opInterp_of_lookup f.model h.le a b)

/-- `Int.Gt` applied to `x` and `y` evaluates to whether `>` holds of the integers `x` and
    `y` evaluate to, and has no value when one of them does not evaluate to an integer. -/
theorem eval_intGt_eq {f : Expression.Factory} (h : CoreOpsResolve f.factory)
    {σ : CoreStore} {m m' m'' : ExpressionMetadata} {x y : Expression.Expr} :
    LExpr.denoteEval f σ (.app m (.app m' (.op m'' ⟨"Int.Gt", ()⟩ (some intIntBoolTy)) x) y) =
      ((LExpr.denoteEval f σ x).bind (asInt f)).bind fun a =>
        ((LExpr.denoteEval f σ y).bind (asInt f)).map fun b =>
          SemValue.ofBool f.model.tcInterp (decide (a > b)) :=
  eval_app2_int_eq "Int.Gt" rfl _ fun a b =>
    congrArg (SemValue.ofBool f.model.tcInterp) (intGt_opInterp_of_lookup f.model h.gt a b)

/-- `Int.Ge` applied to `x` and `y` evaluates to whether `≥` holds of the integers `x` and
    `y` evaluate to, and has no value when one of them does not evaluate to an integer. -/
theorem eval_intGe_eq {f : Expression.Factory} (h : CoreOpsResolve f.factory)
    {σ : CoreStore} {m m' m'' : ExpressionMetadata} {x y : Expression.Expr} :
    LExpr.denoteEval f σ (.app m (.app m' (.op m'' ⟨"Int.Ge", ()⟩ (some intIntBoolTy)) x) y) =
      ((LExpr.denoteEval f σ x).bind (asInt f)).bind fun a =>
        ((LExpr.denoteEval f σ y).bind (asInt f)).map fun b =>
          SemValue.ofBool f.model.tcInterp (decide (a ≥ b)) :=
  eval_app2_int_eq "Int.Ge" rfl _ fun a b =>
    congrArg (SemValue.ofBool f.model.tcInterp) (intGe_opInterp_of_lookup f.model h.ge a b)

/-- `Bool.And` applied to `x` and `y` evaluates to the conjunction of the Booleans `x` and `y`
    evaluate to, and has no value when one of them does not evaluate to a Boolean. -/
theorem eval_boolAnd_eq {f : Expression.Factory} (h : CoreOpsResolve f.factory)
    {σ : CoreStore} {m m' m'' : ExpressionMetadata} {x y : Expression.Expr} :
    LExpr.denoteEval f σ (.app m (.app m' (.op m'' ⟨"Bool.And", ()⟩ (some boolBoolBoolTy)) x) y) =
      ((LExpr.denoteEval f σ x).bind (Ref.asBool f)).bind fun a =>
        ((LExpr.denoteEval f σ y).bind (Ref.asBool f)).map fun b =>
          SemValue.ofBool f.model.tcInterp (a && b) :=
  eval_app2_bool_eq "Bool.And" (fun a b => a && b) (boolAnd_opInterp_of_lookup f.model h.and)

/-- `Bool.Or` applied to `x` and `y` evaluates to the disjunction of the Booleans `x` and `y`
    evaluate to, and has no value when one of them does not evaluate to a Boolean. -/
theorem eval_boolOr_eq {f : Expression.Factory} (h : CoreOpsResolve f.factory)
    {σ : CoreStore} {m m' m'' : ExpressionMetadata} {x y : Expression.Expr} :
    LExpr.denoteEval f σ (.app m (.app m' (.op m'' ⟨"Bool.Or", ()⟩ (some boolBoolBoolTy)) x) y) =
      ((LExpr.denoteEval f σ x).bind (Ref.asBool f)).bind fun a =>
        ((LExpr.denoteEval f σ y).bind (Ref.asBool f)).map fun b =>
          SemValue.ofBool f.model.tcInterp (a || b) :=
  eval_app2_bool_eq "Bool.Or" (fun a b => a || b) (boolOr_opInterp_of_lookup f.model h.or)

/-- `Bool.Implies` applied to `x` and `y` evaluates to the implication of the Booleans `x` and `y`
    evaluate to, and has no value when one of them does not evaluate to a Boolean. -/
theorem eval_boolImplies_eq {f : Expression.Factory} (h : CoreOpsResolve f.factory)
    {σ : CoreStore} {m m' m'' : ExpressionMetadata} {x y : Expression.Expr} :
    LExpr.denoteEval f σ (.app m (.app m' (.op m'' ⟨"Bool.Implies", ()⟩
        (some boolBoolBoolTy)) x) y) =
      ((LExpr.denoteEval f σ x).bind (Ref.asBool f)).bind fun a =>
        ((LExpr.denoteEval f σ y).bind (Ref.asBool f)).map fun b =>
          SemValue.ofBool f.model.tcInterp (!a || b) :=
  eval_app2_bool_eq "Bool.Implies" (fun a b => !a || b)
    (boolImplies_opInterp_of_lookup f.model h.implies)

/-- `Bool.Not` applied to `x` evaluates to the negation of the Boolean `x` evaluates to, and has
    no value when `x` does not evaluate to a Boolean. -/
theorem eval_boolNot_eq {f : Expression.Factory} (h : CoreOpsResolve f.factory)
    {σ : CoreStore} {m m' : ExpressionMetadata} {x : Expression.Expr} :
    LExpr.denoteEval f σ (.app m (.op m' ⟨"Bool.Not", ()⟩ (some boolBoolTy)) x) =
      ((LExpr.denoteEval f σ x).bind (Ref.asBool f)).map fun b =>
        SemValue.ofBool f.model.tcInterp (!b) := by
  have hfwd : ∀ b, LExpr.denoteEval f σ x = some (SemValue.ofBool f.model.tcInterp b) →
      LExpr.denoteEval f σ (.app m (.op m' ⟨"Bool.Not", ()⟩ (some boolBoolTy)) x) =
        some (SemValue.ofBool f.model.tcInterp (!b)) := fun b hx =>
    (LExpr.denoteEval_app_op_bool_iff (T := CoreLParams)).mpr
      ⟨b, hx, (boolNot_opInterp_of_lookup f.model h.not b).symm⟩
  ext v
  simp only [Option.map_eq_some_iff, Option.bind_eq_some_iff, ref_asBool_eq_some]
  constructor
  · intro hv
    obtain ⟨-, τ, hτ, -, -⟩ := LExpr.denoteEval_eq_some_iff (T := CoreLParams).mp hv
    simp only [LExpr.annotateFvars] at hτ
    obtain ⟨aty, hop, hx⟩ := HasTypeA.app_inv hτ
    have hty := HasTypeA.op_inv hop
    simp only [LMonoTy.arrow, LMonoTy.tcons.injEq, List.cons.injEq, and_true, true_and] at hty
    obtain ⟨rfl, -⟩ := hty
    have hxe := LExpr.denoteEval_of_hasTypeA (T := CoreLParams)
      (LExpr.denoteEval_defines hv |>.mono fun z ty hz => ⟨ty, by simp [hz]⟩)
      hx rfl
    obtain ⟨b, hb⟩ := ofBool_of_eval hxe rfl
    rw [hb] at hxe
    exact ⟨b, ⟨_, hxe, rfl⟩, Option.some.inj ((hfwd b hxe).symm.trans hv)⟩
  · rintro ⟨b, ⟨_, hx, rfl⟩, rfl⟩
    exact hfwd b hx

/-! The equations of the simp set `lean_wp` below do not index the store type `S` of
`LExpr.denoteEval` (`no_index`): goals spell it both as `CoreIdent → Option SemValue` and as
`Expression.Ident → Option Expression.Val`, whose discrimination-tree keys differ. -/

/-- An integer literal evaluates to its integer. -/
theorem eval_intLit_eq (f : Expression.Factory) (σ : CoreStore) (m : ExpressionMetadata)
    (i : Int) :
    LExpr.denoteEval (S := no_index _) f σ (.const m (.intConst i) : Expression.Expr) =
      some (SemValue.ofInt f.model.tcInterp i) :=
  LExpr.denoteEval_intConst

/-- A Boolean literal evaluates to its Boolean. -/
theorem eval_boolLit_eq (f : Expression.Factory) (σ : CoreStore) (m : ExpressionMetadata)
    (b : Bool) :
    LExpr.denoteEval (S := no_index _) f σ (.const m (.boolConst b) : Expression.Expr) =
      some (SemValue.ofBool f.model.tcInterp b) :=
  LExpr.denoteEval_boolConst

open Classical in
/-- A variable evaluates to the value the store binds it to when that value was produced under
    the factory's interpretation, and has no value otherwise. -/
theorem eval_fvar_eq (f : Expression.Factory) (σ : CoreStore) (m : ExpressionMetadata)
    (x : CoreIdent) (ty : Option LMonoTy) :
    LExpr.denoteEval (S := no_index _) f σ (.read m x ty : Expression.Expr) =
      (σ x).bind fun v => if v.tc = f.model.tcInterp then some v else none := by
  rcases hx : σ x with _ | v
  · exact LExpr.denoteEval_fvar_none (T := CoreLParams) hx
  · by_cases hv : v.tc = f.model.tcInterp
    · simp only [hv, Option.bind_some, ↓reduceIte]
      exact LExpr.denoteEval_fvar (T := CoreLParams) hx hv
    · simp only [hv, Option.bind_some, ↓reduceIte]
      refine Option.eq_none_iff_forall_ne_some.mpr fun w hw => hv ?_
      obtain ⟨w', hw', htc⟩ := LExpr.denoteEval_defines (T := CoreLParams) hw x
        (by simp)
      exact (Option.some.inj (hx.symm.trans hw')) ▸ htc

open Classical in
/-- A conditional evaluates to its selected branch when its condition evaluates to a Boolean
    and both branches evaluate to values of one sort, and has no value otherwise. -/
theorem eval_ite_eq (f : Expression.Factory) (σ : CoreStore) (m : ExpressionMetadata)
    (c t e : Expression.Expr) :
    LExpr.denoteEval (S := no_index _) f σ (.ite m c t e) =
      ((LExpr.denoteEval f σ c).bind (Ref.asBool f)).bind fun b =>
        (LExpr.denoteEval f σ t).bind fun vt => (LExpr.denoteEval f σ e).bind fun ve =>
          if vt.sort = ve.sort then some (if b then vt else ve) else none := by
  ext v
  rw [LExpr.denoteEval_ite_iff (T := CoreLParams)]
  simp only [Option.bind_eq_some_iff, ref_asBool_eq_some, Option.ite_none_right_eq_some,
    Option.some.injEq]
  constructor
  · rintro ⟨b, vt, ve, hc, ht, he, hs, rfl⟩
    exact ⟨b, ⟨_, hc, rfl⟩, vt, ht, ve, he, hs, rfl⟩
  · rintro ⟨b, ⟨_, hc, rfl⟩, vt, ht, ve, he, hs, rfl⟩
    exact ⟨b, vt, ve, hc, ht, he, hs, rfl⟩

open Classical in
/-- An equality of two expressions that evaluate evaluates to whether their values are equal
    when the values have one sort, and has no value otherwise. -/
theorem eval_eq_eq {f : Expression.Factory} {σ : CoreStore} {m : ExpressionMetadata}
    {x y : Expression.Expr} (hx : (LExpr.denoteEval f σ x).isSome)
    (hy : (LExpr.denoteEval f σ y).isSome) :
    LExpr.denoteEval f σ (.eq m x y) =
      (LExpr.denoteEval f σ x).bind fun vx => (LExpr.denoteEval f σ y).bind fun vy =>
        if vx.sort = vy.sort then some (SemValue.ofBool f.model.tcInterp (decide (vx = vy)))
        else none := by
  obtain ⟨vx, hvx⟩ := Option.isSome_iff_exists.mp hx
  obtain ⟨vy, hvy⟩ := Option.isSome_iff_exists.mp hy
  rw [hvx, hvy, Option.bind_some, Option.bind_some]
  by_cases hs : vx.sort = vy.sort
  · simp only [hs, ↓reduceIte]
    by_cases he : vx = vy
    · subst he
      simpa using LExpr.denoteEval_eq_true (T := CoreLParams) (m := m) hvx hvy
    · simpa [he] using LExpr.denoteEval_eq_false (T := CoreLParams) (m := m) hvx hvy hs he
  · simp only [hs, ↓reduceIte]
    refine Option.eq_none_iff_forall_ne_some.mpr fun w hw => hs ?_
    obtain ⟨-, τ, hτ, -, -⟩ := LExpr.denoteEval_eq_some_iff (T := CoreLParams).mp hw
    simp only [LExpr.annotateFvars] at hτ
    obtain ⟨ty, -, htx, hty⟩ := HasTypeA.eq_inv hτ
    obtain ⟨-, τx, hτx, -, rfl⟩ := LExpr.denoteEval_eq_some_iff (T := CoreLParams).mp hvx
    obtain ⟨-, τy, hτy, -, rfl⟩ := LExpr.denoteEval_eq_some_iff (T := CoreLParams).mp hvy
    obtain rfl := HasTypeA_unique hτx htx
    obtain rfl := HasTypeA_unique hτy hty
    rfl

/-! ## Value equations proved by rewriting

`ofInt_tc`, `ofBool_tc`, `ofInt_sort` and `ofBool_sort` restated with proofs that are not `rfl`,
so that `simp` rewrites them through congruence, which keeps the `Decidable` instance of an `if`
whose condition they rewrite in step with the condition. -/

/-- An integer value carries the interpretation it was produced under. -/
theorem ofInt_tc_eq (tc : Lambda.TyConstrInterp) (a : Int) :
    (Lambda.SemValue.ofInt tc a).tc = tc := by rw [ofInt_tc]

/-- A Boolean value carries the interpretation it was produced under. -/
theorem ofBool_tc_eq (tc : Lambda.TyConstrInterp) (b : Bool) :
    (Lambda.SemValue.ofBool tc b).tc = tc := by rw [ofBool_tc]

/-- An integer value has sort `int`. -/
theorem ofInt_sort_eq (tc : Lambda.TyConstrInterp) (a : Int) :
    (Lambda.SemValue.ofInt tc a).sort = .int := by rw [ofInt_sort]

/-- A Boolean value has sort `bool`. -/
theorem ofBool_sort_eq (tc : Lambda.TyConstrInterp) (b : Bool) :
    (Lambda.SemValue.ofBool tc b).sort = .bool := by rw [ofBool_sort]

/-- An evaluation result stated at the reference runtime's value type is one stated at Lambda's
    semantic values. -/
theorem denoteEval_eq_some_ref {f : Expression.Factory} {σ : CoreStore} {e : Expression.Expr}
    {v : Ref.Val} :
    @Eq (Option Ref.Val) (Lambda.LExpr.denoteEval (S := no_index _) f σ e) (some v) ↔
      @Eq (Option Lambda.SemValue) (Lambda.LExpr.denoteEval f σ e) (some v) :=
  Iff.rfl

open Classical in
/-- `eval_eq_eq` with the factory explicit and first: an equality of two expressions that
    evaluate under `f` evaluates to whether their values are equal when the values have one
    sort, and has no value otherwise. -/
theorem eval_eq_eq_of (f : Expression.Factory) {σ : CoreStore} {m : ExpressionMetadata}
    {x y : Expression.Expr} (hx : (Lambda.LExpr.denoteEval f σ x).isSome)
    (hy : (Lambda.LExpr.denoteEval f σ y).isSome) :
    Lambda.LExpr.denoteEval f σ (.eq m x y) =
      (Lambda.LExpr.denoteEval f σ x).bind fun vx => (Lambda.LExpr.denoteEval f σ y).bind fun vy =>
        if vx.sort = vy.sort then some (Lambda.SemValue.ofBool f.model.tcInterp (decide (vx = vy)))
        else none :=
  eval_eq_eq hx hy

end -- public section

end Core.Monadic.LeanVCGen
