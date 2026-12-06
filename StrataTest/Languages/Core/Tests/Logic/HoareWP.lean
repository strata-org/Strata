/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import Strata.Languages.Core
import Strata.Languages.Core.Logic.HoareWPTactic
import Strata.Languages.Core.ProgramProps
import Strata.Languages.Core.InstWellFormedSemanticsEval
import Strata.Languages.Core.FactoryOpsEvalProps.IntEvalProps
import Strata.Languages.Core.FactoryOpsEvalProps.BoolEvalProps
import Strata.DL.Imperative.CmdSemanticsProps
import StrataDDM.Integration.Lean.HashCommands

/-! # Contracts after the pipeline's transforms, by `gen_hoare_vcs`

Each test states `ContractAfterTransforms pgm procName`, turns it into the weakest precondition
of the transformed body with `gen_hoare_vcs`, and proves that condition:

* `inc_meets_contract`: an assignment, with a precondition;
* `pos_meets_contract`, `use_meets_contract`: a callee and its caller, whose call the
  transforms replace by the callee's contract;
* `clamp_meets_contract`: an `if` in a block, one branch leaving the block by `exit`;
* `pick_meets_contract`: a declaration without a value, an `if *`, which the transforms turn
  into an `if` on a fresh Boolean variable, and an `assert`;
* `countUp_meets_contract`: a loop, which the transforms replace by the checks of its
  invariant;
* `bump_meets_contract`: an `inout` parameter and its value at entry, `old(c)`;
* `free_meets_contract`: a `free ensures` clause, which the contract does not owe;
* `id_meets_contract`: a type parameter, which the transforms replace by an opaque type;
* `next_meets_contract`: a procedure of a program that declares a function and an axiom, so
  that the procedure's factory is not `Core.Factory` alone.

The last sections check a contract that does not hold (its condition is generated and walked,
and the arithmetic that is left fails), the axioms the theorems depend on, and the messages for
procedures outside the fragment, for a goal of another form and for programs the transforms
refuse, and that the phases the tactic runs are those the verifier's default order starts with.
`HoareWPModule.lean` uses the tactic in a `module` file, `HoareWPModuleImport.lean` on a
program of another `module` file, and `HoareWPScale.lean` on long bodies.

## How the generated conditions are proved

A generated condition speaks of the evaluation of expression terms in stores. The first
sections of this file turn it into a statement about Lean integers:

* evaluation lemmas for the integer operators, at any source location (the library's
  `eval_intAdd` and its like fix the location) and in any factory that resolves the built-in
  names as `Core.Factory` does (`Builtins`);
* lookups of a variable through the stores that assignments and declarations give;
* `wp_auto`, which walks the condition: it translates each hypothesis as it introduces it,
  splits each conjunction, and turns each evaluation that is owed into a Boolean of Lean;
  `wp_arith` then closes what is left by linear arithmetic.
-/

open Core Imperative Lambda
open Core.Logic.HoareWP

namespace Strata.HoareWPTest

/- The unifier must match expression terms by their shape and never unfold the evaluator. -/
attribute [local irreducible] Lambda.LExpr.denoteEval

/-! ## Built-in operators at any source location -/

/-- The factory `f` resolves every name of `Core.Factory` as `Core.Factory` does. -/
private def Builtins (f : Expression.Factory) : Prop :=
  ∀ (n : String) (fn : LFunc CoreLParams), Core.Factory[n]? = some fn → f.factory[n]? = some fn

/-- The factory a procedure sees resolves the built-in names as `Core.Factory` does, whatever
    the program declares before the procedure. -/
private theorem builtins_of_factory {f : Expression.Factory} {p : Program} {n : String}
    (hF : f.factory = p.factoryBeforeProcedure n) : Builtins f := by
  intro name fn h
  rw [hF]
  exact Program.factoryBeforeProcedure_getElem?_of_core p n h

section
variable {f : Expression.Factory} {σ : CoreStore} {x y : Expression.Expr} {a b : Int}
  {m m' m'' : ExpressionMetadata}

/-- `Int.Add` applied to two integers evaluates to their sum, whatever source locations the
    application and the operator carry, in a factory that resolves the built-in names. -/
private theorem eval_intAdd'
    (hx : Expression.eval f σ x = some (SemValue.ofInt f.model.tcInterp a))
    (hy : Expression.eval f σ y = some (SemValue.ofInt f.model.tcInterp b))
    (hB : Builtins f) :
    Expression.eval f σ (.app m (.app m' (.op m'' ⟨"Int.Add", ()⟩
        (some (.arrow .int (.arrow .int .int)))) x) y) =
      some (SemValue.ofInt f.model.tcInterp (a + b)) :=
  eval_app2_op "Int.Add" (c := .int) rfl rfl rfl hx hy
    (intAdd_opInterp_of_lookup f.model (hB _ _ coreFactory_intAdd) a b)

/-- `Int.Sub` applied to two integers evaluates to their difference, whatever source locations
    the application and the operator carry, in a factory that resolves the built-in names. -/
private theorem eval_intSub'
    (hx : Expression.eval f σ x = some (SemValue.ofInt f.model.tcInterp a))
    (hy : Expression.eval f σ y = some (SemValue.ofInt f.model.tcInterp b))
    (hB : Builtins f) :
    Expression.eval f σ (.app m (.app m' (.op m'' ⟨"Int.Sub", ()⟩
        (some (.arrow .int (.arrow .int .int)))) x) y) =
      some (SemValue.ofInt f.model.tcInterp (a - b)) :=
  eval_app2_op "Int.Sub" (c := .int) rfl rfl rfl hx hy
    (intSub_opInterp_of_lookup f.model (hB _ _ coreFactory_intSub) a b)

/-- `Int.Lt` applied to two integers `a` and `b` evaluates to whether `a < b`, whatever source
    locations the application and the operator carry, in a factory that resolves the built-in
    names. -/
private theorem eval_intLt'
    (hx : Expression.eval f σ x = some (SemValue.ofInt f.model.tcInterp a))
    (hy : Expression.eval f σ y = some (SemValue.ofInt f.model.tcInterp b))
    (hB : Builtins f) :
    Expression.eval f σ (.app m (.app m' (.op m'' ⟨"Int.Lt", ()⟩
        (some (.arrow .int (.arrow .int .bool)))) x) y) =
      some (SemValue.ofBool f.model.tcInterp (decide (a < b))) :=
  eval_app2_op "Int.Lt" (c := .bool) rfl rfl rfl hx hy
    (intLt_opInterp_of_lookup f.model (hB _ _ coreFactory_intLt) a b)

/-- `Int.Le` applied to two integers `a` and `b` evaluates to whether `a ≤ b`, whatever source
    locations the application and the operator carry, in a factory that resolves the built-in
    names. -/
private theorem eval_intLe'
    (hx : Expression.eval f σ x = some (SemValue.ofInt f.model.tcInterp a))
    (hy : Expression.eval f σ y = some (SemValue.ofInt f.model.tcInterp b))
    (hB : Builtins f) :
    Expression.eval f σ (.app m (.app m' (.op m'' ⟨"Int.Le", ()⟩
        (some (.arrow .int (.arrow .int .bool)))) x) y) =
      some (SemValue.ofBool f.model.tcInterp (decide (a ≤ b))) :=
  eval_app2_op "Int.Le" (c := .bool) rfl rfl rfl hx hy
    (intLe_opInterp_of_lookup f.model (hB _ _ coreFactory_intLe) a b)

/-- `Int.Gt` applied to two integers `a` and `b` evaluates to whether `a > b`, whatever source
    locations the application and the operator carry, in a factory that resolves the built-in
    names. -/
private theorem eval_intGt'
    (hx : Expression.eval f σ x = some (SemValue.ofInt f.model.tcInterp a))
    (hy : Expression.eval f σ y = some (SemValue.ofInt f.model.tcInterp b))
    (hB : Builtins f) :
    Expression.eval f σ (.app m (.app m' (.op m'' ⟨"Int.Gt", ()⟩
        (some (.arrow .int (.arrow .int .bool)))) x) y) =
      some (SemValue.ofBool f.model.tcInterp (decide (a > b))) :=
  eval_app2_op "Int.Gt" (c := .bool) rfl rfl rfl hx hy
    (intGt_opInterp_of_lookup f.model (hB _ _ coreFactory_intGt) a b)

/-- `Int.Ge` applied to two integers `a` and `b` evaluates to whether `a ≥ b`, whatever source
    locations the application and the operator carry, in a factory that resolves the built-in
    names. -/
private theorem eval_intGe'
    (hx : Expression.eval f σ x = some (SemValue.ofInt f.model.tcInterp a))
    (hy : Expression.eval f σ y = some (SemValue.ofInt f.model.tcInterp b))
    (hB : Builtins f) :
    Expression.eval f σ (.app m (.app m' (.op m'' ⟨"Int.Ge", ()⟩
        (some (.arrow .int (.arrow .int .bool)))) x) y) =
      some (SemValue.ofBool f.model.tcInterp (decide (a ≥ b))) :=
  eval_app2_op "Int.Ge" (c := .bool) rfl rfl rfl hx hy
    (intGe_opInterp_of_lookup f.model (hB _ _ coreFactory_intGe) a b)

/-- `Bool.Not` applied to a Boolean evaluates to its negation, whatever source locations the
    application and the operator carry, in a factory that resolves the built-in names. -/
private theorem eval_boolNot' {p : Bool}
    (hx : Expression.eval f σ x = some (SemValue.ofBool f.model.tcInterp p))
    (hB : Builtins f) :
    Expression.eval f σ (.app m (.op m' ⟨"Bool.Not", ()⟩ (some (.arrow .bool .bool))) x) =
      some (SemValue.ofBool f.model.tcInterp (!p)) :=
  eval_app1_op "Bool.Not" (c := .bool) rfl rfl hx
    (boolNot_opInterp_of_lookup f.model (hB _ _ coreFactory_boolNot) p)

/-- An equality of two expressions that evaluate to the integers `a` and `b` evaluates to
    whether `a = b`. -/
private theorem eval_eqInt
    (hx : Expression.eval f σ x = some (SemValue.ofInt f.model.tcInterp a))
    (hy : Expression.eval f σ y = some (SemValue.ofInt f.model.tcInterp b)) :
    Expression.eval f σ (.eq m x y) =
      some (SemValue.ofBool f.model.tcInterp (decide (a = b))) := by
  by_cases h : a = b
  · subst h
    rw [decide_eq_true rfl]
    exact eval_eq_true f hx hy
  · rw [decide_eq_false h]
    exact eval_eq_false f hx hy rfl (fun h' => h (SemValue.ofInt_injective h'))

/-- An expression that evaluates to the Boolean `p` and is assumed to hold gives `p = true`. -/
private theorem of_tt {e : Expression.Expr} {p : Bool}
    (he : Expression.eval f σ e = some (SemValue.ofBool f.model.tcInterp p))
    (h : Expression.eval f σ e = some (HasBool.ttVal f)) : p = true :=
  SemValue.ofBool_injective (Option.some.inj (he.symm.trans h))

/-- An expression that evaluates to the Boolean `p` and is assumed not to hold gives
    `p = false`. -/
private theorem of_ff {e : Expression.Expr} {p : Bool}
    (he : Expression.eval f σ e = some (SemValue.ofBool f.model.tcInterp p))
    (h : Expression.eval f σ e = some (HasBool.ffVal f)) : p = false :=
  SemValue.ofBool_injective (Option.some.inj (he.symm.trans h))

/-- An expression that evaluates to the Boolean `p` holds when `p = true`. -/
private theorem to_tt {e : Expression.Expr} {p : Bool}
    (he : Expression.eval f σ e = some (SemValue.ofBool f.model.tcInterp p))
    (h : p = true) : Expression.eval f σ e = some (HasBool.ttVal f) := by
  subst h
  exact he

/-- The value an expression evaluates to is the one value it has. -/
private theorem val_eq {e : Expression.Expr} {v w : Expression.Val}
    (he : Expression.eval f σ e = some w) (h : Expression.eval f σ e = some v) : v = w :=
  Option.some.inj (h.symm.trans he)

end

/-! ## Variables in a store -/

/-- After an assignment to `x`, the store binds `x` to the assigned value. -/
private theorem upd_same {σ σ' : CoreStore} {x : Expression.Ident} {v : Expression.Val}
    (h : UpdateState Expression σ x v σ') : σ' x = some v := by
  obtain ⟨_, h, _⟩ := h
  exact h

/-- After a declaration of `x`, the store binds `x` to its initial value. -/
private theorem init_same {σ σ' : CoreStore} {x : Expression.Ident} {v : Expression.Val}
    (h : InitState Expression σ x v σ') : σ' x = some v := by
  obtain ⟨_, h, _⟩ := h
  exact h

/-- A variable that holds a value of type `int` in a well-formed store holds an integer of the
    runtime factory. -/
private theorem int_of_typed {f : Expression.Factory} {σ : CoreStore} {x : Expression.Ident}
    (hwf : WellFormedStore σ f)
    (h : ∃ v, σ x = some v ∧ Core.Logic.Hoare.Procedure.valueHasType .int v) :
    ∃ k, σ x = some (SemValue.ofInt f.model.tcInterp k) := by
  obtain ⟨v, hv, hty⟩ := h
  obtain ⟨k, hk⟩ := SemValue.exists_ofInt hty
  exact ⟨k, by rw [hv, hk, hwf x v hv]⟩

/-- A value that a `havoc` may give a variable holding an integer is an integer of the runtime
    factory: a `havoc` keeps the type of the value the variable held. -/
private theorem int_of_havoc {f : Expression.Factory} {σ : CoreStore} {x : Expression.Ident}
    {v : Expression.Val} {k : Int} (hx : σ x = some (SemValue.ofInt f.model.tcInterp k))
    (hty : HasVal.valueOfStoredTy (P := Expression) f σ x v) :
    ∃ j, v = SemValue.ofInt f.model.tcInterp j := by
  obtain ⟨prev, ty, hprev, ⟨_, hp⟩, ⟨htc, hv⟩⟩ := hty
  obtain rfl : prev = SemValue.ofInt f.model.tcInterp k := Option.some.inj (hprev.symm.trans hx)
  obtain ⟨j, hj⟩ := SemValue.exists_ofInt (Option.some.inj (hv.symm.trans hp))
  exact ⟨j, by rw [hj, htc]⟩

/-! ## Walking a generated condition -/

/-- `store_lookup` proves `σ x = some (SemValue.ofInt _ ?k)`, finding `?k`: by a fact of the
    context, or through the assignment or declaration that gave `σ`. In the last two cases the
    goals are rotated so that the assignment or declaration is found first, which fixes the
    store to look in next. -/
local syntax "store_lookup" : tactic
local macro_rules
  | `(tactic| store_lookup) => `(tactic| first
      | assumption
      | (apply upd_same; assumption)
      | (apply init_same; assumption)
      | (apply UpdateStateSomeMonotone (P := Expression); rotate_left 2; assumption;
         rotate_right 2; decide; store_lookup)
      | (apply InitStateSomeMonotone (P := Expression); rotate_left; assumption; rotate_right;
         store_lookup))

/-- `core_eval` proves `Expression.eval f σ e = some (SemValue.ofInt _ ?a)` or
    `… = some (SemValue.ofBool _ ?p)`, finding `?a` or `?p`, by the shape of `e`. -/
local syntax "core_eval" : tactic
local macro_rules
  | `(tactic| core_eval) => `(tactic| first
      | apply eval_intConst
      | (apply eval_fvar_int; store_lookup)
      | (apply eval_intAdd' <;> first | assumption | core_eval)
      | (apply eval_intSub' <;> first | assumption | core_eval)
      | (apply eval_intLt' <;> first | assumption | core_eval)
      | (apply eval_intLe' <;> first | assumption | core_eval)
      | (apply eval_intGt' <;> first | assumption | core_eval)
      | (apply eval_intGe' <;> first | assumption | core_eval)
      | (apply eval_boolNot' <;> first | assumption | core_eval)
      | (apply eval_eqInt <;> core_eval))

/-- `wp_hyp h` turns the hypothesis `h` of a generated condition into a fact about Lean
    integers, when it is one of: the factory equation, an expression assumed to hold or not to
    hold, the value an assignment writes, the value a `havoc` gives, the type of a parameter. -/
local macro "wp_hyp" h:ident : tactic => `(tactic| first
  | (replace $h:ident := builtins_of_factory $h)
  | (replace $h:ident := of_tt (by core_eval) $h)
  | (replace $h:ident := of_ff (by core_eval) $h)
  | (replace $h:ident := val_eq (by core_eval) $h; subst $h:ident)
  | (replace $h:ident := int_of_havoc (by store_lookup) $h; obtain ⟨_, $h:ident⟩ := $h:ident;
     subst $h:ident)
  | (replace $h:ident := int_of_typed (by assumption) $h; obtain ⟨_, $h:ident⟩ := $h:ident)
  | skip)

/-- `wp_auto` walks a generated condition: it translates each hypothesis as it introduces it,
    splits each conjunction, and turns each evaluation that is owed into a Boolean of Lean. -/
local macro "wp_auto" : tactic => `(tactic| repeat' first
  | (intro h; wp_hyp h)
  | (refine ⟨?_, ?_⟩)
  | (apply to_tt; core_eval))

/-- `wp_arith` closes the goals `wp_auto` leaves, which are comparisons of Lean integers under
    `decide`, by linear arithmetic. -/
local macro "wp_arith" : tactic => `(tactic| all_goals
  (simp only [decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_true'] at * <;> omega))

/-! ## Tactics for the tests of failures -/

open Lean Elab Tactic in
/-- `fails_after (stmt) by t₁ then t₂` succeeds when `t₁` succeeds on a goal `stmt`, leaving at
    least one goal, and `t₂` then fails. It restores the proof state, so nothing is admitted:
    a test that the first steps work and the last one does not. -/
local elab "fails_after " "(" stmt:term ")" " by " t1:tacticSeq " then " t2:tacticSeq : tactic => do
  let saved ← saveState
  let goal ← Meta.mkFreshExprSyntheticOpaqueMVar (← Term.elabType stmt)
  setGoals [goal.mvarId!]
  evalTactic t1
  if (← getUnsolvedGoals).isEmpty then
    throwError "fails_after: the first steps closed the goal"
  let failed ← try
      Term.withoutErrToSorry <| withoutRecover <| evalTactic t2
      pure false
    catch _ => pure true
  saved.restore
  unless failed do
    throwError "fails_after: the last step succeeded"

open Lean Elab Tactic in
/-- `fails_with_prefix "msg" t` succeeds when `t` fails with an error message that starts with
    `msg`. It restores the proof state. -/
local elab "fails_with_prefix " msg:str t:tacticSeq : tactic => do
  let saved ← saveState
  let got ← try
      Term.withoutErrToSorry <| withoutRecover <| evalTactic t
      pure none
    catch ex => pure (some (← ex.toMessageData.toString))
  saved.restore
  match got with
  | none => throwError "fails_with_prefix: the tactic succeeded"
  | some text =>
    unless text.startsWith msg.getString do
      throwError "fails_with_prefix: the tactic failed with another message: {text}"

/-! ## The programs -/

private def pgm : StrataDDM.Program :=
#strata
program Core;

procedure Inc(x : int, out y : int)
spec {
  requires int.ge(x, 0);
  ensures int.gt(y, 0);
}
{
  y := int.add(x, 1);
};

procedure Pos(out y : int)
spec {
  ensures int.gt(y, 0);
}
{
  y := 1;
};

procedure Use(out b : int)
spec {
  ensures int.gt(b, 0);
}
{
  call Pos(out b);
};

procedure Clamp(x : int, out r : int)
spec {
  ensures int.ge(r, 0);
}
{
  done: {
    if (int.ge(x, 0)) {
      r := x;
      exit done;
    } else {
      r := 0;
    }
  }
};

procedure Early(x : int, out r : int)
spec {
  ensures int.ge(r, 0);
}
{
  done: {
    if (int.ge(x, 0)) {
      r := x;
      exit done;
    }
    r := 0;
  }
};

procedure Covered(x : int)
{
  cover [c]: int.ge(x, 0);
};

procedure Pick(out r : int)
spec {
  ensures int.gt(r, 0);
}
{
  var t : int;
  if * {
    t := 1;
  } else {
    t := 2;
  }
  assert [positive]: int.gt(t, 0);
  r := t;
};

procedure Reuse(x : int, out r : int)
{
  if (int.ge(x, 0)) {
    var t : int;
    r := t;
  } else {
    r := 0;
  }
  var t : int;
  r := t;
};

procedure CountUp(n : int, out i : int)
spec {
  requires int.ge(n, 0);
  ensures i == n;
}
{
  i := 0;
  while (int.lt(i, n))
    invariant int.le(i, n)
  {
    i := int.add(i, 1);
  }
};

procedure Bump(inout c : int)
spec {
  ensures int.gt(c, old(c));
}
{
  c := int.add(c, 1);
};

procedure Free(out y : int)
spec {
  free ensures int.gt(y, 100);
  ensures int.gt(y, 0);
}
{
  y := 1;
};

procedure Id<T>(x : T, out y : T)
spec {
  ensures y == x;
}
{
  y := x;
};

procedure Abs(n : int, out r : int)
spec {
  ensures int.ge(r, n);
};

procedure Wrong(x : int, out y : int)
spec {
  ensures int.gt(y, x);
}
{
  y := int.sub(x, 1);
};
#end

/-- A program that declares a function and an axiom before its procedure. -/
private def pgmDecls : StrataDDM.Program :=
#strata
program Core;

function limit() : int;
axiom [limit_pos]: int.gt(limit, 0);

procedure Next(x : int, out y : int)
spec {
  ensures int.gt(y, x);
}
{
  y := int.add(x, 1);
};
#end

/-- A program with a procedure whose body is a control-flow graph, which the pipeline's
    transforms refuse. -/
private def pgmCfg : StrataDDM.Program :=
#strata
program Core;

procedure Graph(out y : int)
cfg entry {
  entry: {
    y := 1;
    return;
  }
};
#end

/-- A program whose procedure declares a variable under the name of its input, which the
    pipeline's type checker refuses. -/
private def pgmShadow : StrataDDM.Program :=
#strata
program Core;

procedure Shadow(x : int, out r : int)
spec {
  ensures int.ge(x, 0);
}
{
  var x : int := 1;
  r := x;
};
#end

/-! ## An assignment -/

/-- **`Inc` meets its contract after the transforms.** -/
theorem inc_meets_contract : ContractAfterTransforms pgm "Inc" := by
  gen_hoare_vcs
  wp_auto
  wp_arith

/-! ## A call -/

/-- **`Pos` meets its contract after the transforms.** -/
theorem pos_meets_contract : ContractAfterTransforms pgm "Pos" := by
  gen_hoare_vcs
  wp_auto
  wp_arith

/-- **`Use` meets its contract after the transforms.** The transforms replace
    `call Pos(out b)` by a `havoc` of `b` and the assumption of `Pos`'s postcondition on it. -/
theorem use_meets_contract : ContractAfterTransforms pgm "Use" := by
  gen_hoare_vcs
  wp_auto
  wp_arith

/-! ## An `if` in a block, with an `exit` -/

/-- **`Clamp` meets its contract after the transforms.** -/
theorem clamp_meets_contract : ContractAfterTransforms pgm "Clamp" := by
  gen_hoare_vcs
  wp_auto
  wp_arith

/-! ## A declaration without a value, a nondeterministic choice and an `assert` -/

/-- **`Pick` meets its contract after the transforms.** The transforms declare a fresh Boolean
    variable without a value and branch on it; each branch then owes the `assert` and the
    postcondition. -/
theorem pick_meets_contract : ContractAfterTransforms pgm "Pick" := by
  gen_hoare_vcs
  wp_auto
  wp_arith

/-! ## A loop -/

/-- **`CountUp` meets its contract after the transforms.** The transforms replace the loop by
    the checks of its invariant: it holds at entry, an arbitrary iteration keeps it, and with
    the negated guard it gives the postcondition. -/
theorem countUp_meets_contract : ContractAfterTransforms pgm "CountUp" := by
  gen_hoare_vcs
  wp_auto
  wp_arith

/-! ## An `inout` parameter and its value at entry -/

/-- **`Bump` meets its contract after the transforms.** At entry `old c` holds what `c` holds. -/
theorem bump_meets_contract : ContractAfterTransforms pgm "Bump" := by
  gen_hoare_vcs
  intro ρ hF hwf hc _ hold
  obtain ⟨k, hk⟩ := int_of_typed hwf hc
  have hold : ρ.store ⟨"old c", ()⟩ = some (SemValue.ofInt ρ.factory.model.tcInterp k) :=
    (hold ⟨"c", ()⟩ (by decide)).trans hk
  replace hF := builtins_of_factory hF
  wp_auto
  wp_arith

/-! ## A `free ensures` clause -/

/-- **`Free` meets its contract after the transforms.** The body does not establish the
    `free ensures` clause `y > 100`, and the contract does not owe it. -/
theorem free_meets_contract : ContractAfterTransforms pgm "Free" := by
  gen_hoare_vcs
  wp_auto
  wp_arith

/-! ## A type parameter -/

/-- **`Id` meets its contract after the transforms.** The transforms replace the type parameter
    by an opaque type; the assignment copies the value of `x`, whatever it is. -/
theorem id_meets_contract : ContractAfterTransforms pgm "Id" := by
  gen_hoare_vcs
  intro ρ _ hwf _ _ _ _ v σ' hev hup
  have hx : ρ.store ⟨"x", ()⟩ = some v := (eval_fvar_of_wellFormedStore hwf).symm.trans hev
  have hv := hwf _ _ hx
  exact eval_eq_true ρ.factory (eval_fvar ρ.factory (upd_same hup) hv)
    (eval_fvar ρ.factory (UpdateStateSomeMonotone (by decide) hx hup) hv)

/-! ## A program with a function and an axiom -/

/-- **`Next` meets its contract after the transforms.** The factory of `Next` holds the declared
    function `limit` beside the built-in operators. -/
theorem next_meets_contract : ContractAfterTransforms pgmDecls "Next" := by
  gen_hoare_vcs
  wp_auto
  wp_arith

/-! ## A contract that does not hold -/

/-- The condition generated for `Wrong`, whose body writes `x - 1` to `y` and whose
    postcondition asks `y > x`: the tactic states it and the walk translates it, and what is
    left is `k - 1 > k` (the `refine` checks that every goal left has this form, for one `k`),
    which linear arithmetic refuses. -/
example : True := by
  fails_after (ContractAfterTransforms pgm "Wrong") by
    gen_hoare_vcs
    wp_auto
    all_goals refine (fun (k : Int) (h : decide (k - 1 > k) = true) => h) _ ?_
  then
    wp_arith
  trivial

/-! ## The axioms the theorems depend on

The theorems of the logic use no axiom beyond Lean's. A theorem proved through `gen_hoare_vcs`
also depends on the axiom of one compiled evaluation: the check that the term the tactic wrote
is the transforms' output and that the procedure is in the fragment. -/

/--
info: 'Core.Logic.HoareWP.contractTriple_of_wp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms contractTriple_of_wp

/--
info: 'Core.Logic.HoareWP.wpBlock_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wpBlock_sound

/--
info: 'Core.Logic.HoareWP.contractAfterTransforms_of_wp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms contractAfterTransforms_of_wp

/--
info: 'Strata.HoareWPTest.inc_meets_contract' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 inc_meets_contract._native.gen_hoare_vcs.ax_1_5]
-/
#guard_msgs (whitespace := lax) in
#print axioms inc_meets_contract

/-! ## Procedures outside the fragment -/

/--
error: gen_hoare_vcs: the transformed body of 'Early' has an `exit` that statements follow
-/
#guard_msgs in
example : ContractAfterTransforms pgm "Early" := by
  gen_hoare_vcs

/--
error: gen_hoare_vcs: the transformed body of 'Covered' has a `cover`
-/
#guard_msgs in
example : ContractAfterTransforms pgm "Covered" := by
  gen_hoare_vcs

/--
error: gen_hoare_vcs: the transformed body of 'Reuse' has a name that a branch declares and a
later statement mentions
-/
#guard_msgs (whitespace := lax) in
example : ContractAfterTransforms pgm "Reuse" := by
  gen_hoare_vcs

/--
error: gen_hoare_vcs: the transformed program has no procedure named 'Missing'
-/
#guard_msgs in
example : ContractAfterTransforms pgm "Missing" := by
  gen_hoare_vcs

/--
error: gen_hoare_vcs: procedure 'Abs' has no body
-/
#guard_msgs in
example : ContractAfterTransforms pgm "Abs" := by
  gen_hoare_vcs

/-- A type declaration in a body, which `MonomorphizeFunctions` refuses. -/
private def pgmTyped : StrataDDM.Program :=
#strata
program Core;

procedure Typed()
{
  type T;
  var a : T;
};
#end

/--
error: gen_hoare_vcs: the transforms failed: MonomorphizeFunctions: procedure 'Typed' declares the
type 'T' in its body; types declared in a procedure body are not supported
-/
#guard_msgs (whitespace := lax) in
example : ContractAfterTransforms pgmTyped "Typed" := by
  gen_hoare_vcs

/-- A name that a block declares and a statement after the block declares again. -/
private def pgmOutside : StrataDDM.Program :=
#strata
program Core;

procedure BlockReuse(out r : int)
{
  b: {
    var t : int;
    r := t;
  }
  var t : int;
  r := t;
};
#end

/--
error: gen_hoare_vcs: the transformed body of 'BlockReuse' has a name that a block declares and a
later statement mentions
-/
#guard_msgs (whitespace := lax) in
example : ContractAfterTransforms pgmOutside "BlockReuse" := by
  gen_hoare_vcs

/-- A goal of another form is refused. -/
example : True := by
  fails_with_prefix "gen_hoare_vcs: expected a goal `ContractAfterTransforms pgm procName`"
    gen_hoare_vcs
  trivial

/-! ## Programs the transforms refuse

The transforms run on the whole program and fail on a procedure with a control-flow graph as
its body and on a program that does not type check. The tactic reports their message. Three of
its own messages therefore cannot be reached through the pipeline: a CFG body, a contract
clause that is not a `bool`, and a postcondition that reads a name the body declares (the type
checker refuses a declaration under a name in scope). A fourth, type parameters, cannot be
reached because the transforms replace them (`Id` above), and neither can the reasons "a call",
"a loop" and "a nondeterministic guard", whose constructs the transforms remove. `accepts`
checks all of these again, because `contractTriple_of_wp` needs them of any program. -/

example : True := by
  fails_with_prefix "gen_hoare_vcs: the transforms failed"
    (have : ContractAfterTransforms pgmCfg "Graph" := by gen_hoare_vcs)
  trivial

example : True := by
  fails_with_prefix "gen_hoare_vcs: the transforms failed"
    (have : ContractAfterTransforms pgmShadow "Shadow" := by gen_hoare_vcs)
  trivial

/-! ## The transform phases are the verifier's

`transformPhases` is written as the two lists of phases the verifier's default order starts
with. The guard compares its phase names with those of `Core.corePipelinePhases`, the
verifier's default order, before the declaration phase, where VC generation begins: when the
verifier gains or loses a phase there, the guard fails until `transformPhases` follows. -/

#guard transformPhases.map (·.phase.name) ==
  (Core.corePipelinePhases.map (·.phase.name)).takeWhile
    (· != Core.declObligationsPipelinePhase.phase.name)

end Strata.HoareWPTest
