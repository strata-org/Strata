/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core.Verifier
meta import Strata.Languages.Core.ProgramEval
meta import Strata.Languages.Core.InterpreterEval
meta import Strata.Languages.Core.ProgramEvalM
import StrataDDM.Integration.Lean.HashCommands

/-! # `EvalM` on equalities of identical terms that do not reduce

`u` and `p` are functions with neither a body nor a concrete evaluator, so `LExpr.eval` leaves
a call of either on fuel-stable arguments as it is, with the fuel-stable result `.stuck`; so it
does with an `if` whose condition and branches are fuel-stable and whose condition is not a
literal. An equality of two syntactically identical fuel-stable sides is decided `true` (`Same`,
`SameAfterEval`, `Nested`, `IteStuck`). An equality whose sides differ is not decided (`Diff`),
nor is one whose sides are identical but not fuel-stable (`IteOpen`: the condition `u(1) == 0`
is not decided, so the `if` is not `.stuck`). At low fuel, the sides of an equality may not be
fully evaluated yet: `LExpr.eval` then gives the decided equality `.value false`, which `EvalM`
does not take, and the fuel-stable `.value true` once the fuel suffices (`flagAt`). The statement
interpreter's bounded evaluator (`Core.evalBounded`), which takes only `.value true`, decides
`u(1) == u(1)` `true` the same way (`boundedAt`). -/

meta section

namespace InterpreterEvalStuckEqTest

open Core Lambda Imperative Strata

private def program :=
#strata
program Core;
function u(x : int) : int;
function p(x : int) : bool;
inline function g(x : int) : int { int.add(x, 1) }
procedure Same(out r : bool)
{
  r := u(1) == u(1);
};
procedure SameAfterEval(out r : bool)
{
  var y : int := 0;
  r := u(int.add(y, 1)) == u(1);
};
procedure Nested(out r : bool)
{
  r := u(u(1)) == u(u(1));
};
procedure IteStuck(out r : bool)
{
  r := (if p(1) then u(2) else 3) == (if p(1) then u(2) else 3);
};
procedure Diff(out r : bool)
{
  r := u(1) == u(2);
};
procedure IteOpen(out r : bool)
{
  r := (if u(1) == 0 then 1 else 2) == (if u(1) == 0 then 1 else 2);
};
#end

/-- `program`, translated and type checked. -/
private def prog : Core.Program :=
  let (cst, _) := TransM.run Inhabited.default (translateProgram program)
  match Core.typeCheck { VerifyOptions.default with verbose := .quiet } cst with
  | .ok p => p
  | .error _ => { decls := [] }

/-- The procedure table of `prog`. -/
private def π : String → Option Procedure := fun n => Program.Procedure.find? prog ⟨n, ()⟩

/-- The factory of `prog`: Core's built-in functions and those of its functions. -/
private def factory : Lambda.Factory CoreLParams :=
  match prog.run with
  | .ok E => E.exprEnv.config.factory
  | .error _ => Core.Factory

/-- The output `r`. -/
private def r : CoreIdent := ⟨"r", ()⟩

/-- The value of `r` after `EvalM` runs the body of the procedure `n` from the store
    `r ↦ false`, or the halt it stopped with. -/
private def run (n : String) : String :=
  match (π n).map Procedure.body with
  | some (.structured ss _) =>
    let env : IEnv Expression :=
      { store := .ofStore (fun x => if x == r then some (.boolConst default false) else none),
        factory := factory }
    match runCoreEvalWith π (EvalOpts.ofFuel 100) 100 (.stmts ss env) with
    | (.ok c, _) => toString ((c.getEnv.store.get r).map (Std.format ·))
    | (.error h, _) => h.describe
  | _ => "no structured body"

/-- info: "(some true)" -/
#guard_msgs in #eval run "Same"

/-- info: "(some true)" -/
#guard_msgs in #eval run "SameAfterEval"

/-- info: "(some true)" -/
#guard_msgs in #eval run "Nested"

/-- info: "(some true)" -/
#guard_msgs in #eval run "IteStuck"

/-- info: "an expression did not evaluate" -/
#guard_msgs in #eval run "Diff"

/-- info: "an expression did not evaluate" -/
#guard_msgs in #eval run "IteOpen"

/-- The call `f(a)` of the function `f` of `prog`. -/
private def call (f : String) (a : Expression.Expr) : Expression.Expr :=
  .app default (.op default ⟨f, ()⟩ (some (.arrow .int .int))) a

/-- The result flag of `LExpr.eval` at fuel `n` on `u(g(1)) == u(g(1))`, with no variable
    values. -/
private def flagAt (n : Nat) : String :=
  let side := call "u" (call "g" (.intConst default 1))
  let env : Lambda.Env CoreLParams := fun _ => none
  match (LExpr.eval n factory env (.eq default side side)).snd with
  | .value b => s!"value {b}"
  | .stuck => "stuck"
  | .nonvalue => "nonvalue"
  | .outOfFuel => "outOfFuel"

/-- info: "value false" -/
#guard_msgs in #eval flagAt 1

/-- info: "value true" -/
#guard_msgs in #eval flagAt 10

/-- The statement interpreter's bounded evaluator (`Core.evalBounded`) at fuel `n` on
    `u(1) == u(1)`, with no variable values: it decides the equality of the two identical
    fuel-stable sides `true` once the fuel suffices, and gives no value below it. -/
private def boundedAt (n : Nat) : String :=
  let side := call "u" (.intConst default 1)
  toString ((Core.evalBounded n factory (fun _ => none) (.eq default side side)).map (Std.format ·))

/-- info: "none" -/
#guard_msgs in #eval boundedAt 1

/-- info: "(some true)" -/
#guard_msgs in #eval boundedAt 10

end InterpreterEvalStuckEqTest

end
