/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import Strata.Languages.Core.Verifier
import Strata.Languages.Core
import Strata.MetaVerifier

/-! # When a lifted counterexample is reported as confirmed

Under `--cel-mode gating` a solver's counterexample is reported failing (`❌`) only when the lift
gives a `Fail` outcome that confirms it, and the run establishes the premises of the end-to-end
soundness theorem and of a claim made without replay (`VCResult.liftDemotion?`); otherwise the
result is unknown (`❓`).

* **The chain is not empty:** on the default pipeline, for each VC generator, the lift of a
  failing assertion gives a `Fail` outcome.
* **Lemmas:** under each VC generator, a lemma's counterexample is confirmed when the pipeline
  leaves the lemma as type checking gives it, or when the lemma as declared evaluates to false under
  the counterexample's valuation (`l_const` and `l_fold`, which `simplify` folds; `l_idf`, which
  monomorphization rewrites); it is unknown otherwise (`l_poly`, whose type parameter
  `genOpaqueTypeParams` replaces by an opaque type: the valuation's values of that type are not
  values of the declared lemma's type parameter). A true lemma is proved. Evaluation reads the
  declared lemma's variables only through the valuation of the variables of the same base name
  (`mapLemmaValuation`): a renamed variable is unbound.
* **Termination checks:** the termination lemmas `termCheck` generates are lemmas: under each VC
  generator a false decrease or lower bound is confirmed, and true ones are proved.
* **Premises:** `liftDemotion?` reports a claim made without replay whose valuation leaves a
  free variable of the goal unbound.
-/

namespace Strata.CounterexampleLiftGuardsTest

/-- One failing assertion. -/
private def failPgm :=
#strata
program Core;
procedure P(x : int)
{
  assert [pos]: int.gt(x, 0);
};
#end

/-- False lemmas that the pipeline keeps (`l_false`), folds (`l_const`, `l_fold`: `simplify`),
    monomorphizes (`l_idf`) or gives an opaque type (`l_poly`: `genOpaqueTypeParams`), and a
    true one. -/
private def lemmaPgm :=
#strata
program Core;
function idf<T>(x : T) : T { x }
lemma [l_false]: forall x : int :: int.gt(x, 0);
lemma [l_const]: int.gt(1, 2);
lemma [l_fold]: forall x : int :: int.gt(x, int.add(1, 1));
lemma [l_idf]: forall x : int :: int.gt(idf(x), 0);
lemma [l_poly] <a>: forall x : a, y : a :: x == y;
lemma [l_true]: forall x : int :: int.ge(int.mul(x, x), 0);
#end

/-- A false ground lemma and a false lemma with a variable. -/
private def groundPgm :=
#strata
program Core;
lemma [lc]: int.gt(1, 2);
lemma [li]: forall x : int :: int.gt(x, 0);
#end

/-- A false lemma over an uninterpreted type that `simplify` folds: its counterexample's values
    are anonymous values of `S`, which the declaring program's factory gets as the lift's does
    (`VCResult.anonFactory`). -/
private def anonLemmaPgm :=
#strata
program Core;
type S;
lemma [l]: forall x : S, y : S :: x == y || int.gt(int.add(1, 1), 3);
#end

/-- Each obligation of `pgm` under `--cel-mode gating` and the VC generator `v`: its verdict and
    whether the lift gave a `Fail` outcome. -/
private def report (pgm : StrataDDM.SourcedProgram) (v : Core.VCGenMode) : IO Unit := do
  let opts := { Core.VerifyOptions.quiet with vcgen := v, celMode := .gating }
  let rs ← Core.verify pgm (options := opts)
  for r in rs do
    let fail := match r.reconstruction with
      | .reconstructed o => o.isFail
      | .reconstructedCFG o => o.isFail
      | .pending _ => false
    let verdict := match r.outcome with
      | .ok o => o.emoji r.obligation.property opts.checkLevel opts.checkMode
      | .error _ => "error"
    IO.println s!"{repr v} {r.obligation.label}: {verdict}, Fail outcome: {fail}"

/--
info: Core.VCGenMode.symbolic pos: ❌, Fail outcome: true
Core.VCGenMode.wp pos: ❌, Fail outcome: true
-/
#guard_msgs in
#eval do
  report failPgm .symbolic
  report failPgm .wp

/--
info:

Obligation l_const: failed!

Result obtained during evaluation.
Core.VCGenMode.wp l_false: ❌, Fail outcome: true
Core.VCGenMode.wp l_const: ❌, Fail outcome: true
Core.VCGenMode.wp l_fold: ❌, Fail outcome: true
Core.VCGenMode.wp l_idf: ❌, Fail outcome: true
Core.VCGenMode.wp l_poly: ❓, Fail outcome: true
Core.VCGenMode.wp l_true: ✅, Fail outcome: false
-/
#guard_msgs in
#eval report lemmaPgm .wp

/--
info:

Obligation l_const: failed!

Result obtained during evaluation.
Core.VCGenMode.symbolic l_false: ❌, Fail outcome: true
Core.VCGenMode.symbolic l_const: ❌, Fail outcome: true
Core.VCGenMode.symbolic l_fold: ❌, Fail outcome: true
Core.VCGenMode.symbolic l_idf: ❌, Fail outcome: true
Core.VCGenMode.symbolic l_poly: ❓, Fail outcome: true
Core.VCGenMode.symbolic l_true: ✅, Fail outcome: false
-/
#guard_msgs in
#eval report lemmaPgm .symbolic

/--
info: Core.VCGenMode.wp l: ❌, Fail outcome: true
Core.VCGenMode.symbolic l: ❌, Fail outcome: true
-/
#guard_msgs in
#eval do
  report anonLemmaPgm .wp
  report anonLemmaPgm .symbolic

/-! Under each VC generator a false lemma is confirmed through the lemma's declaration check. -/

/--
info:

Obligation lc: failed!

Result obtained during evaluation.
Core.VCGenMode.symbolic lc: ❌, Fail outcome: true
Core.VCGenMode.symbolic li: ❌, Fail outcome: true


Obligation lc: failed!

Result obtained during evaluation.
Core.VCGenMode.wp lc: ❌, Fail outcome: true
Core.VCGenMode.wp li: ❌, Fail outcome: true
-/
#guard_msgs in
#eval do
  report groundPgm .symbolic
  report groundPgm .wp

/-! ## Termination checks -/

/-- A recursive function whose measure `x` neither decreases at the recursive call
    (`f_terminates_1`) nor is known to be non-negative (`f_terminates_0`), next to a failing
    assertion. Both termination checks are confirmed failures under both vcgens. The assertion
    `t` does not apply `f`, but `f` is declared before `P` and the run does not prove its
    termination, so `t` is not confirmed (`VCResults.demoteUnprovedTermination`), although its
    lift gives a `Fail` outcome. -/
private def nonTermPgm :=
#strata
program Core;
rec function f (x : int) : int
  decreases x
{
  int.add(f(x), 1)
};
procedure P(y : int)
{
  assert [t]: int.gt(y, 0);
};
#end

/-- A terminating recursive function: its measure `k` decreases and stays non-negative at both
    recursive calls. -/
private def fibPgm :=
#strata
program Core;
rec function fib (k : int) : int
  decreases k
{
  if int.le(k, 1) then k else int.add(fib(int.sub(k, 1)), fib(int.sub(k, 2)))
};
#end

/--
info: Core.VCGenMode.symbolic f_terminates_0: ❌, Fail outcome: true
Core.VCGenMode.symbolic f_terminates_1: ❌, Fail outcome: true
Core.VCGenMode.symbolic t: ❓, Fail outcome: true
Core.VCGenMode.wp f_terminates_0: ❌, Fail outcome: true
Core.VCGenMode.wp f_terminates_1: ❌, Fail outcome: true
Core.VCGenMode.wp t: ❓, Fail outcome: true
-/
#guard_msgs in
#eval do
  report nonTermPgm .symbolic
  report nonTermPgm .wp

/--
info: Core.VCGenMode.symbolic fib_terminates_0: ✅, Fail outcome: false
Core.VCGenMode.symbolic fib_terminates_1: ✅, Fail outcome: false
Core.VCGenMode.symbolic fib_terminates_2: ✅, Fail outcome: false
Core.VCGenMode.symbolic fib_terminates_3: ✅, Fail outcome: false
Core.VCGenMode.wp fib_terminates_0: ✅, Fail outcome: false
Core.VCGenMode.wp fib_terminates_1: ✅, Fail outcome: false
Core.VCGenMode.wp fib_terminates_2: ✅, Fail outcome: false
Core.VCGenMode.wp fib_terminates_3: ✅, Fail outcome: false
-/
#guard_msgs in
#eval do
  report fibPgm .symbolic
  report fibPgm .wp

/-! ## The premises `liftDemotion?` checks

The obligation `x == 6` after `var x := 5` is judged genuine at a fuel under any valuation, since
its assumption defines `x`; a valuation that does not bind `x` leaves a free variable of the
goal unbound, so a claim made without replay from it is demoted. -/

open _root_.Core _root_.Imperative _root_.Lambda in
/-- The free variable `x`, annotated `int`. -/
private def xInt : Expression.Expr := .read coreLoc "x" (some .int)

open _root_.Core _root_.Imperative in
/-- The goal `x == 6`. -/
private def goal : Expression.Expr := .eq coreLoc xInt (.intConst coreLoc 6)

open _root_.Core _root_.Imperative in
/-- The obligation unit `var x := 5; assert [g]: x == 6`. -/
private def body : List Statement :=
  [Statement.init "x" (.forAll [] .int) (.det (.intConst coreLoc 5)) .empty,
   Statement.assert "g" goal .empty]

open _root_.Core _root_.Imperative in
/-- The obligation `x == 6` under the definition `x := 5`. -/
private def lob : ProofObligation Expression :=
  { label := "g", property := .assert,
    assumptions := [[.varDecl "x" (.forAll [] .int) (.det (.intConst coreLoc 5))]],
    obligation := goal, metadata := .empty }

open _root_.Core _root_.Imperative in
/-- The result pending with the valuation `σ`, judged genuine, for the obligation `lob`,
    extracted from `body`, the body of a procedure `P`, with `work` steps for the lift. -/
private def pending (σ : RStore Expression) (work : Nat := defaultLiftWorkBudget) : VCResult :=
  { obligation := lob, outcome := .error (.encoding "unused"), liftStageWorkLeft := work,
    reconstruction := .pending (some (σ, .genuine,
      { procName := "P", entryStatements := body, targetLabel := "g", events := [] }, lob)) }

open _root_.Core _root_.Imperative in
/-- The reason `liftDemotion?` gives for `pending σ work` from the VC check the lift runs on
    it (`extractedFuel` from `work` steps), and the steps that check leaves. -/
private def reasonFrom (σ : RStore Expression) (work : Nat := defaultLiftWorkBudget) :
    Option String × Nat :=
  let checked := @extractedFuel ⟨work⟩ Core.Factory σ .genuine lob
  (((pending σ work).liftDemotion? [] LemmaCheck.none checked).map (·.text), checked.2)

open _root_.Core _root_.Imperative in
/-- The reason `liftDemotion?` gives for `pending σ`. -/
private def reason (σ : RStore Expression) : Option String := (reasonFrom σ).1

open _root_.Core _root_.Imperative _root_.Lambda in
/-- The valuation binding `x` to `5`. -/
private def bound : RStore Expression := fun n =>
  if n.name == "x" then some (.intConst coreLoc 5) else none

/-- info: none -/
#guard_msgs in
#eval reason bound

/-- info: some "a claim without replay leaves a free variable of the goal unbound" -/
#guard_msgs in
#eval reason (fun _ => none)

/-! The check of the no-replay claim with a valuation that leaves `x` unbound needs 4 steps. With
fewer it runs out, which decides nothing: the result is demoted with the work-budget reason, never
left undemoted. -/

/-- info: [(some "the replay ran out of its work budget (3 steps)", 0),
  (some "a claim without replay leaves a free variable of the goal unbound", 0),
  (some "a claim without replay leaves a free variable of the goal unbound", 96)] -/
#guard_msgs in
#eval [3, 4, 100].map fun w => reasonFrom (fun _ => none) w

/-! ## The valuation a declared lemma is evaluated under

The declared lemma `y > 0` (its variable `y@1`) is checked under the valuation of a rewritten
obligation `x > 0` (its variable `x@1`, bound to `0`). A variable takes the value of the
rewritten obligation's variable of the same base name: under a rename (`x` for `y`) it is
unbound and the check cannot validate; with the same base name (`x@3`) it is bound and the
check finds the declared lemma false. -/

open _root_.Core _root_.Imperative _root_.Lambda in
/-- The obligation `v > 0` on the `int` variable named `v`. -/
private def gtZero (v : String) : ProofObligation Expression :=
  { label := "l", property := .assert, assumptions := [],
    obligation := .app coreLoc (.app coreLoc (.op coreLoc "Int.Gt"
        (some (.arrow .int (.arrow .int .bool)))) (.read coreLoc ⟨v, ()⟩ (some .int)))
      (.intConst coreLoc 0),
    metadata := .empty }

open _root_.Core _root_.Imperative _root_.Lambda in
/-- The verdict of the bounded check of `gtZero declared` under the valuation `x@1 ↦ 0` of
    `gtZero "x@1"` mapped to its variables. -/
private def declaredVerdict (declared : String) : String :=
  let σ : RStore Expression := fun n => if n.name == "x@1" then some (.intConst coreLoc 0)
    else none
  (valuationObligationCheck' (P := Expression) (.runtime (evalBounded vcCheckDefaultFuel))
    Core.Factory (mapLemmaValuation Core.Factory (gtZero declared) (gtZero "x@1") σ).get
    (gtZero declared) true).describe

/-- info: "can't-validate: goal did not reduce to a boolean" -/
#guard_msgs in
#eval declaredVerdict "y@1"

/-- info: "genuine" -/
#guard_msgs in
#eval declaredVerdict "x@3"

end Strata.CounterexampleLiftGuardsTest
