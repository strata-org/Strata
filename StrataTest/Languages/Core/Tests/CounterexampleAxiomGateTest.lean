/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
meta import Strata.Languages.Core.SarifOutput
import StrataDDM.Integration.Lean.HashCommands

/-! # The replay does not confirm a counterexample that may violate a program fact

The replay of a counterexample runs the body of the obligation's procedure: it reads none of the
program's axioms, which every obligation assumes, and evaluates a function only by its body or
concrete evaluator. A `Fail` outcome therefore confirms a counterexample only under the rule of
`liftConfirmsOf`: the program declares no axiom or `distinct` fact, or the model satisfies the
whole extracted obligation. Each program below declares an axiom, and a model the solver may
return violates it. The rows printed are those where the solver gives a model, so that the gate
runs (`reportOn`); under `--cel-mode gating`, z3 and cvc5, both vcgens and every axiom pruning
mode, none of them is `❌ fail` or a reached cover, and no SARIF counterexample status is
`genuine`:
- `oneValue` (an axiom giving `T` one value: `same` holds, `diff` is unreachable),
- `axFalse` (`axiom false`; the solver gives a model only under precise pruning, which drops the
  axiom),
- `fAxiom` (an uninterpreted function an axiom fixes: `one` fails in every model, as under `off`
  it is `❓ unknown`, since the replay cannot evaluate `f`),
- `declining` (an application whose concrete evaluator declines, under an axiom fixing it).
`recDef` pins that an inconsistent recursive definition is reported by its own termination
obligations (`❌ fail` under `off` and under `gating`, with each vcgen), and that an unrelated
failing check is `❌ fail` under `off` and `❓ unknown` under `gating`, since the run does not
prove the definition's termination (`VCResults.demoteUnprovedTermination`). -/

meta section

namespace Strata.CounterexampleAxiomGateTest

/-- A program whose axiom makes `same` hold and `diff` unreachable. -/
private def oneValue :=
#strata
program Core;
type T;
const k : T;
axiom [onlyk]: forall a : T :: a == k;
procedure Q(x : T, y : T)
{
  assert [same]: x == y;
  cover [diff]: x != y;
};
#end

/-- The verdicts of `pgm` under `--cel-mode gating`, and its SARIF counterexample statuses
    under `--cel-mode advisory`, for the solver `solver` and the axiom pruning `pruning`, under
    each vcgen where some result carries a model (a SARIF status other than `none`). Each run
    is in the default order without contextual rewriting (`pipelineWithoutContextualRewrite`),
    so that every check reaches the solver: contextual rewriting would prove `two` from
    `axiom false`. -/
private def reportOn (pgm : StrataDDM.SourcedProgram) (solver : String)
    (pruning : Core.IrrelevantAxiomsMode) : IO Unit := do
  for v in [Core.VCGenMode.symbolic, .wp] do
    let base := { Core.VerifyOptions.quiet with
      vcgen := v, solver := solver, removeIrrelevantAxioms := pruning }
    let run (o : Core.VerifyOptions) := do
      Core.verify pgm (options := o)
        (pipeline := some (← IO.ofExcept (Strata.Core.pipelineWithoutContextualRewrite o)))
    let gated ← run { base with celMode := some .gating }
    let advisory ← run { base with celMode := some .advisory, outputSarif := true }
    let statuses := advisory.toList.map fun (r : Core.VCResult) =>
      s!"{r.obligation.label} {(r.sourceCounterexampleProperties.map (·.1)).getD "none"}"
    if advisory.all (·.sourceCounterexampleProperties.isNone) then continue
    IO.println s!"{solver} {repr pruning} {repr v}: {gated.toList.map fun (r : Core.VCResult) =>
      s!"{r.obligation.label} {r.formatOutcome}"} sarif {statuses}"

/-- An axiom that makes every check unreachable: `two` never fails and `reach` is never
    reached. The solver gives a model only when precise pruning drops the axiom. -/
private def axFalse :=
#strata
program Core;
axiom [no]: false;
procedure test(i : int)
{
  assert [two]: i == 2;
  cover [reach]: i == 1;
};
#end

/-- An uninterpreted function an axiom fixes to `0`: `one` fails in every model and `cf` is never
    reached. The replay cannot evaluate `f`, so `one` is not confirmed. -/
private def fAxiom :=
#strata
program Core;
function f(x : int) : int;
axiom [fz]: forall x : int :: f(x) == 0;
procedure g()
{
  assert [one]: f(1) == 1;
  cover [cf]: f(1) == 1;
};
#end

/-- An application whose concrete evaluator declines (`Sequence.select!` past the end of a
    literal) under an axiom that fixes its value: `seven` never fails and `other` is never
    reached. A model may give the application any value; the replay and the bounded check read
    no application's value from the model, so the application stays unevaluated and no claim is
    made. -/
private def declining :=
#strata
program Core;
axiom [sel7]: forall i : int :: Sequence.select!(Sequence.build(Sequence.empty<int>(), 7), i) == 7;
procedure P(i : int)
{
  assume [far]: i == 5;
  assert [seven]: Sequence.select!(Sequence.build(Sequence.empty<int>(), 7), i) == 7;
  cover [other]: Sequence.select!(Sequence.build(Sequence.empty<int>(), 7), i) == 8;
};
#end

/-- A recursive definition whose generated axioms are inconsistent, next to an unrelated
    procedure. Strata reports the definition's inconsistency through its own obligations (the
    termination checks `f_terminates_*`): `❌ fail` under `off` and under `gating`, with each
    vcgen. The check `two` does not apply `f`, but `f` is declared before its procedure and the
    run does not prove `f`'s termination: `two` is `❌ fail` under `off` and `❓ unknown` under
    `gating` (`VCResults.demoteUnprovedTermination`). -/
private def recDef :=
#strata
program Core;
rec function f (x : int) : int
  decreases x
{ int.add(f(x), 1) };
procedure g(i : int)
{
  assert [two]: i == 2;
};
#end

/-- The verdicts of `pgm` under `--cel-mode off` and under `gating`, z3, each vcgen. -/
private def offAndGating (pgm : StrataDDM.SourcedProgram) : IO Unit := do
  for v in [Core.VCGenMode.symbolic, .wp] do
    for m in [Core.CELMode.off, .gating] do
      let rs ← Core.verify pgm
        (options := { Core.VerifyOptions.quiet with vcgen := v, celMode := some m })
      IO.println s!"{repr v} {repr m}: {rs.toList.map fun (r : Core.VCResult) =>
        s!"{r.obligation.label} {r.formatOutcome}"}"

/-- `reportOn pgm` for both solvers and every pruning mode named. -/
private def reportAll (pgm : StrataDDM.SourcedProgram) : IO Unit := do
  for s in ["z3", "cvc5"] do
    for pr in [Core.IrrelevantAxiomsMode.Off, .Directed, .Precise] do
      reportOn pgm s pr

/--
info: z3 Core.IrrelevantAxiomsMode.Directed Core.VCGenMode.symbolic: [same ❓ unknown (counterexample not confirmed), diff ❓ unknown] sarif [same unknown, diff none]
z3 Core.IrrelevantAxiomsMode.Directed Core.VCGenMode.wp: [same ❓ unknown (counterexample not confirmed), diff ❓ unknown] sarif [same unknown, diff none]
z3 Core.IrrelevantAxiomsMode.Precise Core.VCGenMode.symbolic: [same ❓ unknown (counterexample not confirmed), diff ❓ unknown] sarif [same unknown, diff none]
z3 Core.IrrelevantAxiomsMode.Precise Core.VCGenMode.wp: [same ❓ unknown (counterexample not confirmed), diff ❓ unknown] sarif [same unknown, diff none]
cvc5 Core.IrrelevantAxiomsMode.Off Core.VCGenMode.symbolic: [same ❓ unknown (counterexample not confirmed), diff ❓ unknown (counterexample not confirmed)] sarif [same unknown, diff unknown]
cvc5 Core.IrrelevantAxiomsMode.Off Core.VCGenMode.wp: [same ❓ unknown (counterexample not confirmed), diff ❓ unknown (counterexample not confirmed)] sarif [same unknown, diff unknown]
cvc5 Core.IrrelevantAxiomsMode.Directed Core.VCGenMode.symbolic: [same ❓ unknown (counterexample not confirmed), diff ❓ unknown (counterexample not confirmed)] sarif [same unknown, diff unknown]
cvc5 Core.IrrelevantAxiomsMode.Directed Core.VCGenMode.wp: [same ❓ unknown (counterexample not confirmed), diff ❓ unknown (counterexample not confirmed)] sarif [same unknown, diff unknown]
cvc5 Core.IrrelevantAxiomsMode.Precise Core.VCGenMode.symbolic: [same ❓ unknown (counterexample not confirmed), diff ❓ unknown (counterexample not confirmed)] sarif [same unknown, diff unknown]
cvc5 Core.IrrelevantAxiomsMode.Precise Core.VCGenMode.wp: [same ❓ unknown (counterexample not confirmed), diff ❓ unknown (counterexample not confirmed)] sarif [same unknown, diff unknown]
-/
#guard_msgs in
#eval reportAll oneValue

/--
info: z3 Core.IrrelevantAxiomsMode.Precise Core.VCGenMode.symbolic: [two ❓ unknown (counterexample not confirmed), reach ❌ fail] sarif [two unknown, reach none]
z3 Core.IrrelevantAxiomsMode.Precise Core.VCGenMode.wp: [two ❓ unknown (counterexample not confirmed), reach ❌ fail] sarif [two unknown, reach none]
cvc5 Core.IrrelevantAxiomsMode.Precise Core.VCGenMode.symbolic: [two ❓ unknown (counterexample not confirmed), reach ❌ fail] sarif [two unknown, reach none]
cvc5 Core.IrrelevantAxiomsMode.Precise Core.VCGenMode.wp: [two ❓ unknown (counterexample not confirmed), reach ❌ fail] sarif [two unknown, reach none]
-/
#guard_msgs in
#eval reportAll axFalse

/--
info: z3 Core.IrrelevantAxiomsMode.Off Core.VCGenMode.symbolic: [one ❓ unknown (counterexample not confirmed), cf ❌ fail] sarif [one unknown, cf none]
z3 Core.IrrelevantAxiomsMode.Off Core.VCGenMode.wp: [one ❓ unknown (counterexample not confirmed), cf ❌ fail] sarif [one unknown, cf none]
z3 Core.IrrelevantAxiomsMode.Directed Core.VCGenMode.symbolic: [one ❓ unknown (counterexample not confirmed), cf ❌ fail] sarif [one unknown, cf none]
z3 Core.IrrelevantAxiomsMode.Directed Core.VCGenMode.wp: [one ❓ unknown (counterexample not confirmed), cf ❌ fail] sarif [one unknown, cf none]
z3 Core.IrrelevantAxiomsMode.Precise Core.VCGenMode.symbolic: [one ❓ unknown (counterexample not confirmed), cf ❌ fail] sarif [one unknown, cf none]
z3 Core.IrrelevantAxiomsMode.Precise Core.VCGenMode.wp: [one ❓ unknown (counterexample not confirmed), cf ❌ fail] sarif [one unknown, cf none]
cvc5 Core.IrrelevantAxiomsMode.Off Core.VCGenMode.symbolic: [one ❓ unknown (counterexample not confirmed), cf ❌ fail] sarif [one unknown, cf none]
cvc5 Core.IrrelevantAxiomsMode.Off Core.VCGenMode.wp: [one ❓ unknown (counterexample not confirmed), cf ❌ fail] sarif [one unknown, cf none]
cvc5 Core.IrrelevantAxiomsMode.Directed Core.VCGenMode.symbolic: [one ❓ unknown (counterexample not confirmed), cf ❌ fail] sarif [one unknown, cf none]
cvc5 Core.IrrelevantAxiomsMode.Directed Core.VCGenMode.wp: [one ❓ unknown (counterexample not confirmed), cf ❌ fail] sarif [one unknown, cf none]
cvc5 Core.IrrelevantAxiomsMode.Precise Core.VCGenMode.symbolic: [one ❓ unknown (counterexample not confirmed), cf ❌ fail] sarif [one unknown, cf none]
cvc5 Core.IrrelevantAxiomsMode.Precise Core.VCGenMode.wp: [one ❓ unknown (counterexample not confirmed), cf ❌ fail] sarif [one unknown, cf none]
-/
#guard_msgs in
#eval reportAll fAxiom

/--
info: cvc5 Core.IrrelevantAxiomsMode.Precise Core.VCGenMode.symbolic: [seven ❓ unknown (counterexample not confirmed), other ❌ fail] sarif [seven unknown, other none]
cvc5 Core.IrrelevantAxiomsMode.Precise Core.VCGenMode.wp: [seven ❓ unknown (counterexample not confirmed), other ❌ fail] sarif [seven unknown, other none]
-/
#guard_msgs in
#eval reportAll declining

/--
info: Core.VCGenMode.symbolic Core.CELMode.off: [f_terminates_0 ❌ fail, f_terminates_1 ❌ fail, two ❌ fail]
Core.VCGenMode.symbolic Core.CELMode.gating: [f_terminates_0 ❌ fail, f_terminates_1 ❌ fail, two ❓ unknown (counterexample not confirmed: a recursive definition's termination is not proved in this run)]
Core.VCGenMode.wp Core.CELMode.off: [f_terminates_0 ❌ fail, f_terminates_1 ❌ fail, two ❌ fail]
Core.VCGenMode.wp Core.CELMode.gating: [f_terminates_0 ❌ fail, f_terminates_1 ❌ fail, two ❓ unknown (counterexample not confirmed: a recursive definition's termination is not proved in this run)]
-/
#guard_msgs in
#eval offAndGating recDef


/-- A false ground lemma beside an axiom `false`: every pruning mode keeps the axiom, the
    solver proves `lc`, and it is `✅ pass`. -/
private def axFalseLemma :=
#strata
program Core;
axiom [bad]: false;
lemma [lc]: int.gt(1, 2);
#end

/-- A ground lemma over a function whose body and axiom disagree: `h(1)` is `1` by its body and
    `0` by the axiom `hz`, so the solver proves `lh`, `✅ pass`. -/
private def bodyAxiomLemma :=
#strata
program Core;
function h(x : int) : int { x }
axiom [hz]: h(1) == 0;
lemma [lh]: h(1) == 1;
#end

/-- A false ground lemma beside an inconsistent axiom about a function it does not apply: the
    lemma holds vacuously. Precise pruning drops the axiom, so the solver finds `lz` false and the
    evaluator shows its pruned obligation false. The extracted obligation, with the axiom, is not
    shown false (the quantified axiom does not evaluate), and the program declares an axiom, so
    the claim is not confirmed (`liftConfirmsOf`): `lz` is `❓ unknown` under precise pruning, not
    `❌ fail`. Where
    the axiom is kept, the solver does not decide the quantified axiom and `lz` is `❓ unknown`
    too. -/
private def prunedAxiomLemma :=
#strata
program Core;
function g(x : int) : int;
axiom [gbad]: forall x : int :: g(x) == 0 && g(x) == 1;
lemma [lz]: int.gt(1, 2);
#end

/-- A false ground lemma beside an axiom that contradicts a recursive function's body: the
    program has no model, so `lc` holds. The solver leaves `sumTo` free and cannot see the
    contradiction; precise and aggressive pruning drop `bad`, the solver finds `lc` false, and
    the evaluator shows its pruned obligation false. The extracted obligation, with `bad`, is
    not shown false (`sumTo(3)` is `6`), so the claim is not confirmed (`liftConfirmsOf`): `lc` is
    `❓ unknown`, not `❌ fail`. -/
private def recAxiomLemma :=
#strata
program Core;
rec function sumTo (n : int) : int
  decreases n
{
  if int.le(n, 0) then 0 else int.add(sumTo(int.sub(n, 1)), n)
};
axiom [bad]: sumTo(3) == 7;
lemma [lc]: int.gt(1, 2);
#end

/-- `recAxiomLemma` without recursion: an unsatisfiable axiom over an uninterpreted function. -/
private def ufAxiomLemma :=
#strata
program Core;
function g(x : int) : int;
axiom [bad]: forall x : int :: int.gt(g(x), g(x));
lemma [lc]: int.gt(1, 2);
#end

/-- The verdicts of `pgm` under `--cel-mode gating`, z3, each axiom pruning mode and each vcgen. -/
private def gatedAll (pgm : StrataDDM.SourcedProgram) : IO Unit := do
  for pr in [Core.IrrelevantAxiomsMode.Off, .Directed, .Precise, .Aggressive] do
    for v in [Core.VCGenMode.symbolic, .wp] do
      let rs ← Core.verify pgm (options := { Core.VerifyOptions.quiet with
        vcgen := v, celMode := some .gating, removeIrrelevantAxioms := pr })
      IO.println s!"{repr pr} {repr v}: {rs.toList.map fun (r : Core.VCResult) =>
        s!"{r.obligation.label} {r.formatOutcome}"}"

/--
info: Core.IrrelevantAxiomsMode.Off Core.VCGenMode.symbolic: [lc ✅ pass]
Core.IrrelevantAxiomsMode.Off Core.VCGenMode.wp: [lc ✅ pass]
Core.IrrelevantAxiomsMode.Directed Core.VCGenMode.symbolic: [lc ✅ pass]
Core.IrrelevantAxiomsMode.Directed Core.VCGenMode.wp: [lc ✅ pass]
Core.IrrelevantAxiomsMode.Precise Core.VCGenMode.symbolic: [lc ✅ pass]
Core.IrrelevantAxiomsMode.Precise Core.VCGenMode.wp: [lc ✅ pass]
Core.IrrelevantAxiomsMode.Aggressive Core.VCGenMode.symbolic: [lc ✅ pass]
Core.IrrelevantAxiomsMode.Aggressive Core.VCGenMode.wp: [lc ✅ pass]
-/
#guard_msgs in
#eval gatedAll axFalseLemma

/--
info: Core.IrrelevantAxiomsMode.Off Core.VCGenMode.symbolic: [lh ✅ pass]
Core.IrrelevantAxiomsMode.Off Core.VCGenMode.wp: [lh ✅ pass]
Core.IrrelevantAxiomsMode.Directed Core.VCGenMode.symbolic: [lh ✅ pass]
Core.IrrelevantAxiomsMode.Directed Core.VCGenMode.wp: [lh ✅ pass]
Core.IrrelevantAxiomsMode.Precise Core.VCGenMode.symbolic: [lh ✅ pass]
Core.IrrelevantAxiomsMode.Precise Core.VCGenMode.wp: [lh ✅ pass]
Core.IrrelevantAxiomsMode.Aggressive Core.VCGenMode.symbolic: [lh ✅ pass]
Core.IrrelevantAxiomsMode.Aggressive Core.VCGenMode.wp: [lh ✅ pass]
-/
#guard_msgs in
#eval gatedAll bodyAxiomLemma

/--
info: Core.IrrelevantAxiomsMode.Off Core.VCGenMode.symbolic: [lz ❓ unknown (counterexample not confirmed: the lemma lz as declared is not shown false)]
Core.IrrelevantAxiomsMode.Off Core.VCGenMode.wp: [lz ❓ unknown (counterexample not confirmed: the lemma lz as declared is not shown false)]
Core.IrrelevantAxiomsMode.Directed Core.VCGenMode.symbolic: [lz ❓ unknown (counterexample not confirmed: the lemma lz as declared is not shown false)]
Core.IrrelevantAxiomsMode.Directed Core.VCGenMode.wp: [lz ❓ unknown (counterexample not confirmed: the lemma lz as declared is not shown false)]
Core.IrrelevantAxiomsMode.Precise Core.VCGenMode.symbolic: [lz ❓ unknown (counterexample not confirmed: the lemma lz as declared is not shown false)]
Core.IrrelevantAxiomsMode.Precise Core.VCGenMode.wp: [lz ❓ unknown (counterexample not confirmed: the lemma lz as declared is not shown false)]
Core.IrrelevantAxiomsMode.Aggressive Core.VCGenMode.symbolic: [lz ❓ unknown (counterexample not confirmed: the lemma lz as declared is not shown false)]
Core.IrrelevantAxiomsMode.Aggressive Core.VCGenMode.wp: [lz ❓ unknown (counterexample not confirmed: the lemma lz as declared is not shown false)]
-/
#guard_msgs in
#eval gatedAll prunedAxiomLemma

/--
info: Core.IrrelevantAxiomsMode.Off Core.VCGenMode.symbolic: [sumTo_terminates_0 ✅ pass, sumTo_terminates_1 ✅ pass, lc ❓ unknown (counterexample not confirmed: the lemma lc as declared is not shown false)]
Core.IrrelevantAxiomsMode.Off Core.VCGenMode.wp: [sumTo_terminates_0 ✅ pass, sumTo_terminates_1 ✅ pass, lc ❓ unknown (counterexample not confirmed: the lemma lc as declared is not shown false)]
Core.IrrelevantAxiomsMode.Directed Core.VCGenMode.symbolic: [sumTo_terminates_0 ✅ pass, sumTo_terminates_1 ✅ pass, lc ❓ unknown (counterexample not confirmed: the lemma lc as declared is not shown false)]
Core.IrrelevantAxiomsMode.Directed Core.VCGenMode.wp: [sumTo_terminates_0 ✅ pass, sumTo_terminates_1 ✅ pass, lc ❓ unknown (counterexample not confirmed: the lemma lc as declared is not shown false)]
Core.IrrelevantAxiomsMode.Precise Core.VCGenMode.symbolic: [sumTo_terminates_0 ✅ pass, sumTo_terminates_1 ✅ pass, lc ❓ unknown (counterexample not confirmed: the lemma lc as declared is not shown false)]
Core.IrrelevantAxiomsMode.Precise Core.VCGenMode.wp: [sumTo_terminates_0 ✅ pass, sumTo_terminates_1 ✅ pass, lc ❓ unknown (counterexample not confirmed: the lemma lc as declared is not shown false)]
Core.IrrelevantAxiomsMode.Aggressive Core.VCGenMode.symbolic: [sumTo_terminates_0 ✅ pass, sumTo_terminates_1 ✅ pass, lc ❓ unknown (counterexample not confirmed: the lemma lc as declared is not shown false)]
Core.IrrelevantAxiomsMode.Aggressive Core.VCGenMode.wp: [sumTo_terminates_0 ✅ pass, sumTo_terminates_1 ✅ pass, lc ❓ unknown (counterexample not confirmed: the lemma lc as declared is not shown false)]
-/
#guard_msgs in
#eval gatedAll recAxiomLemma

/--
info: Core.IrrelevantAxiomsMode.Off Core.VCGenMode.symbolic: [lc ✅ pass]
Core.IrrelevantAxiomsMode.Off Core.VCGenMode.wp: [lc ✅ pass]
Core.IrrelevantAxiomsMode.Directed Core.VCGenMode.symbolic: [lc ✅ pass]
Core.IrrelevantAxiomsMode.Directed Core.VCGenMode.wp: [lc ✅ pass]
Core.IrrelevantAxiomsMode.Precise Core.VCGenMode.symbolic: [lc ❓ unknown (counterexample not confirmed: the lemma lc as declared is not shown false)]
Core.IrrelevantAxiomsMode.Precise Core.VCGenMode.wp: [lc ❓ unknown (counterexample not confirmed: the lemma lc as declared is not shown false)]
Core.IrrelevantAxiomsMode.Aggressive Core.VCGenMode.symbolic: [lc ❓ unknown (counterexample not confirmed: the lemma lc as declared is not shown false)]
Core.IrrelevantAxiomsMode.Aggressive Core.VCGenMode.wp: [lc ❓ unknown (counterexample not confirmed: the lemma lc as declared is not shown false)]
-/
#guard_msgs in
#eval gatedAll ufAxiomLemma

end Strata.CounterexampleAxiomGateTest

end
