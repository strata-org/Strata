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
prove the definition's termination (`VCResults.demoteUnprovedTermination`).

A counterexample the rule leaves unconfirmed is checked once more by the solver
(`VCResult.factRecheck`): the whole extracted obligation, every axiom declared before the check
included, with the values the replay read fixed. Only `sat` confirms it, so the programs above
keep their verdicts, the solver answering `unsat` (or `unknown`) once the axioms are back. Each
program below has quantified axioms that its model satisfies, so under gating its failure is
`❌ fail` wherever the solver gives a model (z3 gives none without pruning, cvc5 a candidate
one):
- `quantInt` (an uninterpreted function bounded by a quantified axiom),
- `quantBox` (the same over a datatype, the shape of the Python prelude's axioms),
- `quantAnon` (over an uninterpreted sort, whose model values are the solver's elements),
- `anonClash` (`quantAnon` with constants named like the recheck's fresh variables).
`undecidedCap` pins the cap on undecided rechecks and its warning, also with a solver given by
its path, whose recheck only its wall-clock limit stops. `recFn` (a recursive function
the query leaves without its definition) and `pinned` (a failure only values the axioms rule out
reach) stay `❓ unknown`. -/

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

/-- An uninterpreted function whose quantified axiom the model satisfies: `ybig` fails at
    `y = 0` and `yzero` is reached there. z3 answers `unknown` without a model on `yzero`'s
    satisfiability check, unpruned and with precise pruning, as under `--cel-mode off`: there is
    no counterexample to lift, so the fact recheck does not run and `yzero` stays `❓ unknown`
    under z3. cvc5 finds the model and reports it `✅ pass`. -/
private def quantInt :=
#strata
program Core;
function f(x : int) : int;
axiom [fbit]: forall x : int :: f(x) == 0 || f(x) == 1;
procedure p(y : int)
{
  assert [ybig]: int.gt(y, 0);
  cover [yzero]: y == 0;
};
#end

/-- Quantified axioms over a datatype the model satisfies: `isEmpty` fails at `Full(n)`. -/
private def quantBox :=
#strata
program Core;
datatype Box () { Empty(), Full(val: int) };
function weight(b : Box) : int;
axiom [wnonneg]: forall b : Box :: int.ge(weight(b), 0);
axiom [wempty]: weight(Empty()) == 0;
procedure q(b : Box)
{
  assert [isEmpty]: Box..isEmpty(b);
};
#end

/-- A quantified axiom over an uninterpreted sort the model satisfies: `same` fails at two
    distinct elements. -/
private def quantAnon :=
#strata
program Core;
type T;
function g(a : T) : int;
axiom [gnonneg]: forall a : T :: int.ge(g(a), 0);
procedure r(x : T, y : T)
{
  assert [same]: x == y;
};
#end

/--
info: z3 Core.IrrelevantAxiomsMode.Precise Core.VCGenMode.symbolic: [ybig ❌ fail, yzero ❓ unknown] sarif [ybig unknown, yzero none]
z3 Core.IrrelevantAxiomsMode.Precise Core.VCGenMode.wp: [ybig ❌ fail, yzero ❓ unknown] sarif [ybig unknown, yzero none]
cvc5 Core.IrrelevantAxiomsMode.Off Core.VCGenMode.symbolic: [ybig ❌ fail, yzero ✅ pass] sarif [ybig unknown, yzero unknown]
cvc5 Core.IrrelevantAxiomsMode.Off Core.VCGenMode.wp: [ybig ❌ fail, yzero ✅ pass] sarif [ybig unknown, yzero unknown]
cvc5 Core.IrrelevantAxiomsMode.Directed Core.VCGenMode.symbolic: [ybig ❌ fail, yzero ✅ pass] sarif [ybig unknown, yzero unknown]
cvc5 Core.IrrelevantAxiomsMode.Directed Core.VCGenMode.wp: [ybig ❌ fail, yzero ✅ pass] sarif [ybig unknown, yzero unknown]
cvc5 Core.IrrelevantAxiomsMode.Precise Core.VCGenMode.symbolic: [ybig ❌ fail, yzero ✅ pass] sarif [ybig unknown, yzero unknown]
cvc5 Core.IrrelevantAxiomsMode.Precise Core.VCGenMode.wp: [ybig ❌ fail, yzero ✅ pass] sarif [ybig unknown, yzero unknown]
-/
#guard_msgs in
#eval reportAll quantInt

/--
info: z3 Core.IrrelevantAxiomsMode.Precise Core.VCGenMode.symbolic: [isEmpty ❌ fail] sarif [isEmpty unknown]
z3 Core.IrrelevantAxiomsMode.Precise Core.VCGenMode.wp: [isEmpty ❌ fail] sarif [isEmpty unknown]
cvc5 Core.IrrelevantAxiomsMode.Off Core.VCGenMode.symbolic: [isEmpty ❌ fail] sarif [isEmpty unknown]
cvc5 Core.IrrelevantAxiomsMode.Off Core.VCGenMode.wp: [isEmpty ❌ fail] sarif [isEmpty unknown]
cvc5 Core.IrrelevantAxiomsMode.Directed Core.VCGenMode.symbolic: [isEmpty ❌ fail] sarif [isEmpty unknown]
cvc5 Core.IrrelevantAxiomsMode.Directed Core.VCGenMode.wp: [isEmpty ❌ fail] sarif [isEmpty unknown]
cvc5 Core.IrrelevantAxiomsMode.Precise Core.VCGenMode.symbolic: [isEmpty ❌ fail] sarif [isEmpty unknown]
cvc5 Core.IrrelevantAxiomsMode.Precise Core.VCGenMode.wp: [isEmpty ❌ fail] sarif [isEmpty unknown]
-/
#guard_msgs in
#eval reportAll quantBox

/--
info: z3 Core.IrrelevantAxiomsMode.Precise Core.VCGenMode.symbolic: [same ❌ fail] sarif [same unknown]
z3 Core.IrrelevantAxiomsMode.Precise Core.VCGenMode.wp: [same ❌ fail] sarif [same unknown]
cvc5 Core.IrrelevantAxiomsMode.Off Core.VCGenMode.symbolic: [same ❌ fail] sarif [same unknown]
cvc5 Core.IrrelevantAxiomsMode.Off Core.VCGenMode.wp: [same ❌ fail] sarif [same unknown]
cvc5 Core.IrrelevantAxiomsMode.Directed Core.VCGenMode.symbolic: [same ❌ fail] sarif [same unknown]
cvc5 Core.IrrelevantAxiomsMode.Directed Core.VCGenMode.wp: [same ❌ fail] sarif [same unknown]
cvc5 Core.IrrelevantAxiomsMode.Precise Core.VCGenMode.symbolic: [same ❌ fail] sarif [same unknown]
cvc5 Core.IrrelevantAxiomsMode.Precise Core.VCGenMode.wp: [same ❌ fail] sarif [same unknown]
-/
#guard_msgs in
#eval reportAll quantAnon

/-- `quantAnon` with two program constants named like the recheck's fresh variables, which an
    axiom makes equal. The recheck's fresh variables avoid every name the obligation uses, so the
    constants do not alias them, and `same` stays `❌ fail` wherever the solver gives a model. -/
private def anonClash :=
#strata
program Core;
type T;
const cel_anon_0 : T;
const cel_anon_1 : T;
axiom [eqk]: cel_anon_0 == cel_anon_1;
function g(a : T) : int;
axiom [gnonneg]: forall a : T :: int.ge(g(a), 0);
procedure r(x : T, y : T)
{
  assert [same]: x == y;
};
#end

/--
info: z3 Core.IrrelevantAxiomsMode.Precise Core.VCGenMode.symbolic: [same ❌ fail]
z3 Core.IrrelevantAxiomsMode.Precise Core.VCGenMode.wp: [same ❌ fail]
cvc5 Core.IrrelevantAxiomsMode.Off Core.VCGenMode.symbolic: [same ❌ fail]
cvc5 Core.IrrelevantAxiomsMode.Off Core.VCGenMode.wp: [same ❌ fail]
-/
#guard_msgs in
#eval show IO Unit from do
  for (s, pr) in [("z3", Core.IrrelevantAxiomsMode.Precise), ("cvc5", .Off)] do
    for v in [Core.VCGenMode.symbolic, .wp] do
      let rs ← Core.verify anonClash (options := { Core.VerifyOptions.quiet with
        solver := s, vcgen := v, celMode := some .gating, removeIrrelevantAxioms := pr })
      IO.println s!"{s} {repr pr} {repr v}: {rs.toList.map fun (r : Core.VCResult) =>
        s!"{r.obligation.label} {r.formatOutcome}"}"

/-- Three failing assertions under axioms that have only infinite models: `g` is injective
    with no fixed point, and `h` grows along `g`, so every orbit of `g` is infinite. The query
    with the axioms pruned has a model, but no solver decides the recheck, which keeps them,
    within its limit. The first two rechecks are undecided, so the run rechecks no further result
    (`factRecheckMaxUndecided`) and reports the one it skips once (`factRecheckSkippedMessage`);
    all three stay `❓ unknown`. -/
private def undecidedCap :=
#strata
program Core;
type T;
function g(a : T) : T;
function h(a : T) : int;
axiom [ginj]: forall x : T, y : T :: g(x) == g(y) ==> x == y;
axiom [gnot]: forall x : T :: g(x) != x;
axiom [hmono]: forall x : T :: int.lt(h(x), h(g(x)));
procedure p(a : T, b : T, c : T)
{
  assert [a1]: a == b;
  assert [a2]: b == c;
  assert [a3]: a == c;
};
#end

/--
info: z3 Core.IrrelevantAxiomsMode.Precise: [a1 ❓ unknown (counterexample not confirmed), a2 ❓ unknown (counterexample not confirmed), a3 ❓ unknown (counterexample not confirmed)] warnings [the fact recheck stopped after 2 undecided answers; 1 unconfirmed failing result(s) were not fully rechecked and stay unknown]
cvc5 Core.IrrelevantAxiomsMode.Off: [a1 ❓ unknown (counterexample not confirmed), a2 ❓ unknown (counterexample not confirmed), a3 ❓ unknown (counterexample not confirmed)] warnings [the fact recheck stopped after 2 undecided answers; 1 unconfirmed failing result(s) were not fully rechecked and stay unknown]
-/
#guard_msgs in
#eval show IO Unit from do
  for (s, pr) in [("z3", Core.IrrelevantAxiomsMode.Precise), ("cvc5", .Off)] do
    let pctx ← Strata.Pipeline.PipelineContext.create (outputMode := .quiet)
    let rs ← Core.verify undecidedCap (options := { Core.VerifyOptions.quiet with
      solver := s, celMode := some .gating, removeIrrelevantAxioms := pr })
      (pipelineCtx := some pctx)
    let warnings := (← pctx.getMessages).filter (·.kind.category == "counterexampleLift")
    IO.println s!"{s} {repr pr}: {rs.toList.map fun (r : Core.VCResult) =>
      s!"{r.obligation.label} {r.formatOutcome}"} warnings {warnings.toList.map (·.message)}"

/-- The path of the executable `name` found on `PATH`, as `command -v` gives it. -/
private def pathOf (name : String) : IO String := do
  let out ← IO.Process.run { cmd := "sh", args := #["-c", s!"command -v {name}"] }
  return out.trimAscii.toString

-- `undecidedCap` with z3 given by its path, whose time limit no flag sets (`getSolverFlags`):
-- each recheck runs under its wall-clock limit (`factRecheckWallClockMs`), and the verdicts and
-- the warning are those of the bare name.
/--
info: [a1 ❓ unknown (counterexample not confirmed), a2 ❓ unknown (counterexample not confirmed), a3 ❓ unknown (counterexample not confirmed)] warnings [the fact recheck stopped after 2 undecided answers; 1 unconfirmed failing result(s) were not fully rechecked and stay unknown]
-/
#guard_msgs in
#eval show IO Unit from do
  let pctx ← Strata.Pipeline.PipelineContext.create (outputMode := .quiet)
  let rs ← Core.verify undecidedCap (options := { Core.VerifyOptions.quiet with
    solver := (← pathOf "z3"), celMode := some .gating, removeIrrelevantAxioms := .Precise })
    (pipelineCtx := some pctx)
  let warnings := (← pctx.getMessages).filter (·.kind.category == "counterexampleLift")
  IO.println s!"{rs.toList.map fun (r : Core.VCResult) =>
    s!"{r.obligation.label} {r.formatOutcome}"} warnings {warnings.toList.map (·.message)}"

-- `quantBox` with cvc5 given by its path: the recheck gets the options of the bare name
-- (`factRecheckSolverOptions`, `finite-model-find`), so `isEmpty` is `❌ fail` as with `cvc5`.
/--
info: Core.VCGenMode.symbolic: [isEmpty ❌ fail]
Core.VCGenMode.wp: [isEmpty ❌ fail]
-/
#guard_msgs in
#eval show IO Unit from do
  let cvc5 ← pathOf "cvc5"
  for v in [Core.VCGenMode.symbolic, .wp] do
    let rs ← Core.verify quantBox (options := { Core.VerifyOptions.quiet with
      solver := cvc5, vcgen := v, celMode := some .gating, removeIrrelevantAxioms := .Off })
    IO.println s!"{repr v}: {rs.toList.map fun (r : Core.VCResult) =>
      s!"{r.obligation.label} {r.formatOutcome}"}"

#guard Core.factRecheckSolverOptions "/usr/bin/cvc5" == Core.factRecheckSolverOptions "cvc5" &&
  Core.factRecheckSolverOptions "/opt/z3/bin/z3" == Core.factRecheckSolverOptions "z3"

/-- Whether the process `pid` is still running: it exists and is not a zombie. -/
private def running (pid : String) : IO Bool := do
  let stat : System.FilePath := s!"/proc/{pid}/stat"
  if !(← stat.pathExists) then return false
  let text ← try IO.FS.readFile stat catch _ => return false
  return !((text.splitOn ") ").getD 1 "").startsWith "Z"

/-- Whether the process `pid` has ended within 5 s. -/
private def endsSoon (pid : String) : IO Bool := do
  if pid.toNat?.isNone then return false
  for _ in [0:100] do
    if !(← running pid) then return true
    IO.sleep 50
  return false

-- Solver runs under a wall-clock limit (`Imperative.SMT.runSolver`, `Strata.outputWithin`). Each
-- line: whether the run was stopped (its error output ends with `wallClockTimeoutLine`), its
-- standard output without the child's pid, its exit code when not stopped, and whether the
-- child the script started in the background has ended.
-- * `sleep 60`, under a 500 ms limit, is stopped, well before it would end (within 10 s).
-- * A script that starts a child, prints `sat`, and waits for the child, under a 500 ms limit:
--   it is stopped with its child, and keeps what it printed.
-- * A script that starts a child, prints `unsat` and exits, under a 60 s limit: it is not
--   stopped, its answer and exit code are kept, and its child, which still holds the output
--   open, is stopped with the group once the script has ended.
/--
info: sleep: stopped: true, within 10 s: true
waits: stopped: true, output: [sat], child ended: true
exits: stopped: false, output: [unsat], exit: 0, child ended: true
-/
#guard_msgs in
#eval show IO Unit from do
  let stopped (out : IO.Process.Output) (ms : Nat) :=
    out.stderr.endsWith (Imperative.SMT.wallClockTimeoutLine ms)
  let start ← IO.monoMsNow
  let out ← Imperative.SMT.runSolver "sleep" #["60"] (wallClockMs := 500)
  let elapsed := (← IO.monoMsNow) - start
  IO.println s!"sleep: stopped: {stopped out 500}, within 10 s: {decide (elapsed < 10000)}"
  let out ← Imperative.SMT.runSolver "sh" #["-c", "sleep 60 & echo $!; echo sat; wait"]
    (wallClockMs := 500)
  let lines := (out.stdout.splitOn "\n").filter (!·.isEmpty)
  IO.println s!"waits: stopped: {stopped out 500}, output: {lines.drop 1}, \
    child ended: {← endsSoon (lines.headD "")}"
  let out ← Imperative.SMT.runSolver "sh" #["-c", "sleep 60 & echo $!; echo unsat"]
    (wallClockMs := 60000)
  let lines := (out.stdout.splitOn "\n").filter (!·.isEmpty)
  IO.println s!"exits: stopped: {stopped out 60000}, output: {lines.drop 1}, \
    exit: {out.exitCode}, child ended: {← endsSoon (lines.headD "")}"

/-- A phase that accepts every model. -/
private def acceptingPhase : Core.AbstractedPhase :=
  { name := "accepting", getValidation := fun _ => .modelToValidate (fun _ m => some m) }

/-- A phase that rejects every model. -/
private def rejectingPhase : Core.AbstractedPhase :=
  { name := "rejecting", getValidation := fun _ => .modelToValidate (fun _ _ => none) }

-- `quantInt`'s `ybig`, which the fact recheck confirms (z3, precise pruning), under an external
-- phase: it stays `❌ fail` under the accepting phase, and the rejecting phase demotes it to
-- `❓ unknown` after the recheck (`VCResult.applyGatingPhases`), with SARIF status `unknown`.
/--
info: accepting: ybig ❌ fail, SARIF genuine
rejecting: ybig ❓ unknown (counterexample not confirmed), SARIF unknown
-/
#guard_msgs in
#eval show IO Unit from do
  for (nm, ph) in [("accepting", acceptingPhase), ("rejecting", rejectingPhase)] do
    let rs ← Core.verify quantInt (externalPhases := [ph])
      (options := { Core.VerifyOptions.quiet with
        solver := "z3", celMode := some .gating, removeIrrelevantAxioms := .Precise })
    for r in rs.toList.filter (·.obligation.label == "ybig") do
      IO.println s!"{nm}: ybig {r.formatOutcome}, SARIF \
        {(r.sourceCounterexampleProperties.map (·.1)).getD "none"}"

/-- An axiom over a recursive function with a `decreases` measure, which the query encodes
    without its definition: `sumTo(3)` is `6`, so `T` has one element and `same` holds. A
    recheck could answer `sat` by picking `sumTo(3) != 6`, so it is not sent
    (`factRecheckEncodesExactly` fails) and `same` stays `❓ unknown`. -/
private def recFn :=
#strata
program Core;
rec function sumTo (n : int) : int
  decreases n
{
  if int.le(n, 0) then 0 else int.add(sumTo(int.sub(n, 1)), n)
};
type T;
const k : T;
axiom [onlyk]: forall a : T :: sumTo(3) == 6 ==> a == k;
procedure Q(x : T, y : T)
{
  assert [same]: x == y;
};
#end

/-- An axiom over a recursive function with a `@[cases]` parameter, which the query encodes only
    through its per-constructor axioms while Core gives it a body: `len(Cons(1, Nil()))` is
    `1`, so `T` has one element and `same` holds. The query fails `factRecheckEncodesExactly`,
    and `same` stays `❓ unknown`. -/
private def casesFn :=
#strata
program Core;
datatype IntList { Nil(), Cons(hd: int, tl: IntList) };
rec function len (@[cases] xs : IntList) : int
{
  if IntList..isNil(xs) then 0 else int.add(1, len(IntList..tl(xs)))
};
type T;
const k : T;
axiom [onlyk]: forall a : T :: len(Cons(1, Nil())) == 1 ==> a == k;
procedure Q(x : T, y : T)
{
  assert [same]: x == y;
};
#end

/-- A partial operator under a quantified axiom: Core leaves integer division by zero
    unspecified and the axiom fixes it to `0`, so `dz` holds and `dzo` is unreachable. The
    replay gives `int.div(x, 0)` no value and stops, so the replay confirms neither: `dz` is not
    `❌ fail` and `dzo` is not reached (z3 shows it unreachable, `❌ fail`). -/
private def divZero :=
#strata
program Core;
axiom [d0]: forall x : int :: int.div(x, 0) == 0;
procedure P(x : int)
{
  assert [dz]: int.div(x, 0) == 0;
  cover [dzo]: int.div(x, 0) == 1;
};
#end

/-- A failure the model reaches only through values the axiom rules out: `T` has one element, so
    `x == y`, the loop runs to 10 and `ten` holds. With precise pruning the model gives `x` and
    `y` distinct elements and the replay fails in the `else` branch. The recheck fixes `x` and
    `y` to two distinct fresh constants, which `onlyk` rules out (`unsat`), so `ten` stays
    `❓ unknown`; without those fixes the loop's weak invariant would let the solver answer
    `sat`. -/
private def pinned :=
#strata
program Core;
type T;
const k : T;
axiom [onlyk]: forall a : T :: a == k;
procedure Q(x : T, y : T)
{
  var i : int := 0;
  if (x == y) {
    while (int.lt(i, 10)) invariant int.ge(i, 0) { i := int.add(i, 1); }
  } else {
    i := 11;
  }
  assert [ten]: i == 10;
};
#end

/--
info: recFn z3 Core.IrrelevantAxiomsMode.Directed Core.VCGenMode.symbolic: [same ❓ unknown (counterexample not confirmed)]
recFn z3 Core.IrrelevantAxiomsMode.Directed Core.VCGenMode.wp: [same ❓ unknown (counterexample not confirmed)]
recFn z3 Core.IrrelevantAxiomsMode.Precise Core.VCGenMode.symbolic: [same ❓ unknown (counterexample not confirmed)]
recFn z3 Core.IrrelevantAxiomsMode.Precise Core.VCGenMode.wp: [same ❓ unknown (counterexample not confirmed)]
recFn cvc5 Core.IrrelevantAxiomsMode.Off Core.VCGenMode.symbolic: [same ❓ unknown (counterexample not confirmed)]
recFn cvc5 Core.IrrelevantAxiomsMode.Off Core.VCGenMode.wp: [same ❓ unknown (counterexample not confirmed)]
casesFn z3 Core.IrrelevantAxiomsMode.Precise Core.VCGenMode.symbolic: [same ❓ unknown (counterexample not confirmed)]
casesFn z3 Core.IrrelevantAxiomsMode.Precise Core.VCGenMode.wp: [same ❓ unknown (counterexample not confirmed)]
casesFn cvc5 Core.IrrelevantAxiomsMode.Off Core.VCGenMode.symbolic: [same ❓ unknown (counterexample not confirmed)]
casesFn cvc5 Core.IrrelevantAxiomsMode.Off Core.VCGenMode.wp: [same ❓ unknown (counterexample not confirmed)]
divZero z3 Core.IrrelevantAxiomsMode.Precise Core.VCGenMode.symbolic: [dz ❓ unknown (counterexample not confirmed), dzo ❌ fail]
divZero z3 Core.IrrelevantAxiomsMode.Precise Core.VCGenMode.wp: [dz ❓ unknown (counterexample not confirmed), dzo ❌ fail]
pinned z3 Core.IrrelevantAxiomsMode.Precise Core.VCGenMode.symbolic: [ten ❓ unknown (counterexample not confirmed)]
pinned z3 Core.IrrelevantAxiomsMode.Precise Core.VCGenMode.wp: [ten ❓ unknown (counterexample not confirmed)]
-/
#guard_msgs in
#eval show IO Unit from do
  for (nm, pgm, runs) in [("recFn", recFn,
      [("z3", Core.IrrelevantAxiomsMode.Directed), ("z3", .Precise), ("cvc5", .Off)]),
      ("casesFn", casesFn, [("z3", .Precise), ("cvc5", .Off)]),
      ("divZero", divZero, [("z3", .Precise)]),
      ("pinned", pinned, [("z3", .Precise)])] do
    for (s, pr) in runs do
      for v in [Core.VCGenMode.symbolic, .wp] do
        let rs ← Core.verify pgm (options := { Core.VerifyOptions.quiet with
          solver := s, vcgen := v, celMode := some .gating, removeIrrelevantAxioms := pr })
        IO.println s!"{nm} {s} {repr pr} {repr v}: {rs.toList.filter (fun (r : Core.VCResult) =>
          r.obligation.label ∈ ["same", "ten", "dz", "dzo"]) |>.map fun r =>
          s!"{r.obligation.label} {r.formatOutcome}"}"

/-- A failure the replay reaches only through a value the probes give (`int.div(10, 0)`): `T`
    has one element, so `k1 == k2`, `dz` makes `int.div(10, 0)` nonzero, the loop runs to 10 and
    `ten` holds. With `onlyk` pruned the model sets `int.div(10, 0) = 0` and `k1 != k2`, the
    probed replay takes the `then` branch and fails. The fact recheck pins the probed value
    (`cel_fact_recheck_probe_<i>`), so `onlyk` makes its query `unsat` and `ten` stays
    `❓ unknown`; without that pin the solver would answer `sat` through the loop's weak
    invariant with `int.div(10, 0) != 0`. -/
private def probePinned :=
#strata
program Core;
type T;
const k : T;
const k1 : T;
const k2 : T;
axiom [onlyk]: forall a : T :: a == k;
axiom [dz]: int.div(10, 0) == 0 ==> k1 != k2;
procedure Q()
{
  var i : int := 0;
  if (int.div(10, 0) == 0) {
    i := 11;
  } else {
    while (int.lt(i, 10)) invariant int.ge(i, 0) { i := int.add(i, 1); }
  }
  assert [ten]: i == 10;
};
#end

/--
info: Core.VCGenMode.symbolic: [ten ❓ unknown (counterexample not confirmed)]
Core.VCGenMode.wp: [ten ❓ unknown (counterexample not confirmed)]
-/
#guard_msgs in
#eval show IO Unit from do
  for v in [Core.VCGenMode.symbolic, .wp] do
    let rs ← Core.verify probePinned (options := { Core.VerifyOptions.quiet with
      solver := "z3", vcgen := v, celMode := some .gating, removeIrrelevantAxioms := .Precise })
    IO.println s!"{repr v}: {rs.toList.filter (·.obligation.label == "ten") |>.map fun r =>
      s!"{r.obligation.label} {r.formatOutcome}"}"

/-- Two false lemmas next to a quantified axiom whose model the recheck finds: `l_false`, and
    `l_poly`, whose type parameter the pipeline replaces by an opaque type. The lift demotes
    `l_poly`'s counterexample (`VCResult.liftDemotion?`: the pipeline rewrote the lemma), and the
    fact recheck does not confirm a demoted result, so `l_poly` stays `❓ unknown` while
    `l_false` is `❌ fail` wherever the solver gives a model. -/
private def lemmaAx :=
#strata
program Core;
function f(x : int) : int;
axiom [fbit]: forall x : int :: f(x) == 0 || f(x) == 1;
lemma [l_false]: forall x : int :: int.gt(x, 0);
lemma [l_poly] <a>: forall x : a, y : a :: x == y;
#end

/--
info: z3 Core.IrrelevantAxiomsMode.Off: [l_false ❓ unknown, l_poly ❓ unknown]
z3 Core.IrrelevantAxiomsMode.Precise: [l_false ❌ fail, l_poly ❓ unknown (counterexample not confirmed: the lemma l_poly as declared is not shown false)]
cvc5 Core.IrrelevantAxiomsMode.Off: [l_false ❌ fail, l_poly ❓ unknown (counterexample not confirmed: the lemma l_poly as declared is not shown false)]
cvc5 Core.IrrelevantAxiomsMode.Precise: [l_false ❌ fail, l_poly ❓ unknown (counterexample not confirmed: the lemma l_poly as declared is not shown false)]
-/
#guard_msgs in
#eval show IO Unit from do
  for s in ["z3", "cvc5"] do
    for pr in [Core.IrrelevantAxiomsMode.Off, .Precise] do
      let rs ← Core.verify lemmaAx (options := { Core.VerifyOptions.quiet with
        solver := s, vcgen := .wp, celMode := some .gating, removeIrrelevantAxioms := pr })
      IO.println s!"{s} {repr pr}: {rs.toList.map fun (r : Core.VCResult) =>
        s!"{r.obligation.label} {r.formatOutcome}"}"

-- The fact recheck's time limit: a fifth of the solver's, at least 2 s, at most the solver's;
-- with no solver limit, that of the default limit.
#guard [0, 1, 10, 30].map Core.factRecheckTimeout == [2, 1, 2, 6]

-- The recheck's options: no cvc5 retry with `--full-saturate-quant`, so no retry flags and no
-- longer limit than `factRecheckTimeout`, even when the run asks for the retry.
#guard
  let o := Core.factRecheckOptions { Core.VerifyOptions.default with
    solver := "cvc5", cvc5RetryFullSaturateQuant := true, cvc5RetryTimeout := 60 }
  Core.SMT.cvc5RetryFlags o == #[] && o.solverTimeout == 2 && !o.incremental &&
    o.solverWallClockLimit == 3000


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

/-- A false ground lemma beside a consistent quantified axiom the model satisfies. Neither vcgen
    sends it to the fact recheck: under each the lift demotes it first (`VCResult.liftDemotion?`:
    the lemma as declared is not shown false, since its assumptions hold the quantified axiom,
    which does not evaluate). So `lc` stays `❓ unknown`, and the
    recheck has no ground-lemma path to confirm. The positive controls the recheck itself
    confirms are `quantInt`'s `ybig`, `quantBox`, `quantAnon` and `anonClash` above, and
    `CounterexampleProbesTest`'s `probedDistinct`. -/
private def groundLemmaAx :=
#strata
program Core;
function f(x : int) : int;
axiom [fbit]: forall x : int :: f(x) == 0 || f(x) == 1;
lemma [lc]: int.gt(1, 2);
#end

-- The ground-lemma path through the fact recheck, under `--cel-mode gating` and precise pruning,
-- each vcgen, z3 and cvc5: the false-axiom programs of `recAxiomLemma`, `ufAxiomLemma` and
-- `prunedAxiomLemma` hold vacuously and never turn `❌ fail`, and neither they nor the consistent
-- `groundLemmaAx` reach the recheck: the lift demotes each lemma first.
/--
info: recAxiomLemma z3 Core.VCGenMode.symbolic: [lc ❓ unknown (counterexample not confirmed: the lemma lc as declared is not shown false)]
recAxiomLemma z3 Core.VCGenMode.wp: [lc ❓ unknown (counterexample not confirmed: the lemma lc as declared is not shown false)]
recAxiomLemma cvc5 Core.VCGenMode.symbolic: [lc ❓ unknown (counterexample not confirmed: the lemma lc as declared is not shown false)]
recAxiomLemma cvc5 Core.VCGenMode.wp: [lc ❓ unknown (counterexample not confirmed: the lemma lc as declared is not shown false)]
ufAxiomLemma z3 Core.VCGenMode.symbolic: [lc ❓ unknown (counterexample not confirmed: the lemma lc as declared is not shown false)]
ufAxiomLemma z3 Core.VCGenMode.wp: [lc ❓ unknown (counterexample not confirmed: the lemma lc as declared is not shown false)]
ufAxiomLemma cvc5 Core.VCGenMode.symbolic: [lc ❓ unknown (counterexample not confirmed: the lemma lc as declared is not shown false)]
ufAxiomLemma cvc5 Core.VCGenMode.wp: [lc ❓ unknown (counterexample not confirmed: the lemma lc as declared is not shown false)]
prunedAxiomLemma z3 Core.VCGenMode.symbolic: [lz ❓ unknown (counterexample not confirmed: the lemma lz as declared is not shown false)]
prunedAxiomLemma z3 Core.VCGenMode.wp: [lz ❓ unknown (counterexample not confirmed: the lemma lz as declared is not shown false)]
prunedAxiomLemma cvc5 Core.VCGenMode.symbolic: [lz ❓ unknown (counterexample not confirmed: the lemma lz as declared is not shown false)]
prunedAxiomLemma cvc5 Core.VCGenMode.wp: [lz ❓ unknown (counterexample not confirmed: the lemma lz as declared is not shown false)]
groundLemmaAx z3 Core.VCGenMode.symbolic: [lc ❓ unknown (counterexample not confirmed: the lemma lc as declared is not shown false)]
groundLemmaAx z3 Core.VCGenMode.wp: [lc ❓ unknown (counterexample not confirmed: the lemma lc as declared is not shown false)]
groundLemmaAx cvc5 Core.VCGenMode.symbolic: [lc ❓ unknown (counterexample not confirmed: the lemma lc as declared is not shown false)]
groundLemmaAx cvc5 Core.VCGenMode.wp: [lc ❓ unknown (counterexample not confirmed: the lemma lc as declared is not shown false)]
-/
#guard_msgs in
#eval show IO Unit from do
  for (nm, pgm) in [("recAxiomLemma", recAxiomLemma), ("ufAxiomLemma", ufAxiomLemma),
      ("prunedAxiomLemma", prunedAxiomLemma), ("groundLemmaAx", groundLemmaAx)] do
    for s in ["z3", "cvc5"] do
      for v in [Core.VCGenMode.symbolic, .wp] do
        let rs ← Core.verify pgm (options := { Core.VerifyOptions.quiet with
          solver := s, vcgen := v, celMode := some .gating, removeIrrelevantAxioms := .Precise })
        IO.println s!"{nm} {s} {repr v}: {rs.toList.filter (fun (r : Core.VCResult) =>
          r.obligation.label ∈ ["lc", "lz"]) |>.map fun r =>
          s!"{r.obligation.label} {r.formatOutcome}"}"

end Strata.CounterexampleAxiomGateTest

end
