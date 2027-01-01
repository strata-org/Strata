/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
import StrataDDM.Integration.Lean.HashCommands

/-! # Counterexample replay with the solver's values of applications

Under `--cel-mode gating` the verifier asks the solver for the value of each application the
replay's factory may not evaluate (`Core.Counterexample.ProbeEncode`): an uninterpreted
function or constant, also one reached through the body of another function, an integer
division or remainder, a bitvector shift, a datatype selector.
The replay evaluates those applications to the model's values (`Core.extendProbes`), so a
failure whose path needs one of them is confirmed. An integer division or remainder by zero
has a value without probes too: the model's where the probe table gives one
(`Core.extendModelDivZero`), the standard model's (Lean's, `Core.extendDivZero`) elsewhere, so a
failure that holds at Lean's value is confirmed without probes. Under `off` and `advisory`
nothing is probed, and no model lists a probe constant. -/

meta section

namespace Strata.CounterexampleProbesTest

/-- The failing path takes the branch where the uninterpreted `g(x)` is not positive. -/
private def ufBranch :=
#strata
program Core;
function g (x : int) : int;
procedure P(x: int, out a: int)
{
  if (int.gt(g(x), 0)) { a := 1; } else { a := 2; }
  check [aOne]: a == 1;
};
#end

/-- The failing path reads the uninterpreted constant `n`. -/
private def ufConst :=
#strata
program Core;
function n () : int;
procedure Q(out a: int)
{
  a := n();
  check [aZero]: a == 0;
};
#end

/-- The failing path reads the uninterpreted `h` through the body of `g`. -/
private def throughBody :=
#strata
program Core;
function h (x : int) : int;
function g (x : int) : int { h(x) }
procedure U(x: int, out a: int)
{
  a := g(x);
  check [aZero]: a == 0;
};
#end

/-- An assertion after an integer division by zero. Without a probe table the replay gives
    `int.div(x, 0)` Lean's value, `0`, so the first check's model is confirmed and nothing is
    probed. -/
private def intDiv :=
#strata
program Core;
procedure R(x: int, y: int, out a: int)
{
  assume [yz]: y == 0;
  a := int.div(x, y);
  check [aOne]: a == 1;
};
#end

/-- A shift by more than the width, whose value is SMT-LIB's: zero. -/
private def wideShift :=
#strata
program Core;
procedure S(x: bv W8, out r: bv W8)
{
  assume [xOne]: x == bv{8}(1);
  r := bv8.shl(x, bv{8}(9));
  check [rOne]: r == bv{8}(1);
};
#end

/-- A selector applied to the other constructor, which the failing path reads. -/
private def selector :=
#strata
program Core;
datatype Tree { Leaf(v: int), Node(l: Tree) };
procedure T(t: Tree, out a: int)
{
  assume [isNode]: Tree..isNode(t);
  a := Tree..v!(t);
  check [aZero]: a == 0;
};
#end

/-- The verdicts of `pgm` under each vcgen and the CEL mode `mode`, with whether any model
    names a probe constant. -/
private def verdicts (pgm : StrataDDM.SourcedProgram) (mode : Core.CELMode := .gating) :
    IO Unit := do
  for v in [Core.VCGenMode.symbolic, .wp] do
    let rs ← Core.verify pgm
      (options := { Core.VerifyOptions.quiet with
        vcgen := v, celMode := mode, solverTimeout := 60 })
    let probed := rs.toList.any fun (r : Core.VCResult) =>
      r.lexprModel.any (Core.isProbeName ·.1.name) || !r.probeTable.isEmpty
    IO.println s!"{repr v}: {rs.toList.map fun (r : Core.VCResult) =>
      s!"{r.obligation.label} {r.formatOutcome}"} probed: {probed}"

/--
info: Core.VCGenMode.symbolic: [aOne ❌ fail] probed: true
Core.VCGenMode.wp: [aOne ❌ fail] probed: true
-/
#guard_msgs in
#eval verdicts ufBranch

/--
info: Core.VCGenMode.symbolic: [aZero ❌ fail] probed: true
Core.VCGenMode.wp: [aZero ❌ fail] probed: true
-/
#guard_msgs in
#eval verdicts ufConst

/--
info: Core.VCGenMode.symbolic: [aZero ❌ fail] probed: true
Core.VCGenMode.wp: [aZero ❌ fail] probed: true
-/
#guard_msgs in
#eval verdicts throughBody

/--
info: Core.VCGenMode.symbolic: [aOne ❌ fail] probed: false
Core.VCGenMode.wp: [aOne ❌ fail] probed: false
-/
#guard_msgs in
#eval verdicts intDiv

/--
info: Core.VCGenMode.symbolic: [rOne ❌ fail] probed: true
Core.VCGenMode.wp: [rOne ❌ fail] probed: true
-/
#guard_msgs in
#eval verdicts wideShift

/--
info: Core.VCGenMode.symbolic: [aZero ❌ fail] probed: true
Core.VCGenMode.wp: [aZero ❌ fail] probed: true
-/
#guard_msgs in
#eval verdicts selector

/-- A valid assertion whose proof needs a quantified axiom constraining the uninterpreted `f`: a
    solver that cannot instantiate the axiom answers `unknown` with a candidate model, and a
    probe table is read only from the model of a `sat` answer, so the assertion is not reported
    failing. -/
private def axiomConstrained :=
#strata
program Core;
function f (x : int) : int;
axiom [pos]: forall x : int :: int.gt(f(int.mul(x, x)), int.mul(x, 0));
procedure P(y: int, out a: int)
{
  assume [ySq]: int.ge(y, 0);
  a := f(int.mul(y, y));
  check [aPos]: int.gt(a, 0);
};
#end

/-- The verdicts of `pgm` under each vcgen, `--cel-mode gating` and cvc5. -/
private def cvc5Verdicts (pgm : StrataDDM.SourcedProgram) : IO Unit := do
  for v in [Core.VCGenMode.symbolic, .wp] do
    let rs ← Core.verify pgm (options := { Core.VerifyOptions.quiet with
      vcgen := v, celMode := .gating, solver := "cvc5", solverTimeout := 60 })
    IO.println s!"{repr v}: {rs.toList.map fun (r : Core.VCResult) =>
      s!"{r.obligation.label} {r.formatOutcome}"}"

/--
info: Core.VCGenMode.symbolic: [aPos ❓ unknown (counterexample not confirmed: its replay cannot evaluate the assumption 'pos')]
Core.VCGenMode.wp: [aPos ❓ unknown (counterexample not confirmed: its replay cannot evaluate an expression it reaches)]
-/
#guard_msgs in
#eval cvc5Verdicts axiomConstrained

/-- A valid assertion whose axiom on the uninterpreted `f` has a trigger the query never
    matches: z3 answers `unknown`, so nothing is probed from its answer and the assertion is not
    reported failing. -/
private def axiomUnmatched :=
#strata
program Core;
function f (x : int) : int;
function g (x : int) : int;
axiom [pos]: forall x : int :: { g(x) } int.gt(f(x), 0);
procedure P(y: int, out a: int)
{
  a := f(y);
  check [aPos]: int.gt(a, 0);
};
#end

/--
info: Core.VCGenMode.symbolic: [aPos ❓ unknown (counterexample not confirmed: its replay cannot evaluate the assumption 'pos')] probed: false
Core.VCGenMode.wp: [aPos ❓ unknown (counterexample not confirmed: its replay cannot evaluate an expression it reaches)] probed: false
-/
#guard_msgs in
#eval verdicts axiomUnmatched

/-- The failing path needs the constant `n`, whose axiom `n() == 5` makes the assertion valid.
    Aggressive irrelevant-axiom removal leaves the axiom out of the query; the probed query adds it
    back, since it constrains the probed `n`, so its answer is `unsat` and the assertion is not
    reported failing. -/
private def prunedAxiom :=
#strata
program Core;
function n () : int;
axiom [nFive]: n() == 5;
procedure Q(out a: int)
{
  if (n() == 5) { a := 1; } else { a := 2; }
  check [aOne]: a == 1;
};
#end

/-- The same with the axiom on the bodied function `f`, whose body reads `n`: the axiom reaches
    the probed `n` only through that body (`constrainedFunctions`), and the probed query adds it
    back. -/
private def prunedBodiedAxiom :=
#strata
program Core;
function n () : int;
function f () : int { n() }
axiom [fFive]: f() == 5;
procedure Q(out a: int)
{
  if (n() == 5) { a := 1; } else { a := 2; }
  check [aOne]: a == 1;
};
#end

/-- An axiom that reaches the probed `g` only through another axiom: `A1` relates `g` to `h`, `A2`
    fixes `h(0)`. Both are left out of the query, and the probed query adds both back. -/
private def prunedLinkedAxioms :=
#strata
program Core;
function g (x : int) : int;
function h (x : int) : int;
axiom [A1]: forall x : int :: g(x) == h(x);
axiom [A2]: h(0) == 5;
procedure Q(out a: int)
{
  if (g(0) == 5) { a := 1; } else { a := 2; }
  check [aOne]: a == 1;
};
#end

/-- Two left-out axioms that share only the interpreted `int.lt`: `A1` constrains the probed `g`
    and is added back, `B` constrains the unrelated `k` and stays out, so the probed query has no
    quantifier. The replay confirms no counterexample of a query pruning dropped a fact from
    (`liftConfirmsOf`), so the failure stays `❓ unknown`. -/
private def prunedSharedBuiltin :=
#strata
program Core;
function g (x : int) : int;
function k (x : int) : int;
axiom [A1]: int.lt(g(0), 1000);
axiom [B]: forall x : int :: int.lt(k(x), int.add(x, 1));
procedure P(out a: int)
{
  if (int.gt(g(0), 0)) { a := 1; } else { a := 2; }
  check [aOne]: a == 1;
};
#end

/-- Two left-out axioms linked only through the partial `Sequence.select!` out of range: `A1`
    relates the probed `g` to it and `A2` fixes it, so both are added back and the valid assertion
    is not reported failing. -/
private def prunedPartialLink :=
#strata
program Core;
function g (x : int) : int;
axiom [A1]: g(0) == Sequence.select!(Sequence.empty<int>(), 0);
axiom [A2]: Sequence.select!(Sequence.empty<int>(), 0) == 5;
procedure Q(out a: int)
{
  if (g(0) == 5) { a := 1; } else { a := 2; }
  check [aOne]: a == 1;
};
#end

/-- The verdicts of `pgm` under each vcgen, `--cel-mode gating` and aggressive irrelevant-axiom
    removal. -/
private def prunedVerdicts (pgm : StrataDDM.SourcedProgram) : IO Unit := do
  for v in [Core.VCGenMode.symbolic, .wp] do
    let rs ← Core.verify pgm (options := { Core.VerifyOptions.quiet with
      vcgen := v, celMode := .gating, removeIrrelevantAxioms := .Aggressive,
      solverTimeout := 60 })
    IO.println s!"{repr v}: {rs.toList.map fun (r : Core.VCResult) =>
      s!"{r.obligation.label} {r.formatOutcome}"} probes: {rs.toList.map (·.probeTable.length)}"

/-- Whether the query whose context is `ctx` is probed: it declares a probe constant. -/
private def isProbed (ctx : Core.SMT.Context) : Bool :=
  ctx.ufs.toArray.any (·.id.startsWith "$__probe")

/-- `Core.mkDischargeFn`, running `pre` first on each query: on the run's options, the temporary
    directory, the obligation's label, the query's assumptions and context, and the checks it
    asks for (satisfiability, validity). -/
private def dischargeAfter (pre : Core.VerifyOptions → System.FilePath → String →
    List Strata.SMT.Term → Core.SMT.Context → Bool → Bool → IO Unit) : Core.MkDischargeFn :=
  fun options counter tempDir vars md label termCache captured pctx =>
    fun assumptions obligation ctx sat valid varDefs varDecls => do
      pre options tempDir label assumptions ctx sat valid
      Core.mkDischargeFn options counter tempDir vars md label termCache captured pctx
        assumptions obligation ctx sat valid varDefs varDecls

/-- Under `gating` and aggressive irrelevant-axiom removal, for each vcgen, whether `pgm`'s probed
    query is made and whether it assumes a quantified formula. -/
private def probedQueryQuantified (pgm : StrataDDM.SourcedProgram) : IO Unit := do
  for v in [Core.VCGenMode.symbolic, .wp] do
    let seen ← IO.mkRef ([] : List Bool)
    let record := dischargeAfter fun _ _ _ assumptions ctx _ _ => do
      if isProbed ctx then seen.modify (· ++ [assumptions.any (· matches .quant ..)])
    let _ ← Core.verify pgm (options := { Core.VerifyOptions.quiet with
      vcgen := v, celMode := .gating, removeIrrelevantAxioms := .Aggressive,
      solverTimeout := 60 })
      (mkDischarge := record)
    IO.println s!"{repr v}: probed queries quantified: {← seen.get}"

/--
info: Core.VCGenMode.symbolic: [aOne ✅ pass] probes: [0]
Core.VCGenMode.wp: [aOne ✅ pass] probes: [0]
-/
#guard_msgs in
#eval prunedVerdicts prunedAxiom

/--
info: Core.VCGenMode.symbolic: [aOne ✅ pass] probes: [0]
Core.VCGenMode.wp: [aOne ✅ pass] probes: [0]
-/
#guard_msgs in
#eval prunedVerdicts prunedBodiedAxiom

/--
info: Core.VCGenMode.symbolic: [aOne ✅ pass] probes: [0]
Core.VCGenMode.wp: [aOne ✅ pass] probes: [0]
-/
#guard_msgs in
#eval prunedVerdicts prunedLinkedAxioms

/--
info: Core.VCGenMode.symbolic: [aOne ❓ unknown (counterexample not confirmed: its replay cannot evaluate an expression it reaches)] probes: [0]
Core.VCGenMode.wp: [aOne ❓ unknown (counterexample not confirmed: its replay cannot evaluate an expression it reaches)] probes: [0]
-/
#guard_msgs in
#eval prunedVerdicts prunedSharedBuiltin

/--
info: Core.VCGenMode.symbolic: probed queries quantified: [false]
Core.VCGenMode.wp: probed queries quantified: [false]
-/
#guard_msgs in
#eval probedQueryQuantified prunedSharedBuiltin

/--
info: Core.VCGenMode.symbolic: [aOne ❓ unknown (counterexample not confirmed: its replay cannot evaluate an expression it reaches)] probes: [0]
Core.VCGenMode.wp: [aOne ❓ unknown (counterexample not confirmed: its replay cannot evaluate an expression it reaches)] probes: [0]
-/
#guard_msgs in
#eval prunedVerdicts prunedPartialLink

/-- A failure on both branches of a test of the uninterpreted constant `n`, whose axiom `nFive`
    aggressive irrelevant-axiom removal leaves out of the query under `--vcgen symbolic` (under
    `wp` the query keeps it). The probed query adds `nFive` back (`readdedAxioms`), so its model
    gives `n()` the value `5`, satisfies the pruned axiom and passes the whole-obligation check
    (`liftConfirmsOf`): `❌ fail`. Without the re-added axiom z3's model of the probed
    query sets `n() != 5`, fails that check, and the failure stays `❓ unknown`. -/
private def prunedReadded :=
#strata
program Core;
function n () : int;
axiom [nFive]: n() == 5;
procedure Q(x: int, out a: int)
{
  if (int.gt(n(), 4)) { a := x; } else { a := int.mul(x, 1); }
  check [aPos]: int.gt(a, 0);
};
#end

/--
info: Core.VCGenMode.symbolic: [aPos ❌ fail] probes: [1]
Core.VCGenMode.wp: [aPos ❌ fail] probes: [1]
-/
#guard_msgs in
#eval prunedVerdicts prunedReadded

/-- A left-out quantified axiom sharing only total real or string operators with a re-added one
    stays out of the probed query, which then has no quantifier. -/
private def prunedSharedReal :=
#strata
program Core;
function g (x : int) : int;
function k (x : int) : real;
axiom [A1]: int.lt(g(0), 1000) && real.lt(real.add(1.0, 1.0), 3.0);
axiom [B]: forall x : int :: real.lt(real.add(k(x), 1.0), 3.0);
procedure P(out a: int)
{
  if (int.gt(g(0), 0)) { a := 1; } else { a := 2; }
  check [aOne]: a == 1;
};
#end

private def prunedSharedStr :=
#strata
program Core;
function g (x : int) : int;
function k (x : int) : string;
axiom [A1]: int.lt(g(0), 1000) && int.lt(str.len("ab"), 3);
axiom [B]: forall x : int :: int.lt(str.len(k(x)), 3);
procedure P(out a: int)
{
  if (int.gt(g(0), 0)) { a := 1; } else { a := 2; }
  check [aOne]: a == 1;
};
#end

#guard Core.isTotalOperator "Bv8.Extract_7_0" && Core.isTotalOperator "Real.Lt" &&
  Core.isTotalOperator "Str.Concat" && !Core.isTotalOperator "Real.Div" &&
  !Core.isTotalOperator "Bv8.UDiv" && !Core.isTotalOperator "Bv8.Shl"

/--
info: Core.VCGenMode.symbolic: probed queries quantified: [false]
Core.VCGenMode.wp: probed queries quantified: [false]
-/
#guard_msgs in
#eval probedQueryQuantified prunedSharedReal

/--
info: Core.VCGenMode.symbolic: probed queries quantified: [false]
Core.VCGenMode.wp: probed queries quantified: [false]
-/
#guard_msgs in
#eval probedQueryQuantified prunedSharedStr

/-- A failure that needs the probed `g(0)`, in a program with a `distinct` declaration, which
    the replay does not read: the second check is made, and its replay does not confirm a
    counterexample that may violate a program-level fact (`VCResult.liftConfirmsOf`), so the
    failure stays `❓ unknown`, with the reason of the first lift, whose replay cannot evaluate
    the unprobed `g(0)`. With the axiom `ax` on `g(0)` instead, which the probe lets the VC
    check evaluate, the model is genuine and the failure is `❌ fail`. -/
private def probedDistinct :=
#strata
program Core;
function g (x : int) : int;
const c1 : int;
const c2 : int;
distinct [cs]: [c1, c2];
procedure P(out a: int)
{
  if (int.gt(g(0), 0)) { a := 1; } else { a := 2; }
  check [aOne]: a == 1;
};
#end

private def probedAxiom :=
#strata
program Core;
function g (x : int) : int;
axiom [ax]: int.lt(g(0), 1000);
procedure P(out a: int)
{
  if (int.gt(g(0), 0)) { a := 1; } else { a := 2; }
  check [aOne]: a == 1;
};
#end

/--
info: Core.VCGenMode.symbolic: [aOne ❓ unknown (counterexample not confirmed: its replay cannot evaluate an expression it reaches)] probed: false
Core.VCGenMode.wp: [aOne ❓ unknown (counterexample not confirmed: its replay cannot evaluate an expression it reaches)] probed: false
-/
#guard_msgs in
#eval verdicts probedDistinct .gating

/--
info: Core.VCGenMode.symbolic: [aOne ❌ fail] probed: true
Core.VCGenMode.wp: [aOne ❌ fail] probed: true
-/
#guard_msgs in
#eval verdicts probedAxiom .gating

/-! `VCResult.liftConfirmsFail`, by which `verifyPipeline` both makes a second check for a
result and reports a probed result: a lone claim, a `sat` gated check, and a replay that
confirms the counterexample (`VCResult.liftConfirms`). -/

/-- A counterexample at the statement `assert [t]: false` in the empty store. -/
private def claimCex : Imperative.CexA Core.Expression Core.Command :=
  { cfg := Imperative.IConfig.stmt (.cmd (.cmd (.check "t" _root_.Core.Core.false #[])))
      (.ofStore (fun _ => none) Core.Factory)
    oracle := [] }

/-- An assertion result whose gated (validity) check is `sat` and whose lift is a lone claim,
    with `confirms` as its `liftConfirms`. -/
private def claimed (confirms : Bool) (claim : Bool := true) : Core.VCResult :=
  { obligation := { label := "t", property := .assert, assumptions := [],
                    obligation := _root_.Core.Core.false, metadata := #[] }
    outcome := .ok { satisfiabilityProperty := .unsat, validityProperty := .sat [] }
    reconstruction := .reconstructed
      (if claim then ⟨[], .confirmed claimCex 1⟩ else ⟨[claimCex], .unconfirmed .notGenuine⟩)
    liftConfirms := confirms }

#guard (claimed true).liftConfirmsFail
#guard !(claimed false).liftConfirmsFail
#guard !(claimed true (claim := false)).liftConfirmsFail
#guard !({ claimed true with
  outcome := .ok { satisfiabilityProperty := .unsat, validityProperty := .unknown (some []) } }
  : Core.VCResult).liftConfirmsFail

/-! A probe entry applies at the type annotation it was read at (`probeEval`): two instances of
the nullary polymorphic `f<T>() : T`, at `int` and at `bool`, whose arguments are equal once types
are erased, keep their own values, and an application without an annotation gets none. -/

private def instTable : _root_.Core.ProbeTable :=
  [{ fn := "f", ty := .int, args := [], value := .intConst default 5 },
   { fn := "f", ty := .bool, args := [], value := .boolConst default true }]

#guard _root_.Core.probeEval instTable "f" default (some .int) [] == some (.intConst default 5)
#guard _root_.Core.probeEval instTable "f" default (some .bool) [] == some (.boolConst default true)
#guard (_root_.Core.probeEval instTable "f" default none []).isNone
#guard (_root_.Core.probeEval instTable "f" default (some .string) []).isNone

/-- A bodiless polymorphic function used at one type: the obligation applies its monomorphized
    copy, whose probe the lift's factory, which has only the polymorphic `f`, does not read, so
    the failure is not recovered: `❓ unknown`. -/
private def probedPolymorphic :=
#strata
program Core;
function f<T>(y: T) : T;
procedure Q(x: int)
{
  check [fPos]: int.gt(f(x), 0);
};
#end

/--
info: Core.VCGenMode.symbolic: [fPos ❓ unknown (counterexample not confirmed)] probed: false
Core.VCGenMode.wp: [fPos ❓ unknown (counterexample not confirmed)] probed: false
-/
#guard_msgs in
#eval verdicts probedPolymorphic .gating

/-- A failure whose obligation assumes the axiom `k5` on the uninterpreted constant `k`: the VC
    check cannot evaluate the axiom without `k`'s value, so the replay does not confirm the first
    check's counterexample; the probe for `k`, taken from the axiom, gives the VC check that value,
    the model is then genuine, and the failure is `❌ fail`. -/
private def probedConstAxiom :=
#strata
program Core;
const k : int;
axiom [k5]: k == 5;
procedure Q(x: int)
{
  check [big]: int.gt(x, 5);
};
#end

/--
info: Core.VCGenMode.symbolic: [big ❌ fail] probed: true
Core.VCGenMode.wp: [big ❌ fail] probed: true
-/
#guard_msgs in
#eval verdicts probedConstAxiom .gating

/-- Two false lemmas whose counterexamples need the probed `g`: under `--vcgen wp` the monomorphic
    `l_gmono` is `❌ fail`, while the pipeline rewrites the polymorphic `l_gpoly` (its type
    parameter made an opaque type), so the lift demotes its counterexample (`VCResult.liftDemotion`)
    and no probed result is reported for it: it stays `❓ unknown`, with the probed lift's
    reason, labelled as the probed model's (`VCResult.probedReasons`). -/
private def probedLemmas :=
#strata
program Core;
function g (x : int) : int;
lemma [l_gpoly] <a>: forall x : a, y : a :: (x == y) || int.gt(g(0), 0);
lemma [l_gmono]: forall x : int :: int.gt(g(x), 0);
#end

/--
info: [l_gpoly ❓ unknown (counterexample not confirmed: with the probed model, the lemma l_gpoly as declared is not shown false) 0, l_gmono ❌ fail 1]
-/
#guard_msgs in
#eval do
  let rs ← Core.verify probedLemmas (options := { Core.VerifyOptions.quiet with
    vcgen := .wp, celMode := .gating, solverTimeout := 60 })
  IO.println s!"{rs.toList.map fun (r : Core.VCResult) =>
    s!"{r.obligation.label} {r.formatOutcome} {r.probeTable.length}"}"

/-- A failure past a call whose `free ensures` `h_lt` the body breaks: the first lift's replay
    cannot evaluate the uninterpreted `g(x)`; the probed lift evaluates it and stops at `h_lt`.
    The result reports the probed lift's reason, which names `h_lt`, in place of the
    `cannotEvaluateExpr` (`VCResult.yieldGenericStop`, on the stop `VCResult.probedReasons`
    returns), under each VC generator and merge mode. -/
private def stopNoAssume :=
#strata
program Core;
function g (k : int) : int;
procedure H(a : int, out r : int)
spec { free ensures [h_lt]: int.lt(r, 10); }
{ r := 20; };
procedure F(x : int)
{
  var y : int := g(x);
  var r : int := 0;
  call H(x, out r);
  check [t]: int.gt(int.add(x, y), 0);
};
#end

/--
info: Core.VCGenMode.symbolic: [t ❓ unknown (counterexample not confirmed: with the probed model, its replay stops at the assumption 'h_lt', which the counterexample breaks) some (Imperative.CexLift.UnconfirmedReason.notGenuine)]
Core.VCGenMode.wp: [t ❓ unknown (counterexample not confirmed: with the probed model, its replay stops at the assumption 'h_lt', which the counterexample breaks) some (Imperative.CexLift.UnconfirmedReason.notGenuine)]
Core.VCGenMode.symexec (Core.MergeMode.always): [t ❓ unknown (counterexample not confirmed: with the probed model, its replay stops at the assumption 'h_lt', which the counterexample breaks) some (Imperative.CexLift.UnconfirmedReason.notGenuine)]
Core.VCGenMode.symexec (Core.MergeMode.never): [t ❓ unknown (counterexample not confirmed: with the probed model, its replay stops at the assumption 'h_lt', which the counterexample breaks) some (Imperative.CexLift.UnconfirmedReason.notGenuine)]
Core.VCGenMode.symexec (Core.MergeMode.pathsAbove 2): [t ❓ unknown (counterexample not confirmed: with the probed model, its replay stops at the assumption 'h_lt', which the counterexample breaks) some (Imperative.CexLift.UnconfirmedReason.notGenuine)]
-/
#guard_msgs in
#eval do
  for v in [Core.VCGenMode.symbolic, .wp, .symexec .always, .symexec .never,
      .symexec (.pathsAbove 2)] do
    let rs ← Core.verify stopNoAssume (options := { Core.VerifyOptions.quiet with
      vcgen := v, celMode := .gating, solverTimeout := 60 })
    IO.println s!"{repr v}: {rs.toList.map fun (r : Core.VCResult) =>
      s!"{r.obligation.label} {r.formatOutcome} {repr r.liftUnconfirmed}"}"

/-- A result for the obligation `false` whose lift reports the reason `u` with the text `d`,
    with a work share of 100 steps. -/
private def unconfirmed (u : Imperative.CexLift.UnconfirmedReason) (d : Option String) :
    Core.VCResult :=
  { obligation := { label := "t", property := .assert, assumptions := [],
                    obligation := .boolConst default false, metadata := .empty },
    outcome := .error (.encoding "unused"), liftStageShare := some 100,
    liftUnconfirmed := some u, liftDemotion := d }

/-- The reason fields of `r` after `VCResult.yieldGenericStop` with the probed reason and stop
    `o`. -/
private def yielded (r : Core.VCResult)
    (o : Option String × Option Imperative.CexLift.UnconfirmedReason) :
    Option String × Option Imperative.CexLift.UnconfirmedReason :=
  let r := r.yieldGenericStop o.1 o.2
  (r.liftDemotion, r.liftUnconfirmed)

/-- A probed lift's reason and stop, which name the assumption `h_lt`. -/
private def probedStop : Option String × Option Imperative.CexLift.UnconfirmedReason :=
  (some ("with the probed model, its replay stops at the assumption " ++
    "'h_lt', which the counterexample breaks"), some (.stopsAt "h_lt"))

/-- The text of `cannotEvaluateExpr`. -/
private def generic : String := "its replay cannot evaluate an expression it reaches"

#guard (unconfirmed .notGenuine none).unconfirmedText .cannotEvaluateExpr == some generic

/-! `VCResult.yieldGenericStop`: a lemma demotion text stays, with its `cannotEvaluateExpr`; a
`cannotEvaluateExpr` alone gives way, to not genuine, or, when it ran out, to the work budget
followed by the probed reason; a probed reason that is itself `cannotEvaluateExpr` leaves the
result unchanged, and so does a CFG lift. -/

#guard yielded
    (unconfirmed .cannotEvaluateExpr (some "the lemma l as declared is not shown false"))
    probedStop ==
  (some "the lemma l as declared is not shown false", some .cannotEvaluateExpr)
#guard yielded (unconfirmed .cannotEvaluateExpr (some generic)) probedStop ==
  (none, some .notGenuine)
#guard yielded (unconfirmed (.outOfWorkAnd .cannotEvaluateExpr)
    (some s!"the replay ran out of its work budget (100 steps), and {generic}")) probedStop ==
  (some ("the replay ran out of its work budget (100 steps), and with the probed model, " ++
    "its replay stops at the assumption 'h_lt', which the counterexample breaks"),
    some .outOfWork)
#guard yielded (unconfirmed .cannotEvaluateExpr (some generic))
    (some s!"with the probed model, {generic}", some .cannotEvaluateExpr) ==
  (some generic, some .cannotEvaluateExpr)
#guard yielded ({ unconfirmed .cannotEvaluateExpr (some generic) with
    reconstruction := .reconstructedCFG .empty }) probedStop ==
  (some generic, some .cannotEvaluateExpr)
#guard yielded ({ unconfirmed (.outOfWorkAnd .cannotEvaluateExpr)
    (some s!"the replay ran out of its work budget (100 steps), and {generic}") with
    reconstruction := .reconstructedCFG .empty }) probedStop ==
  (some s!"the replay ran out of its work budget (100 steps), and {generic}",
    some (.outOfWorkAnd .cannotEvaluateExpr))

/-- A probed lift that runs out of its work budget and stops at an expression it cannot
    evaluate, with its own work share and its reason's text (`VCResult.unconfirmedText`): the
    work budget, then the text of `cannotEvaluateExpr`. -/
private def probedGenericBudget : Core.VCResult :=
  let r := unconfirmed (.outOfWorkAnd .cannotEvaluateExpr) none
  { r with liftDemotion := r.unconfirmedText (.outOfWorkAnd .cannotEvaluateExpr) }

/-! `VCResult.probedReasons` gives the work budget, the text of `cannotEvaluateExpr` as the
probed model's, and the stop `cannotEvaluateExpr` for that lift, so that a result whose stop is
`cannotEvaluateExpr` keeps it. -/

#guard probedGenericBudget.liftDemotion ==
  some s!"the replay ran out of its work budget (100 steps), and {generic}"
#guard probedGenericBudget.probedReasons ==
  (some "the replay ran out of its work budget (100 steps)",
    some s!"with the probed model, {generic}", some .cannotEvaluateExpr)
#guard yielded (unconfirmed .cannotEvaluateExpr (some generic))
    probedGenericBudget.probedReasons.2 ==
  (some generic, some .cannotEvaluateExpr)

/-- A probed lift that runs out of its work budget and stops at an expression it cannot
    evaluate, whose demotion is the work budget alone (as a CFG lift gives it when its model run
    leaves no step). -/
private def probedBudget : Core.VCResult :=
  unconfirmed (.outOfWorkAnd .cannotEvaluateExpr)
    (some "the replay ran out of its work budget (100 steps)")

/-! `VCResult.probedReasons` gives that lift the work budget and no other reason, so that a
result whose stop is `cannotEvaluateExpr` keeps it. A probed demotion that is the work budget
with another step count is kept as the probed model's. -/

#guard probedBudget.probedReasons ==
  (some "the replay ran out of its work budget (100 steps)", none, none)
#guard yielded (unconfirmed .cannotEvaluateExpr (some generic))
    probedBudget.probedReasons.2 ==
  (some generic, some .cannotEvaluateExpr)
#guard (unconfirmed .outOfWork
    (some "the replay ran out of its work budget (37 steps)")).probedReasons ==
  (some "the replay ran out of its work budget (100 steps)",
    some "with the probed model, the replay ran out of its work budget (37 steps)", none)

/-- A probed lift that stops at an expression it cannot evaluate, whose demotion is a lemma's
    text. -/
private def probedLemma : Core.VCResult :=
  unconfirmed .cannotEvaluateExpr (some "the lemma l as declared is not shown false")

/-! `VCResult.probedReasons` gives that lift the lemma's text as the probed model's, with no
stop, so that a result whose only reason is the text of `cannotEvaluateExpr` gives way to it. -/

#guard probedLemma.probedReasons ==
  (none, some "with the probed model, the lemma l as declared is not shown false", none)
#guard yielded (unconfirmed .cannotEvaluateExpr (some generic)) probedLemma.probedReasons.2 ==
  (none, some .notGenuine)

/-- A parameter named like a probe constant: it is reported in the model, and no probe constant
    takes its name. -/
private def probeNamedParam :=
#strata
program Core;
function g (x : int) : int;
procedure P(|$__probe.0|: int, out a: int)
{
  if (int.gt(g(|$__probe.0|), 0)) { a := 1; } else { a := 2; }
  check [aOne]: a == 1;
};
#end

/-- The verdict and the names of the model of `pgm` under each CEL mode. -/
private def modelNames (pgm : StrataDDM.SourcedProgram) : IO Unit := do
  for m in [Core.CELMode.advisory, .gating] do
    let rs ← Core.verify pgm (options := { Core.VerifyOptions.quiet with
      vcgen := .symbolic, celMode := m, solverTimeout := 60 })
    IO.println s!"{repr m}: {rs.toList.map fun (r : Core.VCResult) =>
      s!"{r.obligation.label} {r.formatOutcome} {r.lexprModel.map (·.1.name)}"}"

/--
info: Core.CELMode.advisory: [aOne ❌ fail [$__probe.0@1]]
Core.CELMode.gating: [aOne ❌ fail [$__probe.0@1]]
-/
#guard_msgs in
#eval modelNames probeNamedParam

/-- Two failures that each need an uninterpreted function's value. -/
private def twoProbed :=
#strata
program Core;
function g (x : int) : int;
function h (x : int) : int;
procedure P(x: int, out a: int, out b: int)
{
  if (int.gt(g(x), 0)) { a := 1; } else { a := 2; }
  check [aOne]: a == 1;
  if (int.gt(h(x), 0)) { b := 1; } else { b := 2; }
  check [bOne]: b == 1;
};
#end

/-- The verdicts of `pgm` under `--cel-mode gating` with two solver workers, whose second checks
    run on two workers too. -/
private def parallelVerdicts (pgm : StrataDDM.SourcedProgram) : IO Unit := do
  let rs ← Core.verify pgm (options := { Core.VerifyOptions.quiet with
    vcgen := .symbolic, celMode := .gating, parallelWorkers := 2, solverTimeout := 60 })
  IO.println s!"{rs.toList.map fun (r : Core.VCResult) =>
    s!"{r.obligation.label} {r.formatOutcome}"}"

/--
info: [aOne ❌ fail, bOne ❌ fail]
-/
#guard_msgs in
#eval parallelVerdicts twoProbed

/-- The verdicts of `pgm` under `--cel-mode gating` and `--incremental`: on the obligation-tree
    walk with every goal checked in a shared session, none sent alone
    (`IncrementalSolve.coreSMTSolver` with `sendAlone := false`), then on the walk `Core.verify`
    chooses. A goal checked in a shared session is checked once more on its probed query too. -/
private def incrementalVerdicts (pgm : StrataDDM.SourcedProgram) : IO Unit := do
  let options := { Core.VerifyOptions.quiet with
    vcgen := .symbolic, celMode := .gating, incremental := true, solverTimeout := 60 }
  for solver in [some (Core.IncrementalSolve.coreSMTSolver 1 options (sendAlone := false)), none] do
    let rs ← Core.verify pgm (options := options) (solver := solver)
    IO.println s!"{rs.toList.map fun (r : Core.VCResult) =>
      s!"{r.obligation.label} {r.formatOutcome}"}"

/--
info: [aOne ❌ fail, bOne ❌ fail]
[aOne ❌ fail, bOne ❌ fail]
-/
#guard_msgs in
#eval incrementalVerdicts twoProbed

/-- `Core.mkDischargeFn`, except that discharging a probed query (one declaring a probe constant)
    throws an IO error. -/
private def failProbed : Core.MkDischargeFn := dischargeAfter fun _ _ _ _ ctx _ _ => do
  if isProbed ctx then throw (IO.userError "probed query failed")

/-- The verdicts of `pgm` under `--cel-mode gating` on one and on two workers, when every second
    check throws: each result keeps its first check's outcome, and each failure is an internal
    warning of category `counterexampleLift`. -/
private def failedRequeryVerdicts (pgm : StrataDDM.SourcedProgram) : IO Unit := do
  for w in [1, 2] do
    let pctx ← Strata.Pipeline.PipelineContext.create (outputMode := .quiet)
    let rs ← Core.verify pgm (options := { Core.VerifyOptions.quiet with
      celMode := .gating, parallelWorkers := w, solverTimeout := 60 })
      (mkDischarge := failProbed)
      (pipelineCtx := some pctx)
    let warnings := (← pctx.getMessages).filter fun m =>
      m.kind.category == "counterexampleLift" &&
        (m.message.message.splitOn "probed query failed").length > 1
    IO.println s!"{w}: {rs.toList.map fun (r : Core.VCResult) =>
      s!"{r.obligation.label} {r.formatOutcome}"} warnings: {warnings.size}"

/--
info: 1: [aOne ❓ unknown (counterexample not confirmed: its replay cannot evaluate an expression it reaches), bOne ❓ unknown (counterexample not confirmed: its replay cannot evaluate an expression it reaches)] warnings: 2
2: [aOne ❓ unknown (counterexample not confirmed: its replay cannot evaluate an expression it reaches), bOne ❓ unknown (counterexample not confirmed: its replay cannot evaluate an expression it reaches)] warnings: 2
-/
#guard_msgs in
#eval failedRequeryVerdicts twoProbed

/-- `Core.mkDischargeFn`, printing for each query whether it is probed and which checks it asks
    for (satisfiability, validity). -/
private def printChecks : Core.MkDischargeFn := dischargeAfter fun _ _ label _ ctx sat valid =>
  IO.println s!"{label} probed: {isProbed ctx} checks: {(sat, valid)}"

/-- The second check asks for the gated check only: validity for an assertion, satisfiability
    for a cover. -/
private def coverBranch :=
#strata
program Core;
function g (x : int) : int;
procedure P(x: int, out a: int)
{
  if (int.gt(g(x), 0)) { a := 1; } else { a := 2; }
  cover [aTwo]: a == 2;
};
#end

/-- The queries `pgm` is discharged with under `gating`, `mode` and the full check level. -/
private def printedChecks (pgm : StrataDDM.SourcedProgram) (mode : Core.VerificationMode) :
    IO Unit := do
  let _ ← Core.verify pgm (options := { Core.VerifyOptions.quiet with
    celMode := .gating, checkMode := mode, checkLevel := .full, solverTimeout := 60 })
    (mkDischarge := printChecks)

/--
info: aOne probed: false checks: (true, true)
aOne probed: true checks: (false, true)
aTwo probed: false checks: (true, true)
aTwo probed: true checks: (true, false)
-/
#guard_msgs in
#eval do printedChecks ufBranch .deductive; printedChecks coverBranch .deductive

/-! In a bug-finding mode at the minimal check level an assertion's label reads the
satisfiability check alone, so no second check is made. -/

/--
info: aOne probed: false checks: (true, true)
-/
#guard_msgs in
#eval do
  let _ ← Core.verify ufBranch (options := { Core.VerifyOptions.quiet with
    celMode := .gating, checkMode := .bugFindingAssumingCompleteSpec, solverTimeout := 60 })
    (mkDischarge := printChecks)

/-! The second check's time limit: a fifth of the solver's, at least 2 s and at most the
solver's; that of the default solver limit without one. -/
#guard [10, 30, 5, 1, 0].map Core.probeSolverTimeout == [2, 6, 2, 1, 2]

/-! On the per-obligation path the second check gets the time its first check left over of the
solver's limit, in whole seconds, when that is longer. -/
#guard ([(10, 0, 2), (10, 1, 2), (10, 3000000000, 2), (10, 9500000000, 2), (0, 0, 2),
  (60, 0, 12)].map fun (t, ns, f) => Core.probeLeftoverTimeout t ns f) == [10, 9, 7, 2, 10, 60]

/-! The budget of a second check, in three cases: the first check left more than the floor, so
the second check gets the leftover; it left less than the floor, so the second check gets the
floor; it used up the whole limit, or more, so the second check gets the floor. -/
#guard Core.probeLeftoverTimeout 60 20000000000 12 == 40
#guard Core.probeLeftoverTimeout 60 55000000000 12 == 12
#guard [60000000000, 75000000000].map (Core.probeLeftoverTimeout 60 · 12) == [12, 12]

/-- The failing path takes the branch where the uninterpreted `g(x)` is not positive, for a
    factorization `x * y == 22499` whose probed query the solver needs more than 2 s for. -/
private def ufBranchNonlinear :=
#strata
program Core;
function g (x : int) : int;
procedure P(x: int, y: int, out a: int)
{
  assume [xGt]: int.gt(x, 1);
  assume [yGt]: int.gt(y, 1);
  assume [xy]: int.mul(x, y) == 22499;
  if (int.gt(g(x), 0)) { a := 1; } else { a := 2; }
  check [aOne]: a == 1;
};
#end

/-- `Core.mkDischargeFn`, printing for each query whether it is probed and its time limit, for a
    probed query only whether that limit is over `n` s: on the per-obligation path it is the time
    the first check left over, which depends on how long that check took. -/
private def printTimeoutsOver (n : Nat) : Core.MkDischargeFn :=
  dischargeAfter fun options _ label _ ctx _ _ => do
    let t := options.solverTimeout
    IO.println (if isProbed ctx then s!"{label} probed: true timeout over {n}: {decide (t > n)}"
      else s!"{label} probed: false timeout: {t}")

/-! At a 60 s solver limit, under z3 and `--vcgen symbolic`, the second check is not cut to the
12 s floor: it gets the time the first check left over, so the failure is confirmed. The limit
leaves the second check ample time on a loaded host. -/

/--
info: aOne probed: false timeout: 60
aOne probed: true timeout over 12: true
[aOne ❌ fail]
-/
#guard_msgs in
#eval do
  let rs ← Core.verify ufBranchNonlinear (options := { Core.VerifyOptions.quiet with
    vcgen := .symbolic, celMode := .gating, solver := "z3", solverTimeout := 60 })
    (mkDischarge := printTimeoutsOver 12)
  IO.println (rs.toList.map fun (r : Core.VCResult) => s!"{r.obligation.label} {r.formatOutcome}")

/-- The failing path takes the branch where the uninterpreted `g(x)` is not positive, for a
    factorization `x * y == 1022117` whose probed query z3 needs more than 2 s for. -/
private def ufBranchFactor :=
#strata
program Core;
function g (x : int) : int;
procedure P(x: int, y: int, out a: int)
{
  assume [xGt]: int.gt(x, 1);
  assume [yGt]: int.gt(y, 1);
  assume [xy]: int.mul(x, y) == 1022117;
  if (int.gt(g(x), 0)) { a := 1; } else { a := 2; }
  check [aOne]: a == 1;
};
#end

/-! At a 60 s solver limit, under z3, `--vcgen symbolic` and `gating`, the per-obligation path
and the incremental path, whose goal is checked in a shared session, sent alone again and
probed, both within the time the session's check left over, confirm the same failure. The limit
leaves the probed check ample time on a loaded host. -/

/--
info: [aOne ❌ fail]
[aOne ❌ fail]
-/
#guard_msgs in
#eval do
  let options := { Core.VerifyOptions.quiet with
    vcgen := .symbolic, celMode := .gating, solver := "z3", solverTimeout := 60 }
  let incr := { options with incremental := true }
  for (o, solver) in [(options, none),
      (incr, some (Core.IncrementalSolve.coreSMTSolver 1 incr (sendAlone := false)))] do
    let rs ← Core.verify ufBranchFactor (options := o) (solver := solver)
    IO.println (rs.toList.map fun (r : Core.VCResult) => s!"{r.obligation.label} {r.formatOutcome}")

/-- `Core.mkDischargeFn`, writing a file into its temporary directory before discharging a
    probed query. -/
private def writeOnProbed : Core.MkDischargeFn := dischargeAfter fun _ tempDir label _ ctx _ _ => do
  if isProbed ctx then IO.FS.writeFile (tempDir / s!"{label}.probed") ""

/-! The second checks run after the incremental back end's temporary directory is gone, in the
one `verify` gives them, where a discharge can write. -/

/--
info: [aOne ❌ fail, bOne ❌ fail]
-/
#guard_msgs in
#eval do
  let options := { Core.VerifyOptions.quiet with
    vcgen := .symbolic, celMode := .gating, incremental := true, solverTimeout := 60 }
  let rs ← Core.verify twoProbed (options := options) (solver := some
    (Core.IncrementalSolve.coreSMTSolver 1 options (sendAlone := false)
      (mkDischarge := writeOnProbed)))
  IO.println s!"{rs.toList.map fun (r : Core.VCResult) =>
    s!"{r.obligation.label} {r.formatOutcome}"}"

/-- `Core.mkDischargeFn`, printing for each query whether it is probed and its time limit. -/
private def printTimeouts : Core.MkDischargeFn := dischargeAfter fun options _ label _ ctx _ _ =>
  IO.println s!"{label} probed: {isProbed ctx} timeout: {options.solverTimeout}"

/-- `Core.mkDischargeFn`, printing for each query whether it is probed and whether its time limit
    is over `n` s: on the incremental path both are the time the session's check of the goal left
    over, which depends on how long that check took. -/
private def printAllTimeoutsOver (n : Nat) : Core.MkDischargeFn :=
  dischargeAfter fun options _ label _ ctx _ _ =>
    let over := decide (options.solverTimeout > n)
    IO.println s!"{label} probed: {isProbed ctx} timeout over {n}: {over}"

/-- The queries `pgm` sends alone under `--incremental`, `gating` and `mode`, with every goal
    checked in a shared session first. -/
private def incrementalQueries (pgm : StrataDDM.SourcedProgram) (mode : Core.VerificationMode) :
    IO Unit := do
  let options := { Core.VerifyOptions.quiet with
    celMode := .gating, incremental := true, checkMode := mode }
  let _ ← Core.verify pgm (options := options) (solver := some
    (Core.IncrementalSolve.coreSMTSolver 1 options (sendAlone := false)
      (mkDischarge := printAllTimeoutsOver 2)))

/-! A goal checked in a shared session is sent alone again, then probed, both under the time the
session's check left over of the default solver limit, 10 s, which is over the second check's
least limit there, 2 s; under bug finding at the minimal level it is not sent again. -/

/--
info: aOne probed: false timeout over 2: true
aOne probed: true timeout over 2: true
bOne probed: false timeout over 2: true
bOne probed: true timeout over 2: true
-/
#guard_msgs in
#eval incrementalQueries twoProbed .deductive

#guard_msgs in
#eval incrementalQueries twoProbed .bugFindingAssumingCompleteSpec

/-! At a 60 s solver limit the probed query runs over 12 s, the second check's least limit there,
on the per-obligation path, which asks the goal at 60 s and probes it with the time that check
left over, and on the incremental path, which sends the goal alone and probes it with the time
the session's check left over. -/

/--
info: aOne probed: false timeout: 60
aOne probed: true timeout over 12: true
aOne probed: false timeout over 12: true
aOne probed: true timeout over 12: true
-/
#guard_msgs in
#eval do
  let options := { Core.VerifyOptions.quiet with celMode := .gating, solverTimeout := 60 }
  let _ ← Core.verify ufBranch (options := options) (mkDischarge := printTimeoutsOver 12)
  let incr := { options with incremental := true }
  let _ ← Core.verify ufBranch (options := incr) (solver := some
    (Core.IncrementalSolve.coreSMTSolver 1 incr (sendAlone := false)
      (mkDischarge := printAllTimeoutsOver 12)))

/-- A cover and an assertion the first lift confirms, with no uninterpreted function: no second
    check is made, so no probed query is sent. -/
private def decided :=
#strata
program Core;
procedure P(x: int, out a: int)
{
  if (int.gt(x, 0)) { a := 1; } else { a := 2; }
  cover [aTwo]: a == 2;
  check [aOne]: a == 1;
};
#end

/--
info: aTwo probed: false timeout: 10
aOne probed: false timeout: 10
-/
#guard_msgs in
#eval do
  let _ ← Core.verify decided (options := { Core.VerifyOptions.quiet with
    celMode := .gating }) (mkDischarge := printTimeouts)

/-! Without a solver time limit, the probed query runs under the default solver limit, 10 s: with
the time the first check left over of it, over the second check's least limit there, 2 s. -/

/--
info: aOne probed: false timeout: 0
aOne probed: true timeout over 2: true
-/
#guard_msgs in
#eval do
  let _ ← Core.verify ufBranch (options := { Core.VerifyOptions.quiet with
    celMode := .gating, solverTimeout := 0 }) (mkDischarge := printTimeoutsOver 2)

/-! Under `--vcgen wp`, the default, `aOne` is `❌ fail` and `bOne` stays `❓ unknown`: once `aOne`
    holds, the definition of `a` is dead for `bOne`, so its extracted obligation no longer reads
    `g(x)` and its probed query probes `h(x)` alone, while the replay of the source procedure still
    evaluates `g(x)` in the first `if`. A known limitation: probing the applications the replay
    evaluates that the extracted obligation no longer holds is a follow-up. -/

/--
info: [aOne ❌ fail, bOne ❓ unknown (counterexample not confirmed: its replay cannot evaluate an expression it reaches)]
-/
#guard_msgs in
#eval do
  let rs ← Core.verify twoProbed (options := { Core.VerifyOptions.quiet with
    vcgen := .wp, celMode := .gating, solverTimeout := 60 })
  IO.println s!"{rs.toList.map fun (r : Core.VCResult) =>
    s!"{r.obligation.label} {r.formatOutcome}"}"

/-- A chain of 40 definitions, each applying `g` to the previous one twice: inlining them into
    `d40` would give a term of about 2^40 nodes, so `inlineDefs` gives up at its node budget, and
    inlines `d3` in full, visiting 36 nodes. -/
private def chainDefs : Std.HashMap String Core.Expression.Expr :=
  let v (i : Nat) : Core.Expression.Expr := .read default ⟨s!"d{i}", ()⟩ none
  let g : Core.Expression.Expr := .op default ⟨"g", ()⟩ none
  (List.range 40).foldl (fun m i => m.insert s!"d{i+1}" (.app default (.app default g (v i)) (v i)))
    {}

#guard ((Core.inlineDefs chainDefs {} 40 (.read default ⟨"d40", ()⟩ none)).run
  Core.maxProbeNodes).isNone
#guard (((Core.inlineDefs chainDefs {} 40 (.read default ⟨"d3", ()⟩ none)).run
  Core.maxProbeNodes).map (·.2)) == some (Core.maxProbeNodes - 36)

/-! No model names a probe constant; under `advisory` and `off` nothing is probed. -/

/--
info: Core.VCGenMode.symbolic: [aOne ❌ fail] probed: false
Core.VCGenMode.wp: [aOne ❌ fail] probed: false
-/
#guard_msgs in
#eval verdicts ufBranch .advisory

/--
info: Core.VCGenMode.symbolic: [aOne ❌ fail] probed: false
Core.VCGenMode.wp: [aOne ❌ fail] probed: false
-/
#guard_msgs in
#eval verdicts ufBranch .off

/-- The model printed for a probed result under `gating`: the program's variables only. -/
private def printedModel : IO Unit := do
  let rs ← Core.verify ufBranch
    (options := { Core.VerifyOptions.quiet with
      vcgen := .symbolic, celMode := .gating, solverTimeout := 60 })
  for r in rs do
    IO.println (r.lexprModel.map (·.1.name))

/--
info: [x@1]
-/
#guard_msgs in
#eval printedModel

/-! A probed check is taken only when its gated answer carries a model. A stubbed second check
keeps the real probed check's probe table but answers its gated check `unsat`, or `unknown`
without a model. `VCResult.withProbedCheck` then leaves the result as it is: it does not become a
pass. The reported result is the one reported when nothing is probed. The real probed check, whose
answer has a model, is taken and reported as before. -/

/-- The incremental back end with each result's second check replaced by `stub r`, for `r` the
    result the back end gave. -/
private def stubbedSolver (options : Core.VerifyOptions)
    (stub : Core.VCResult → Core.ProbeRequery) : Core.CoreSMTSolver := fun F p => do
  let (rs, stats) ← (Core.IncrementalSolve.coreSMTSolver 1 options (sendAlone := true)) F p
  pure (rs.map fun r => { r with probeRequery := some (stub r) }, stats)

/-- The real second check of `r`, with its gated (validity) answer replaced by `answer`, keeping
    its probe table; it prints what `r` becomes with that check (`VCResult.withProbedCheck`). -/
private def forcedStub (answer : Core.SMT.Result) (r : Core.VCResult) : Core.ProbeRequery :=
  fun pctx dir t => do
    let some q := r.probeRequery | return none
    let some c ← q pctx dir t | return none
    let c := { c with outcome := c.outcome.map fun o => { o with validityProperty := answer } }
    let r' := r.withProbedCheck c
    let _ ← (IO.println s!"with the probed check: {r'.formatOutcome} passes: {r'.isSuccess} \
      table: {!r'.probeTable.isEmpty}").toBaseIO
    return some c

/-- The results of `ufBranch` under `gating` with each second check replaced by `stub`: each
    line's label, verdict, whether its probe table is empty, and its model's names. -/
private def withStub (stub : Core.VCResult → Core.ProbeRequery) : IO Unit := do
  let options := { Core.VerifyOptions.quiet with
    vcgen := .symbolic, celMode := .gating, incremental := true, solverTimeout := 60 }
  let rs ← Core.verify ufBranch (options := options) (solver := some (stubbedSolver options stub))
  for r in rs do
    IO.println s!"{r.obligation.label} {r.formatOutcome} noProbes: {r.probeTable.isEmpty} \
      model: {r.lexprModel.map (·.1.name)}"

/-- Nothing probed: the unprobed result. -/
private def noProbe (_ : Core.VCResult) : Core.ProbeRequery := fun _ _ _ => pure none

/--
info: aOne ❓ unknown (counterexample not confirmed: its replay cannot evaluate an expression it reaches) noProbes: true model: [x@1]
-/
#guard_msgs in
#eval withStub noProbe

-- A forced `unsat`.
/--
info: with the probed check: ❓ unknown passes: false table: false
aOne ❓ unknown (counterexample not confirmed: its replay cannot evaluate an expression it reaches) noProbes: true model: [x@1]
-/
#guard_msgs in
#eval withStub (forcedStub .unsat)

-- A forced `unknown` without a model.
/--
info: with the probed check: ❓ unknown passes: false table: false
aOne ❓ unknown (counterexample not confirmed: its replay cannot evaluate an expression it reaches) noProbes: true model: [x@1]
-/
#guard_msgs in
#eval withStub (forcedStub (.unknown none))

-- The real probed check, which answers `sat`: reported, its lift confirming the failure.
/--
info: aOne ❌ fail noProbes: false model: [x@1]
-/
#guard_msgs in
#eval withStub fun r => fun pctx dir t => match r.probeRequery with
  | some q => q pctx dir t
  | none => pure none

end Strata.CounterexampleProbesTest

end
