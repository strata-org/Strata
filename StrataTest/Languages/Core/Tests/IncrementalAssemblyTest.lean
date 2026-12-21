/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
meta import StrataTest.Languages.Core.Tests.IncrementalTestUtils
import StrataDDM.Integration.Lean.HashCommands

meta section
open StrataDDM (Program)

/-!
# What a session reads of a path, incrementally and from scratch

A session of the incremental back end walks its goals along one path and, for a goal that
prunes nothing, reads only what the path gained since the previous goal: the snapshot is
assembled from the frame held so far (`snapshotHeld`), the model variables are finished from
what the path's entries gave (`ModelVarPath`), the evaluator's trail is advanced by the new
levels only (`evaluatorResultsTrailKeep`, `PathConditionShape.step`), and `run` reads each node's
facts once for all the goals below it (`pathFactsOf`). This test walks the obligation trees of a
few programs as a session does, starting again at a goal off the path it holds, and checks at
every goal that each of these equals what is computed from the goal's whole obligation:
`snapshotObligation`, `collectModelVars`, `evaluatorResultsTrail`, `pathConditionShape`,
`readStateOf`, the axiom bits and `cseDefinitions`. A goal that prunes an axiom or leaves out
a definition does not take these readings (`Session.prove`'s `whole`); for such goals the test
counts where the held snapshot differs from the goal's own, and checks that the printed results
of the incremental back end equal those of `incremental := false`.
-/

namespace Strata.IncrementalAssemblyTest
open _root_.Core
open _root_.Core.IncrementalSolve
open Imperative

/-- Six `assume; assert` pairs, the comb the WP generator makes of them. -/
def sixPairs : StrataDDM.Program :=
#strata
program Core;
procedure P(x : int)
{
  assume [h0]: int.gt(x, 0);
  assume [h1]: int.gt(x, int.neg(1));
  check [c1]: int.gt(int.add(x, 1), 1);
  assume [h2]: int.gt(x, int.neg(2));
  check [c2]: int.gt(int.add(x, 2), 2);
  assume [h3]: int.gt(x, int.neg(3));
  check [c3]: int.gt(int.add(x, 3), 3);
  assume [h4]: int.gt(x, int.neg(4));
  check [c4]: int.gt(x, 4);
  assume [h5]: int.gt(x, int.neg(5));
  check [c5]: int.gt(int.add(x, 5), 5);
  assume [h6]: int.gt(x, int.neg(6));
  check [c6]: int.gt(int.add(x, 6), 6);
};
#end

/-- Constants, a `distinct` fact, axioms, a function with a body, assignments and branches. -/
def mixed : StrataDDM.Program :=
#strata
program Core;
function f (x : int) : int;
const c1 : int;
const c2 : int;
distinct [cs]: [c1, c2];
axiom [fPos]: forall x : int :: int.gt(f(x), 0);
axiom [c1Pos]: int.gt(c1, 0);
function g (x : int) : int { int.add(x, c1) }
procedure P(x : int, out y : int)
{
  assume [h0]: int.gt(x, c2);
  y := g(x);
  check [a1]: int.gt(y, c2);
  if (int.gt(x, 10)) {
    y := int.add(y, f(x));
    check [a2]: int.gt(y, c1);
    assume [h1]: int.gt(y, 20);
    check [a3]: int.gt(f(y), 1);
  } else {
    assume [h2]: int.lt(x, 11);
    check [a4]: int.lt(x, 12);
    check [a5]: int.gt(f(y), c1);
  }
  check [a6]: int.ge(y, c2);
};
procedure Q(z : int)
{
  assume [k0]: int.gt(z, c1);
  check [b1]: int.gt(f(z), 0);
  assume [k1]: int.lt(z, 100);
  check [b2]: int.lt(z, c2);
};
#end

/-- Two axioms, a definition the first goal does not read, and goals that need neither axiom,
    one of them, or both: under `removeIrrelevantAxioms`, the first two goals prune an axiom and
    the first leaves out the definition. -/
def sliced : StrataDDM.Program :=
#strata
program Core;
function f (x : int) : int;
function h (x : int) : int;
axiom [fPos]: forall x : int :: int.gt(f(x), 0);
axiom [hPos]: forall x : int :: int.gt(h(x), 0);
procedure P(x : int)
{
  var t : int := f(x);
  assume [h0]: int.gt(x, 0);
  check [d1]: int.gt(x, int.neg(1));
  check [d2]: int.gt(t, 0);
  assume [h1]: int.gt(h(x), 1);
  check [d3]: int.gt(int.add(t, h(x)), 1);
};
#end

/-- Trigger groups the encoder drops (each misses a bound variable) in an assumption, a variable
    definition and goals, so the held snapshot has to carry each entry's dropped groups. -/
def triggers : StrataDDM.Program :=
#strata
program Core;
function f (x : int) : int;
function g (x : int, y : int) : int;
procedure P(x : int)
{
  assume [h0]: forall a : int, b : int :: { f(a) } int.gt(g(a, b), f(a));
  var t : bool := forall a : int, b : int :: { f(b) } int.lt(g(a, b), 100);
  check [e1]: int.gt(g(x, x), f(x));
  assume [h1]: t;
  check [e2]: forall a : int, b : int :: { f(a) } int.lt(g(a, b), 100);
  assume [h2]: forall a : int, b : int :: { g(a, a) } int.gt(g(a, b), 0);
  check [e3]: int.gt(g(x, 1), 0);
};
#end

/-- The obligation program and factory the incremental back end is given for `p`. -/
def obligationsOf (p : StrataDDM.Program) (options : VerifyOptions) :
    IO (@Lambda.Factory CoreLParams × _root_.Core.Program × _root_.Core.Program) := do
  let program ← IncrementalTestUtils.coreOf p
  let (solver, last) ← IncrementalTestUtils.recordingIncremental options program
  let _ ← Core.verify p (options := options) (solver := some solver)
  let call ← IncrementalTestUtils.Call.get last
  pure (call.factory, call.obligations, program)

/-- What the comparisons look at in an encoding. -/
def shownResult (r : EncodeResult) : String :=
  toString (repr (r.assumptions, r.varDefs.map (fun d => (d.name, d.ty, d.body)),
    r.varDecls.map (fun d => (d.name, d.ty)), r.goal, r.ctx, r.droppedTriggerGroups.length))

/-- Walk the tree of `p` as one session does and compare, at every goal, the incremental
    readings with those of the goal's whole obligation. Prints how many goals were compared and
    how many of them prune nothing, so the held snapshot and model variables apply. A goal's
    pruning is the per-obligation path's (`preprocessObligation`), as `run` is given it. When
    some goal prunes, also prints at how many such goals the held snapshot differs from the
    goal's own, and checks that the printed results equal those of `incremental := false`. -/
def check (name : String) (p : StrataDDM.Program)
    (options : VerifyOptions := { VerifyOptions.models with incremental := true }) :
    IO Unit := do
  let (factory, q, program) ← obligationsOf p options
  let axiomCache := axiomCacheFor options.removeIrrelevantAxioms program
  let E ← match Core.buildEnv options q factory (registerCustomFunctions := true) with
    | .ok (E, _) => pure E
    | .error e => throw (IO.userError s!"{e.message}")
  let tree ← match readProgram (ObligationExtraction.separated q factory) (foldThenArms := true) with
    | .ok t => pure t
    | .error e => throw (IO.userError e)
  let l := layoutOf tree
  let axiomNames := axiomNamesOf program
  let bit : Std.HashMap String Nat :=
    (axiomNames.zip (List.range axiomNames.length)).foldl (fun m (n, i) => m.insert n i) {}
  let byGoal := pathFactsOf bit tree {} #[]
  unless byGoal.size == l.tasks.size do throw (IO.userError s!"{name}: pathFactsOf size")
  let ctx0 := { SMT.Context.default with
    datatypes := SMT.Datatypes.ofFactory E.datatypes,
    useArrayTheory := options.useArrayTheory,
    recFnsAsDefineFunRec := options.recursiveFnsAsDefineFunRec }
  let fold := smtEncodingFold E.factory
  let mut core : SMTEncodeState := .init { ctx := ctx0 }
  let mut held : EncodeResult.HeldAssembly := {}
  let mut modelPath : ModelVarPath := {}
  let mut heldLevels := 0
  let mut heldPos : Pos := #[]
  let mut trail : EvalTrail := .init {}
  let mut trailPos : Option Pos := none
  let mut trailLevels : Array (Nat × PathConditionShape) := #[]
  let mut whole := 0
  let mut differs := 0
  let mut dropped := 0
  let fail := fun (what : String) (t : WorkItem) =>
    IO.userError s!"{name}: {what} differs at {t.goal.label}"
  for t in l.tasks do
    let ob := obligationOf t
    -- `run`'s reading of the path.
    let pf := byGoal[t.id]?.getD {}
    let reads := readStateOf ob.assumptions
    unless pf.reads.bodies.toList == reads.bodies.toList &&
        pf.reads.reached.toList == reads.reached.toList && pf.reads.size == reads.size do
      throw (fail "read state" t)
    let mask := ob.assumptions.flatten.foldl (init := 0) fun acc e => match e with
      | .assumption label _ _ => match bit.get? label with
        | some i => acc ||| (1 <<< i)
        | none => acc
      | _ => acc
    unless pf.axioms == mask do throw (fail "axiom bits" t)
    unless (pf.cseDefinitions == 0) == (cseDefinitions ob).isEmpty do throw (fail "CSE" t)
    let unread := unreadDefinitions reads ob
    if pf.reads.bodies.isEmpty && !unread.isEmpty then throw (fail "unread definitions" t)
    -- The evaluator's trail.
    let (checkSat, checkValid) := checksFor t.goal.property t.goal.md options
    let (slowEval, slowTrail) := evaluatorResultsTrail trail ob options.checkMode
      checkSat checkValid
    let shares := match trailPos with
      | none => true
      | some pos => pos.isPrefixOf t.pos
    if shares then
      let (keep, shape0) := trailLevels.back?.getD (0, .onlyDefinitions)
      let mut levels := trailLevels
      let mut count := keep
      let mut shape := shape0
      let mut delta : Array (PathConditionEntry Expression) := #[]
      for lvl in [trailLevels.size : t.path.size] do
        let run := t.path[lvl]?.getD #[]
        count := count + run.size
        shape := run.foldl PathConditionShape.step shape
        delta := delta ++ run
        levels := levels.push (count, shape)
      unless shape == pathConditionShape ob do throw (fail "path shape" t)
      let (fastEval, fastTrail) := evaluatorResultsTrailKeep trail keep delta.toList shape
        (t.goal.obligation []) options.checkMode checkSat checkValid
      unless fastEval == slowEval && fastTrail.entries.toList == slowTrail.entries.toList &&
          fastTrail.current.pos.toList == slowTrail.current.pos.toList &&
          fastTrail.current.neg.toList == slowTrail.current.neg.toList do
        throw (fail "evaluator trail" t)
      trailLevels := levels
    else
      trailLevels := trailLevelsOf t.path
    unless trailLevels == trailLevelsOf t.path do throw (fail "trail levels" t)
    trail := slowTrail
    trailPos := some t.pos
    -- The goal's pruning, decided as the per-obligation path decides it.
    let pruned ← match axiomCache with
      | none => pure []
      | some cache => do
        let (_, _, _, labels) ← EIO.toIO (fun m => IO.userError (toString (m.format none)))
          (preprocessObligation ob q options checkSat checkValid (some cache) axiomNames
            (axiomProgram := some program) (evaluated := some slowEval) (unread := unread))
        pure labels
    -- The session's frame.
    if heldLevels > 0 && !heldPos.isPrefixOf t.pos then
      core := .init { ctx := ctx0 }
      held := {}
      modelPath := {}
      heldLevels := 0
    let mut added : Array (PathConditionEntry Expression) := #[]
    for lvl in [heldLevels : t.path.size] do
      let run := t.path[lvl]?.getD #[]
      modelPath := run.foldl ModelVarPath.addEntry modelPath
      match (run.toList.forM fold.appendEntry).exec core with
      | .ok c => core := c
      | .error e => throw (IO.userError s!"{name}: {e}")
      added := added ++ run
    held := match core.frames with
      | f :: _ => held.extend f.output added.toList
      | [] => held
    heldLevels := t.path.size
    heldPos := t.pos
    if !pruned.isEmpty || !unread.isEmpty then
      let slow := snapshotObligation E.factory core t.goal.expr pruned unread
      let fast := snapshotHeld E.factory core held t.goal.expr
      match slow, fast with
      | .ok rs, .ok rf => if shownResult rs != shownResult rf then differs := differs + 1
      | _, _ => differs := differs + 1
    if pruned.isEmpty && unread.isEmpty && (cseDefinitions ob).isEmpty then
      whole := whole + 1
      let slow := snapshotObligation E.factory core t.goal.expr [] {}
      let fast := snapshotHeld E.factory core held t.goal.expr
      match slow, fast with
      | .ok rs, .ok rf =>
        unless shownResult rs == shownResult rf do throw (fail "snapshot" t)
        unless rs.droppedTriggerGroups.map droppedTriggerGroupLine ==
            rf.droppedTriggerGroups.map droppedTriggerGroupLine do
          throw (fail "dropped trigger groups" t)
        dropped := dropped + rf.droppedTriggerGroups.length
        let constantTy := modelConstantTy E.factory (Core.SMT.nullaryUFNames rs.ctx) {}
        let slowVars := collectModelVars ob rs.varDefs rs.varDecls (some constantTy)
        let fastVars := modelPath.finish t.goal.expr (some constantTy)
        unless slowVars == fastVars do throw (fail "model variables" t)
        let slowNoConstants := collectModelVars ob rs.varDefs rs.varDecls
        unless slowNoConstants == modelPath.finish t.goal.expr do
          throw (fail "model variables without constants" t)
      | .error es, .error ef =>
        unless toString es == toString ef do throw (fail "snapshot error" t)
      | _, _ => throw (fail "snapshot outcome" t)
  if whole == l.tasks.size then
    IO.println s!"{name}: {l.tasks.size} goals, {whole} pruning nothing, all equal"
    if dropped > 0 then IO.println s!"{name}: {dropped} trigger groups dropped, as from scratch"
  else
    let shown (rs : VCResults) := toString (Std.format rs)
    let reference ← Core.verify p (options := { options with incremental := false })
    let walked ← Core.verify p (options := options)
    unless shown walked == shown reference do
      throw (IO.userError s!"{name}: incremental results differ from per-obligation ones")
    IO.println s!"{name}: {l.tasks.size} goals, {whole} pruning nothing, all equal"
    IO.println s!"{name}: held snapshot differs at {differs} of the others; results equal"

/-- info: sixPairs: 6 goals, 6 pruning nothing, all equal -/
#guard_msgs in
#eval check "sixPairs" sixPairs

/-- info: mixed: 8 goals, 8 pruning nothing, all equal -/
#guard_msgs in
#eval check "mixed" mixed

/--
info: triggers: 3 goals, 3 pruning nothing, all equal
triggers: 7 trigger groups dropped, as from scratch
-/
#guard_msgs in
#eval check "triggers" triggers

/--
info: sliced: 3 goals, 1 pruning nothing, all equal
sliced: held snapshot differs at 2 of the others; results equal
-/
#guard_msgs in
#eval check "sliced" sliced
  { VerifyOptions.models with incremental := true, removeIrrelevantAxioms := .Precise }

end Strata.IncrementalAssemblyTest
