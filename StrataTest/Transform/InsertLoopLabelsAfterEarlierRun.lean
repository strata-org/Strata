/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
meta import Strata.Languages.Core.DDMTransform.Translate
meta import Strata.Languages.Core.Monadic.LeanVCGen.Obligations
meta import Strata.Transform.InsertLoopInvariantAsserts
meta import Strata.Transform.CoreTypeCheck
import StrataDDM.Integration.Lean.HashCommands
import Strata.DL.Imperative.Stmt
import Strata.Languages.Core.Statement

meta section

/-! # The insertion of loop checks numbers its loops apart from the program's labels

The procedure `P` below holds what an earlier run of `insertLoopInvariantAsserts` leaves: a
measure snapshot `$__loop_measure_loop_0` and an assertion labeled
`insertLoopInvAssert_measure_lb_loop_0`. The run names its snapshots under a fresh prefix, and
numbers its loops avoiding the numbers of the snapshots under the base prefix and of the
program's labels of checks (`InsertLoopInvAsserts.avoidedLoopNums`), so the measured loop is
`loop_1` and no assertion label occurs twice. The loop numbers the Lean verification modes
report (`smtNames`) are the same. In `twice`, which holds what two earlier runs leave, the second
under the snapshot prefix `$__loop_measure__`, the loop is `loop_2`. In `invOnly`, a loop with an
invariant and no measure, which leaves no snapshot, avoids the number of the program's label
`insertLoopInvAssert_entry_invariant_loop_0_0`. In `cfgLabel` the label is in the CFG body of
another procedure, and the loop of `P` is `loop_1` in both. In `cfgCall` the CFG body of `C`
calls `g`; `--vcgen wp` refuses the program, and under `--vcgen symexec` call elimination
draws its names in that body before the loop of `P` is numbered, so the loop is `loop_3` in
both. In `cfgIrreducible` the CFG body of `C` calls `g` on a cycle that has no dominating
header, which `--vcgen symexec` refuses; `smtNames` drops that body, and the loop of `P` is
`loop_0`, with its measure goals. In `nondetLoop` the loop of the CFG body of `C` has a
nondeterministic `goto` at its header and calls `g`; `--vcgen symexec` cuts
the loop, so the loop of `P` is `loop_3` in both. In `marker` the CFG body of `C` uses a label
that CFG loop elimination reserves, which `--vcgen symexec` refuses; `smtNames` drops that body,
and the loop of `P` is `loop_0`, with its measure goals. In `twoRejected` the CFG bodies of `C1`
(irreducible) and `C2` (a reserved label) are refused and `smtNames` drops both, while the CFG
body of `C` calls `g` as in `cfgCall`, so the loop of `P` is `loop_3`, as in `cfgCall`. -/

open Core Strata

private def pgm :=
#strata
program Core;

procedure P(inout r : int) {
  var $__loop_measure_loop_0 : int := 7;
  check [insertLoopInvAssert_measure_lb_loop_0]: true;
  while (int.gt(r, 0)) decreases r {
    r := int.sub(r, 1);
  }
};
#end

private def twice :=
#strata
program Core;

procedure P(inout r : int) {
  var $__loop_measure_loop_0 : int := 7;
  var $__loop_measure__loop_1 : int := 7;
  check [insertLoopInvAssert_measure_lb_loop_0]: true;
  check [insertLoopInvAssert_measure_lb_loop_1]: true;
  while (int.gt(r, 0)) decreases r {
    r := int.sub(r, 1);
  }
};
#end

private def invOnly :=
#strata
program Core;

procedure P(inout r : int) {
  check [insertLoopInvAssert_entry_invariant_loop_0_0]: true;
  while (int.gt(r, 0)) invariant int.ge(r, 0) {
    r := int.sub(r, 1);
  }
};
#end

private def cfgLabel :=
#strata
program Core;

procedure C()
cfg entry {
  entry: {
    check [insertLoopInvAssert_measure_lb_loop_0]: true;
    return;
  }
};

procedure P(inout r : int) {
  while (int.gt(r, 0)) decreases r {
    r := int.sub(r, 1);
  }
};
#end

private def cfgCall :=
#strata
program Core;

procedure g(x : int, out y : int) {
  y := x;
};

procedure C()
cfg entry {
  entry: {
    var m : int;
    call g(7, out m);
    return;
  }
};

procedure P(inout r : int) {
  while (int.gt(r, 0)) decreases r {
    r := int.sub(r, 1);
  }
};
#end

private def cfgIrreducible :=
#strata
program Core;

procedure g(x : int, out y : int) {
  y := x;
};

procedure C(c : bool, out y : int)
cfg entry {
  entry: { y := 0; branch (c) goto a else goto b; }
  a: { call g(7, out y); goto b; }
  b: { y := int.add(y, 2); branch (c) goto a else goto done; }
  done: { return; }
};

procedure P(inout r : int) {
  while (int.gt(r, 0)) decreases r {
    r := int.sub(r, 1);
  }
};
#end

private def nondetLoop :=
#strata
program Core;

procedure g(x : int, out y : int) {
  y := x;
};

procedure C(out y : int)
cfg entry {
  entry: { y := 0; goto h; }
  h: { goto body, done; }
  body: { call g(7, out y); goto h; }
  done: { return; }
};

procedure P(inout r : int) {
  while (int.gt(r, 0)) decreases r {
    r := int.sub(r, 1);
  }
};
#end

private def marker :=
#strata
program Core;

procedure C()
cfg entry {
  entry: {
    assume [$__cfgLoopElimAssume_x]: true;
    return;
  }
};

procedure P(inout r : int) {
  while (int.gt(r, 0)) decreases r {
    r := int.sub(r, 1);
  }
};
#end

private def twoRejected :=
#strata
program Core;

procedure g(x : int, out y : int) {
  y := x;
};

procedure C1(c : bool, out y : int)
cfg entry {
  entry: { y := 0; branch (c) goto a else goto b; }
  a: { call g(7, out y); goto b; }
  b: { y := int.add(y, 2); branch (c) goto a else goto done; }
  done: { return; }
};

procedure C2()
cfg entry {
  entry: {
    assume [$__cfgLoopElimAssume_x]: true;
    return;
  }
};

procedure C()
cfg entry {
  entry: {
    var m : int;
    call g(7, out m);
    return;
  }
};

procedure P(inout r : int) {
  while (int.gt(r, 0)) decreases r {
    r := int.sub(r, 1);
  }
};
#end

/-- The program `pgm` translates to. -/
private def translate (pgm : StrataDDM.Program) : Core.Program :=
  (TransM.run Inhabited.default (translateProgram pgm)).fst

/-- The assertion labels of the structured body of the procedure `P` of `q`. -/
private def assertLabelsOfP (q : Core.Program) : List String :=
  let rec go : List Statement → List String
    | [] => []
    | .cmd (.cmd (.assert l _ _)) :: r => l :: go r
    | .cmd (.cmd (.check l _ _)) :: r => l :: go r
    | .block _ ss _ :: r => go ss ++ go r
    | .loop _ _ _ ss _ :: r => go ss ++ go r
    | .ite _ t e _ :: r => go t ++ go e ++ go r
    | _ :: r => go r
  match q.findProcByString? "P" with
  | some proc => match proc.body with
    | .structured ss _ => go ss
    | _ => []
  | none => []

/-- The assertion labels of the procedure `P` after running `phases` on `pgm`. -/
private def labelsAfter (phases : List Core.PipelinePhase) (pgm : StrataDDM.Program) :
    IO (List String) := do
  let s₀ := { Core.Transform.CoreTransformState.emp with factory := Core.Factory }
  match ← (Core.runTransforms (translate pgm) phases s₀).toBaseIO with
  | .error e => return [s!"error: {e.message}"]
  | .ok (q, _) => return assertLabelsOfP q

/-- The assertion labels of the procedure `P` after type checking and the insertion of loop
    checks. -/
private def labels : StrataDDM.Program → IO (List String) :=
  labelsAfter [Core.typeCheckPipelinePhase .quiet, Core.insertLoopInvariantAssertsPipelinePhase]

/-- The assertion labels of the procedure `P` after the phases `--vcgen symexec` runs up to the
    insertion of loop checks, and that insertion. -/
private def symexecLabels : StrataDDM.Program → IO (List String) :=
  labelsAfter ((Core.transformPipelinePhases
      { Core.VerifyOptions.quiet with vcgen := .symexec default }).takeWhile
    (·.phase.name != Core.insertLoopInvariantAssertsPipelinePhase.phase.name) ++
    [Core.insertLoopInvariantAssertsPipelinePhase])

/-- The loop numbers the Lean verification modes report for the loops of `pgm` (`smtNames`). -/
private def loopNums (pgm : StrataDDM.Program) : List (Option String) :=
  match Core.Monadic.LeanVCGen.smtNames (translate pgm) with
  | .ok n => n.loopNums
  | .error _ => []

/--
info: [insertLoopInvAssert_measure_lb_loop_0, insertLoopInvAssert_measure_lb_loop_1,
  insertLoopInvAssert_measure_decrease_loop_1]
[(some loop_1)]
[insertLoopInvAssert_measure_lb_loop_0, insertLoopInvAssert_measure_lb_loop_1,
  insertLoopInvAssert_measure_lb_loop_2, insertLoopInvAssert_measure_decrease_loop_2]
[(some loop_2)]
[insertLoopInvAssert_entry_invariant_loop_0_0, insertLoopInvAssert_entry_invariant_loop_1_0,
  insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_1_0]
[(some loop_1)]
[insertLoopInvAssert_measure_lb_loop_1, insertLoopInvAssert_measure_decrease_loop_1]
[(some loop_1)]
-/
#guard_msgs (whitespace := lax) in
#eval do
  for p in ([pgm, twice, invOnly, cfgLabel] : List StrataDDM.Program) do
    IO.println (← labels p)
    IO.println (loopNums p)

/--
info: [insertLoopInvAssert_measure_lb_loop_3, insertLoopInvAssert_measure_decrease_loop_3]
[(some loop_3)]
-/
#guard_msgs (whitespace := lax) in
#eval do
  IO.println (← symexecLabels cfgCall)
  IO.println (loopNums cfgCall)

/--
info: [(some loop_0)]
[insertLoopInvAssert_measure_lb_loop_0, insertLoopInvAssert_measure_decrease_loop_0]
[insertLoopInvAssert_measure_lb_loop_3, insertLoopInvAssert_measure_decrease_loop_3]
[(some loop_3)]
[insertLoopInvAssert_measure_lb_loop_3, insertLoopInvAssert_measure_decrease_loop_3]
[(some loop_0)]
[insertLoopInvAssert_measure_lb_loop_0, insertLoopInvAssert_measure_decrease_loop_0]
[(some loop_3)]
[insertLoopInvAssert_measure_lb_loop_3, insertLoopInvAssert_measure_decrease_loop_3]
-/
#guard_msgs (whitespace := lax) in
#eval do
  let goals (p : StrataDDM.Program) :=
    (Core.Monadic.LeanVCGen.obligationGoals (translate p)).map
      (·.label : Core.Monadic.LeanVCGen.Goal → String)
  IO.println (loopNums cfgIrreducible)
  IO.println (goals cfgIrreducible)
  IO.println (← symexecLabels nondetLoop)
  IO.println (loopNums nondetLoop)
  IO.println (goals nondetLoop)
  IO.println (loopNums marker)
  IO.println (goals marker)
  IO.println (loopNums twoRejected)
  IO.println (goals twoRejected)

/-- `twoRejected` with the procedure `C` repeated `k` times, under the names `A0`, …, the body of
`C2` first and that of `C1` last. -/
private def spread (k : Nat) : Core.Program :=
  let p := translate twoRejected
  let named (n : String) : Option Core.Decl := p.decls.find? fun d =>
    d.getProc?.any (·.header.name.name == n)
  let rename (d : Core.Decl) (n : String) : Core.Decl := match d with
    | .proc proc md => .proc { proc with header := { proc.header with
        name := { proc.header.name with name := n } } } md
    | d => d
  let body := match named "C" with
    | some c => (List.range k).map fun i => rename c s!"A{i}"
    | none => []
  { decls := (named "g").toList ++ (named "C2").toList ++ body ++ (named "C1").toList ++
      (named "P").toList }

/-- `q` with the CFG bodies of the procedures named in `ns` replaced by an empty body. -/
private def emptied (q : Core.Program) (ns : List String) : Core.Program :=
  { decls := q.decls.map fun
    | .proc proc md => match proc.body with
      | .cfg _ o =>
        if ns.contains proc.header.name.name then .proc { proc with body := .structured [] o } md
        else .proc proc md
      | _ => .proc proc md
    | d => d }

/-! In `spread 18` the two refused CFG bodies are the first and the last of 20, so both halves of
the CFG procedures are refused and each is searched again. `smtNames` drops exactly those two
bodies: its loop numbers are those of the program with the two bodies emptied by hand. -/

/--
info: [(some loop_54)]
true
-/
#guard_msgs (whitespace := lax) in
#eval do
  let nums (q : Core.Program) := match Core.Monadic.LeanVCGen.smtNames q with
    | .ok n => n.loopNums
    | .error _ => []
  IO.println (nums (spread 18))
  IO.println (nums (spread 18) == nums (emptied (spread 18) ["C1", "C2"]))


/-! In `cfgInvLabel` the label `insertLoopInvAssert_entry_invariant_loop_0_0` is in the CFG body of
`Q`, and the loop with an invariant is in the structured body of `P`. The insertion of loop checks
numbers the loop `loop_1`, avoiding the number of the label in `Q`, and the loop number the Lean
verification modes report (`smtNames`) is the same. -/

private def cfgInvLabel :=
#strata
program Core;

procedure Q(out y : int) cfg entry {
  entry: {
    check [insertLoopInvAssert_entry_invariant_loop_0_0]: true;
    y := 1;
    return;
  }
};

procedure P(inout r : int) {
  while (int.gt(r, 0)) invariant int.ge(r, 0) {
    r := int.sub(r, 1);
  }
};
#end

/--
info: [insertLoopInvAssert_entry_invariant_loop_1_0,
  insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_1_0]
[(some loop_1)]
-/
#guard_msgs (whitespace := lax) in
#eval do
  IO.println (← labels cfgInvLabel)
  IO.println (loopNums cfgInvLabel)

end
