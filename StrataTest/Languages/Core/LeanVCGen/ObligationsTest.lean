/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import StrataTest.Languages.Core.LeanVCGen.Helpers
import Strata.Languages.Core.Monadic.LeanVCGen.Obligations
import Strata.Languages.Core
import Strata.Languages.Core.DDMTransform.Translate
import StrataDDM.Integration.Lean.HashCommands

/-! # The obligations of a Lean verification mode besides the program's assertions

`obligationGoals` of a program with a partial function, a lemma, a contract calling the partial
function, a loop with an invariant and a measure, and a cover lists, one line per goal, its
label, its kind of property, and how it is decided: the precondition sites and the invariant's
entry and preservation by a copy of the program with that one `assert` inserted, and the cover,
the measure conditions and the lemmas (the program's lemma and the well-formedness lemmas of the
function body and the contract) as undecided. A CFG procedure whose precondition site follows an
`assert` and the assignment it depends on, and a recursive function's termination lemmas, are
checked in both Lean modes. The loop numbers in the invariant and measure labels are those of
the default SMT pipeline, for sibling loops with nested loops, after a call, across procedures,
and when verifying some of the procedures. When verifying some of the procedures, the lemma goals
are the lemmas the default SMT pipeline keeps, with the names it gives them. The labels at call
sites are those of the default SMT pipeline, with and without `--procedures`, two arguments of
one call that call the same function included.
-/

namespace Core.Monadic.LeanVCGen.ObligationsTest

open Strata Core.Monadic.LeanVCGen Core.Monadic.LeanVCGen.TestHelpers

def obligationsPgm : StrataDDM.Program :=
#strata
program Core;

function safeDiv(x : int, y : int) : int
  requires y != 0;
{ int.safeDiv(x, y) }

lemma [two_pos]: int.gt(2, 0);

procedure p(n : int, out r : int)
spec {
  requires int.gt(n, 0);
  ensures int.ge(safeDiv(r, 1), 0);
}
{
  var i : int;
  r := safeDiv(n, 2);
  i := 0;
  while (int.lt(i, n))
    decreases int.sub(n, i)
    invariant int.le(i, n)
  {
    i := int.add(i, 1);
  }
  cover [c]: int.ge(i, 0);
};
#end

/-- One line per goal: its label, its kind of property, and how it is decided; for an inserted
goal, whether the copy has exactly one `assert` more than the program. -/
def goalLines (p : Core.Program) : IO Unit := do
  let count (q : Core.Program) : Nat :=
    (q.decls.filterMap Core.Decl.getProc?).foldl
      (fun n proc => n + (bodyAssertIds proc.body).length) 0
  for g in obligationGoals p do
    let how := match g.check with
      | .program => "program"
      | .inserted q => s!"inserted (one more assert: {count q == count p + 1})"
      | .unsupported why => s!"unsupported ({why})"
    IO.println s!"{g.label} [{repr g.property}]: {how}"

/--
info: c [Imperative.PropertyType.cover]: unsupported (the Lean verification modes do not prove reachability)
set_r_calls_safeDiv_0 [Imperative.PropertyType.assert]: inserted (one more assert: true)
insertLoopInvAssert_entry_invariant_loop_0_0 [Imperative.PropertyType.assert]: inserted (one more assert: true)
insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_0_0 [Imperative.PropertyType.assert]: inserted (one more assert: true)
insertLoopInvAssert_measure_lb_loop_0 [Imperative.PropertyType.assert]: unsupported (the Lean verification modes prove partial correctness only)
insertLoopInvAssert_measure_decrease_loop_0 [Imperative.PropertyType.assert]: unsupported (the Lean verification modes prove partial correctness only)
safeDiv_body_calls_Int.SafeDiv_0 [Imperative.PropertyType.assert]: unsupported (the Lean verification modes do not prove lemmas)
two_pos [Imperative.PropertyType.assert]: unsupported (the Lean verification modes do not prove lemmas)
p_post_p_ensures_1_calls_safeDiv_0 [Imperative.PropertyType.assert]: unsupported (the Lean verification modes do not prove lemmas)
-/
#guard_msgs in
#eval goalLines (tc obligationsPgm)

/-- A CFG procedure with an `assert` before the assignment that a later precondition site depends
on: the division's precondition `m ≠ 0` is inserted after `m := 0`, so it is not certified. -/
def cfgPrePgm : StrataDDM.Program :=
#strata
program Core;
procedure CfgPre(out m : int, out z : int)
spec {
}
cfg entry {
  entry: {
    m := 1;
    assert [a]: (m == 1);
    m := 0;
    z := int.safeDiv(10, m);
    return;
  }
};
#end

/--
info: a: valid
set_z_calls_Int.SafeDiv_0: unknown (tactic)
-/
#guard_msgs in
#eval verdicts (tc cfgPrePgm)

/--
info: a: valid
set_z_calls_Int.SafeDiv_0: unknown (tactic)
-/
#guard_msgs in
#eval verdicts (tc cfgPrePgm) (mode := .step)

/-- A program with a recursive function whose recursive call does not decrease its measure: its
termination lemmas (the measure is nonnegative and decreases at the call) are goals, reported
undecided. -/
def termPgm : StrataDDM.Program :=
#strata
program Core;
rec function g (n : int) : int
  decreases n
{ if int.le(n, 0) then 0 else g(int.add(n, 1)) };
procedure P(x : int, out y : int)
spec {
  ensures [post]: (y == x);
}
{
  y := x;
};
#end

/--
info: g_terminates_0 [Imperative.PropertyType.assert]: unsupported (the Lean verification modes do not prove termination)
g_terminates_1 [Imperative.PropertyType.assert]: unsupported (the Lean verification modes do not prove termination)
-/
#guard_msgs in
#eval goalLines (tc termPgm)

/--
info: post: valid
g_terminates_0: unknown (unsupported)
g_terminates_1: unknown (unsupported)
-/
#guard_msgs in
#eval verdicts (tc termPgm)

/--
info: post: valid
g_terminates_0: unknown (unsupported)
g_terminates_1: unknown (unsupported)
-/
#guard_msgs in
#eval verdicts (tc termPgm) (mode := .step)

/-- Two sibling loops with a nested loop each, the second outer loop with a measure, after a
call, and a second procedure with a loop. -/
def nestedPgm : StrataDDM.Program :=
#strata
program Core;

procedure inc(a : int, out b : int)
spec {
  ensures [incPost]: (b == int.add(a, 1));
}
{
  b := int.add(a, 1);
};

procedure P(out x : int, out y : int)
spec {
}
{
  x := 0;
  call inc(x, out x);
  while (int.lt(x, 2))
    invariant [oa]: int.le(x, 2)
  {
    y := 0;
    while (int.lt(y, 2))
      invariant [ia]: int.le(y, 2)
    {
      y := int.add(y, 1);
    }
    x := int.add(x, 1);
  }
  x := 0;
  while (int.lt(x, 2))
    decreases int.sub(2, x)
    invariant [ob]: int.le(x, 2)
  {
    y := 0;
    while (int.lt(y, 2))
      invariant [ib]: int.le(y, 2)
    {
      y := int.add(y, 1);
    }
    x := int.add(x, 1);
  }
};

procedure Q(out x : int)
spec {
}
{
  x := 0;
  while (int.lt(x, 2))
    invariant [qa]: int.le(x, 2)
  {
    x := int.add(x, 1);
  }
};
#end

/-- The labels of the loop obligations of `p` when verifying the procedures `procs` (all when
`none`): under `obligationGoals`, and in the program the default SMT pipeline produces before loop
elimination. -/
def loopLabels (p : Core.Program) (procs : Option (List String) := none) :
    IO (List String × List String) := do
  let isLoop (l : String) := l.startsWith Core.insertLoopInvAssertPrefix
  let lean := (obligationGoals p procs).map (·.label) |>.filter isLoop
  let options := { Core.VerifyOptions.quiet with proceduresToVerify := procs }
  let phases := (Core.transformPipelinePhases options).takeWhile
    (·.phase.name != Core.loopElimPipelinePhase.phase.name)
  let (q, _) ← (Core.runTransforms p phases).toIO (fun e => IO.userError e.message)
  let smt := (q.decls.filterMap Core.Decl.getProc?).flatMap (bodyAssertIds ·.body)
    |>.map (·.1) |>.filter isLoop
  return (lean, smt)

/--
info: insertLoopInvAssert_entry_invariant_loop_3_0_oa
insertLoopInvAssert_entry_invariant_loop_6_0_ia
insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_6_0_ia
insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_3_0_oa
insertLoopInvAssert_entry_invariant_loop_4_0_ob
insertLoopInvAssert_entry_invariant_loop_7_0_ib
insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_7_0_ib
insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_4_0_ob
insertLoopInvAssert_entry_invariant_loop_5_0_qa
insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_5_0_qa
insertLoopInvAssert_measure_lb_loop_4
insertLoopInvAssert_measure_decrease_loop_4
same labels as the SMT pipeline: true
-/
#guard_msgs in
#eval do
  let (lean, smt) ← loopLabels (tc nestedPgm)
  for l in lean do IO.println l
  let sort (ls : List String) := ls.toArray.qsort (· < ·) |>.toList
  IO.println s!"same labels as the SMT pipeline: {sort lean == sort smt}"

/-! Verifying some procedures, the SMT pipeline removes the others before it numbers the loops,
and the labels follow. -/

/--
info: [Q] insertLoopInvAssert_entry_invariant_loop_0_0_qa
[Q] insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_0_0_qa
[Q] same labels as the SMT pipeline: true
[P] insertLoopInvAssert_entry_invariant_loop_3_0_oa
[P] insertLoopInvAssert_entry_invariant_loop_5_0_ia
[P] insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_5_0_ia
[P] insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_3_0_oa
[P] insertLoopInvAssert_entry_invariant_loop_4_0_ob
[P] insertLoopInvAssert_entry_invariant_loop_6_0_ib
[P] insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_6_0_ib
[P] insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_4_0_ob
[P] insertLoopInvAssert_measure_lb_loop_4
[P] insertLoopInvAssert_measure_decrease_loop_4
[P] same labels as the SMT pipeline: true
-/
#guard_msgs in
#eval do
  for procs in [["Q"], ["P"]] do
    let (lean, smt) ← loopLabels (tc nestedPgm) (some procs)
    for l in lean do IO.println s!"{procs} {l}"
    let sort (ls : List String) := ls.toArray.qsort (· < ·) |>.toList
    IO.println s!"{procs} same labels as the SMT pipeline: {sort lean == sort smt}"

/-! Verifying some procedures, the lemma goals are the lemmas the SMT pipeline keeps: the
well-formedness lemmas of the procedures and functions verified. The program's lemma `two_pos`,
the well-formedness lemma of `safeDiv`'s body and those of the contract of `p` are left out when
`p` is not verified, `p`'s are left out when only its caller `r` is, and a run verifying `q` alone
reports only `q`'s goal, which is valid. -/

def lemmaPgm : StrataDDM.Program :=
#strata
program Core;

function safeDiv(x : int, y : int) : int
  requires y != 0;
{ int.safeDiv(x, y) }

lemma [two_pos]: int.gt(2, 0);

procedure p(n : int, out r : int)
spec {
  requires int.gt(n, 0);
  ensures int.ge(safeDiv(r, 1), 0);
}
{
  r := n;
};

procedure q(x : int, out y : int)
spec {
  ensures [qpos]: int.ge(y, x);
}
{
  y := x;
};

procedure r(out z : int)
spec {
  ensures [zpos]: int.gt(z, 0);
}
{
  call p(1, out z);
};
#end

/-- The labels of the lemma goals of `p` when verifying the procedures `procs` (all when `none`):
under `obligationGoals` (the goals no procedure declares that are not measure conditions), and the
lemmas of the program the default SMT pipeline produces before loop elimination, over the
factory `Core.Factory`, whose partial functions give the well-formedness lemmas. -/
def lemmaLabels (p : Core.Program) (procs : Option (List String) := none) :
    IO (List String × List String) := do
  let lean := (obligationGoals p procs).filter (fun g =>
    g.owner.isEmpty && !g.label.startsWith Core.insertLoopInvAssertPrefix) |>.map (·.label)
  let options := { Core.VerifyOptions.quiet with proceduresToVerify := procs }
  let phases := (Core.transformPipelinePhases options).takeWhile
    (·.phase.name != Core.loopElimPipelinePhase.phase.name)
  let (q, _) ← (Core.runTransforms p phases
    { Core.Transform.CoreTransformState.emp with factory := Core.Factory }).toIO
    (fun e => IO.userError e.message)
  return (lean, q.decls.filterMap fun | .lemma l _ => some l.name | _ => none)

/--
info: [all] safeDiv_body_calls_Int.SafeDiv_0, two_pos, p_post_p_ensures_1_calls_safeDiv_0; same as the SMT pipeline: true
[q] ; same as the SMT pipeline: true
[p] p_post_p_ensures_1_calls_safeDiv_0; same as the SMT pipeline: true
[r] ; same as the SMT pipeline: true
[safeDiv] safeDiv_body_calls_Int.SafeDiv_0; same as the SMT pipeline: true
-/
#guard_msgs in
#eval do
  for procs in [none, some ["q"], some ["p"], some ["r"], some ["safeDiv"]] do
    let (lean, smt) ← lemmaLabels (tc lemmaPgm) procs
    let sort (ls : List String) := ls.toArray.qsort (· < ·) |>.toList
    IO.println s!"{procs.getD ["all"]} {", ".intercalate lean}; same as the SMT pipeline: \
      {sort lean == sort smt}"

/-- info: qpos: valid -/
#guard_msgs in
#eval verdicts (tc lemmaPgm) { proceduresToVerify := some ["q"] }

/-! Verifying some procedures keeps the termination lemmas of the recursive functions they reach,
as the SMT pipeline's filter does: `P` reaches `g` through `f`'s measure, and nothing `P` reaches
mentions `unused`, so verifying `P` keeps the termination lemmas of `f` and `g` only. -/

def termReachPgm : StrataDDM.Program :=
#strata
program Core;
datatype MyNat { Zero(), Succ(pred: MyNat) };
rec function g (@[cases] n : MyNat) : int
{
  if MyNat..isZero(n) then 0 else int.add(g(MyNat..pred(n)), 1)
};
rec function f (n : MyNat) : int
  decreases g(n)
{
  if MyNat..isZero(n) then 0 else f(MyNat..pred(n))
};
rec function unused (@[cases] n : MyNat) : int
{
  if MyNat..isZero(n) then 0 else unused(MyNat..pred(n))
};
procedure P()
{
  assert [p]: f(Zero()) == 0;
};
#end

/-- Print the lemma goals `obligationGoals` gives verifying `P` in `p`, sorted, and whether they
are the lemmas of the SMT pipeline (`lemmaLabels`). -/
def printParity (name : String) (p : Core.Program) : IO Unit := do
  let (lean, smt) ← lemmaLabels p (some ["P"])
  let sort (ls : List String) := ls.toArray.qsort (· < ·) |>.toList
  IO.println s!"{name} [P] {", ".intercalate (sort lean)}; same as the SMT pipeline: \
    {sort lean == sort smt}"

/-! `P` reaches `g` only through the contract of its callee `R`, which call elimination inlines
into `P` before the SMT pipeline's second filter, so verifying `P` keeps `g_terminates_0`. `R`'s
own callee `S` has a contract that mentions `k`, which call elimination inlines only into `R`, so
`k_terminates_0` is not kept. -/

def calleeContractPgm : StrataDDM.Program :=
#strata
program Core;
datatype MyNat { Zero(), Succ(pred: MyNat) };
rec function g (@[cases] n : MyNat) : int
{
  if MyNat..isZero(n) then 0 else int.add(g(MyNat..pred(n)), 1)
};
rec function k (@[cases] n : MyNat) : int
{
  if MyNat..isZero(n) then 0 else k(MyNat..pred(n))
};
procedure S(out s : int)
spec { ensures [spos]: int.ge(s, k(Zero())); }
{
  s := 0;
};
procedure R(out r : int)
spec { ensures [rpos]: int.ge(r, g(Zero())); }
{
  call S(out r);
};
procedure P(out x : int)
{
  call R(out x);
};
#end

/-- info: calleeContract [P] g_terminates_0; same as the SMT pipeline: true -/
#guard_msgs in
#eval printParity "calleeContract" (tc calleeContractPgm)

/-! `P` reaches `h` only through the precondition of `safe`, which its callee `R`'s contract
applies: the SMT pipeline eliminates `R`'s call before preconditions, so `safe`'s precondition is
checked in `P`, and verifying `P` keeps `h_terminates_0`. -/

def calleeContractPrecondPgm : StrataDDM.Program :=
#strata
program Core;
datatype MyNat { Zero(), Succ(pred: MyNat) };
rec function h (@[cases] n : MyNat) : int
{
  if MyNat..isZero(n) then 0 else int.add(h(MyNat..pred(n)), 1)
};
function safe(n : MyNat) : int
  requires int.ge(h(n), 0);
{ 0 }
procedure R(out r : int)
spec { ensures [rpos]: int.ge(r, safe(Zero())); }
{
  r := 0;
};
procedure P(out x : int)
{
  call R(out x);
};
#end

/-- info: calleeContractPrecond [P] h_terminates_0; same as the SMT pipeline: true -/
#guard_msgs in
#eval printParity "calleeContractPrecond" (tc calleeContractPrecondPgm)

/-! The SMT pipeline checks in `P` only the preconditions of the functions an inlined callee
contract applies directly, and it reaches a function through an axiom only by what the axiom
applies after precondition elimination. In each program below, `h` is reached only beyond that,
so verifying `P` keeps no lemma on either side: through a function `safe2` whose body
applies `safe` (`throughBody`), through a precondition of a precondition (`nestedPre`), and
through an axiom over a function with a precondition (`axiomOverPre`). -/

def throughBodyPgm : StrataDDM.Program :=
#strata
program Core;
datatype MyNat { Zero(), Succ(pred: MyNat) };
rec function h (@[cases] n : MyNat) : int
{
  if MyNat..isZero(n) then 0 else int.add(h(MyNat..pred(n)), 1)
};
function safe(n : MyNat) : int
  requires int.ge(h(n), 0);
{ 0 }
function safe2(n : MyNat) : int
{ safe(n) }
procedure R(out r : int)
spec { ensures [rpos]: int.ge(r, safe2(Zero())); }
{
  r := 0;
};
procedure P(out x : int)
{
  call R(out x);
};
#end

def nestedPrePgm : StrataDDM.Program :=
#strata
program Core;
datatype MyNat { Zero(), Succ(pred: MyNat) };
rec function h (@[cases] n : MyNat) : int
{
  if MyNat..isZero(n) then 0 else int.add(h(MyNat..pred(n)), 1)
};
function inner(n : MyNat) : int
  requires int.ge(h(n), 0);
{ 0 }
function safe(n : MyNat) : int
  requires int.ge(inner(n), 0);
{ 0 }
procedure R(out r : int)
spec { requires [rq]: int.ge(safe(Zero()), 0); }
{
  r := 0;
};
procedure P(out x : int)
{
  call R(out x);
};
#end

def axiomOverPrePgm : StrataDDM.Program :=
#strata
program Core;
datatype MyNat { Zero(), Succ(pred: MyNat) };
rec function h (@[cases] n : MyNat) : int
{
  if MyNat..isZero(n) then 0 else int.add(h(MyNat..pred(n)), 1)
};
function f(n : MyNat) : int
  requires int.ge(h(n), 0);
{ 0 }
axiom [ax]: f(Zero()) == 0;
procedure P(z : int)
{
  assert [a]: int.le(z, z);
};
#end

/-- A callee's free precondition is assumed at the call, not checked, so the SMT pipeline checks
no precondition of the functions it applies: `freeReq` keeps no termination lemma. The assumption
still applies its functions in `P`, so in `freeReqDirect`, whose free precondition applies `h`
itself, `h_terminates_0` is kept, and in `freeReqRec`, whose free precondition applies the
recursive `k`, whose precondition applies `h`, both termination lemmas are kept. -/
def freeReqPgm : StrataDDM.Program :=
#strata
program Core;
datatype MyNat { Zero(), Succ(pred: MyNat) };
rec function h (@[cases] n : MyNat) : int
{
  if MyNat..isZero(n) then 0 else int.add(h(MyNat..pred(n)), 1)
};
function safe(n : MyNat) : int
  requires int.ge(h(n), 0);
{ 0 }
procedure R(out r : int)
spec { free requires [fr]: int.ge(safe(Zero()), 0); }
{
  r := 0;
};
procedure P(out x : int)
{
  call R(out x);
};
#end

def freeReqDirectPgm : StrataDDM.Program :=
#strata
program Core;
datatype MyNat { Zero(), Succ(pred: MyNat) };
rec function h (@[cases] n : MyNat) : int
{
  if MyNat..isZero(n) then 0 else int.add(h(MyNat..pred(n)), 1)
};
procedure R(out r : int)
spec { free requires [fr]: int.ge(h(Zero()), 0); }
{
  r := 0;
};
procedure P(out x : int)
{
  call R(out x);
};
#end

def freeReqRecPgm : StrataDDM.Program :=
#strata
program Core;
datatype MyNat { Zero(), Succ(pred: MyNat) };
rec function h (@[cases] n : MyNat) : int
{
  if MyNat..isZero(n) then 0 else int.add(h(MyNat..pred(n)), 1)
};
rec function k (@[cases] n : MyNat) : int
  requires int.ge(h(n), 0);
{
  if MyNat..isZero(n) then 0 else k(MyNat..pred(n))
};
procedure R(out r : int)
spec { free requires [fr]: int.ge(k(Zero()), 0); }
{
  r := 0;
};
procedure P(out x : int)
{
  call R(out x);
};
#end

/--
info: throughBody [P] ; same as the SMT pipeline: true
nestedPre [P] ; same as the SMT pipeline: true
axiomOverPre [P] ; same as the SMT pipeline: true
freeReq [P] ; same as the SMT pipeline: true
freeReqDirect [P] h_terminates_0; same as the SMT pipeline: true
freeReqRec [P] h_terminates_0, k_terminates_0; same as the SMT pipeline: true
-/
#guard_msgs in
#eval do
  for (name, p) in [("throughBody", tc throughBodyPgm), ("nestedPre", tc nestedPrePgm),
      ("axiomOverPre", tc axiomOverPrePgm), ("freeReq", tc freeReqPgm),
      ("freeReqDirect", tc freeReqDirectPgm), ("freeReqRec", tc freeReqRecPgm)] do
    printParity name p

/--
info: [all] f_body_calls_MyNat..pred_0, f_terminates_0, f_terminates_1, g_body_calls_MyNat..pred_0, g_terminates_0, unused_body_calls_MyNat..pred_0, unused_terminates_0; same as the SMT pipeline: true
[P] f_terminates_0, f_terminates_1, g_terminates_0; same as the SMT pipeline: true
-/
#guard_msgs in
#eval do
  for procs in [none, some ["P"]] do
    let (lean, smt) ← lemmaLabels (tc termReachPgm) procs
    let sort (ls : List String) := ls.toArray.qsort (· < ·) |>.toList
    IO.println s!"{procs.getD ["all"]} {", ".intercalate (sort lean)}; same as the SMT pipeline: \
      {sort lean == sort smt}"

/-! The termination checks a run keeps cover every recursive function whose definitions the SMT
back end may emit for it: for each recursive function that `Program.liveExprs` of the program
the default pipeline produces before loop elimination applies, every termination lemma the
unfiltered run has for it is in the run. A change to what the back end reads, such as a new
source of axioms, that `FilterProcedures.reachedRecFunctions` does not follow fails here. `Q`
reaches `h` only through the axiom `ax_h`. -/

def axiomReachPgm : StrataDDM.Program :=
#strata
program Core;
datatype IntList { Nil(), Cons(hd: int, tl: IntList) };
rec function h (@[cases] xs : IntList) : int
{
  if IntList..isNil(xs) then int.add(h(xs), 1) else 0
};
axiom [ax_h]: int.ge(h(Nil()), 0);
procedure Q(z : int)
{
  assert [q]: int.le(z, z);
};
#end

/-- `g` appears only in the precondition of the non-recursive `f`, which `h` calls: precondition
elimination turns it into a lemma of `h`, which a run of `P` does not check. -/
def preconditionReachPgm : StrataDDM.Program :=
#strata
program Core;
datatype MyNat { Zero(), Succ(pred: MyNat) };
rec function g (@[cases] n : MyNat) : int
{
  if MyNat..isZero(n) then 0 else int.add(g(MyNat..pred(n)), 1)
};
function f(x : int) : int
  requires g(Zero()) == 0;
{ x }
function h(x : int) : int
{ f(x) }
procedure P(x : int)
{
  assert [p]: h(x) == x;
};
#end

/-- The termination lemmas of the recursive functions `Program.liveExprs` reaches in the program
the default pipeline produces for `p` verifying `procs`, before loop elimination, that this
program lacks, though the unfiltered run has them. -/
def missingLiveTermination (p : Core.Program) (procs : List String) : IO (List String) := do
  let run (procs : Option (List String)) : IO Core.Program := do
    let options := { Core.VerifyOptions.quiet with proceduresToVerify := procs }
    let phases := (Core.transformPipelinePhases options).takeWhile
      (·.phase.name != Core.loopElimPipelinePhase.phase.name)
    let (q, _) ← (Core.runTransforms p phases
      { Core.Transform.CoreTransformState.emp with factory := Core.Factory }).toIO
      (fun e => IO.userError e.message)
    return q
  let termLemmas (q : Core.Program) := q.decls.filterMap fun
    | .lemma l md => md.terminationObligation?.map (·.1, l.name)
    | _ => none
  let full ← run none
  let filtered ← run (some procs)
  let live : Std.HashSet String :=
    filtered.liveExprs.foldl (fun s e => s.union (Core.Expression.opNames e)) {}
  let kept := (termLemmas filtered).map (·.2)
  return (termLemmas full).filterMap fun (f, n) =>
    if live.contains f && !kept.contains n then some n else none

/--
info: termReachPgm [P]: []
axiomReachPgm [Q]: []
calleeContractPgm [P]: []
preconditionReachPgm [P]: []
-/
#guard_msgs in
#eval do
  for (name, p, procs) in [("termReachPgm", tc termReachPgm, ["P"]),
      ("axiomReachPgm", tc axiomReachPgm, ["Q"]), ("calleeContractPgm", tc calleeContractPgm, ["P"]),
      ("preconditionReachPgm", tc preconditionReachPgm, ["P"])] do
    IO.println s!"{name} {procs}: {← missingLiveTermination p procs}"

/-! Verifying some procedures, `termCheck` and `precondElim` run after the procedure filter, as in
the SMT pipeline, so a generated lemma is named as the SMT pipeline names it. The procedure
`q_post_q_ensures_1_calls_safeDiv_0` takes the name `precondElim` gives the well-formedness lemma
of `q`'s contract, which then gets the suffix `_1`; verifying `q` alone, the filter drops that
procedure first, and the lemma keeps its name. -/

def collidePgm : StrataDDM.Program :=
#strata
program Core;

function safeDiv(x : int, y : int) : int
  requires y != 0;
{ int.safeDiv(x, y) }

procedure q(x : int, out y : int)
spec {
  requires int.gt(x, 0);
  ensures int.ge(safeDiv(y, 1), 0);
}
{
  y := x;
};

procedure q_post_q_ensures_1_calls_safeDiv_0(out z : int)
spec {
}
{
  z := 0;
};
#end

/--
info: [all] safeDiv_body_calls_Int.SafeDiv_0, q_post_q_ensures_1_calls_safeDiv_0_1; same as the SMT pipeline: true
[q] q_post_q_ensures_1_calls_safeDiv_0; same as the SMT pipeline: true
-/
#guard_msgs in
#eval do
  for procs in [none, some ["q"]] do
    let (lean, smt) ← lemmaLabels (tc collidePgm) procs
    IO.println s!"{procs.getD ["all"]} {", ".intercalate lean}; same as the SMT pipeline: \
      {lean == smt}"

/-! The labels at call sites are those of the default SMT pipeline, which runs `callElim` before
`precondElim`: a callee's precondition at a call is reported under the label of the `assert`
`callElim` emits for it, a precondition site in an argument under the label `precondElim` gives it
in `callElim`'s `init`, and the precondition sites in the `assert` commands of `callElim` are
reported undecided; `precondElim` inserts none for the `assume` commands of `callElim`. `callPgm` has a callee whose contract calls a partial function,
a polymorphic callee, a callee with `old` on an in-out parameter, calls in both branches of a
conditional and in a loop body, and a second procedure calling the first callee. -/

def callPgm : StrataDDM.Program :=
#strata
program Core;

function safeDiv(x : int, y : int) : int
  requires y != 0;
{ int.safeDiv(x, y) }

procedure Div(n : int, out r : int)
spec {
  requires [dpre]: int.ge(safeDiv(n, 1), 0);
  ensures [dpost]: (safeDiv(r, 1) == r);
}
{
  r := n;
};

procedure Poly<a>(x : a, out y : a)
spec {
  requires [polyPre]: (x == x);
  ensures [polyPost]: (y == x);
}
{
  y := x;
};

procedure Inc(inout x : int)
spec {
  requires [incPre]: int.ge(x, 0);
  ensures [incPost]: (x == int.add(old x, 1));
}
{
  x := int.add(x, 1);
};

procedure Main(n : int, out r : int)
spec {
  requires [mainPre]: int.ge(n, 0);
}
{
  var x : int;
  x := 0;
  call Inc(inout x);
  if (int.gt(n, 0)) {
    call Div(n, out r);
  } else {
    call Poly(n, out r);
  }
  while (int.lt(x, n))
    invariant [mi]: int.ge(x, 0)
  {
    call Inc(inout x);
  }
};

procedure Other(out r : int)
spec {
}
{
  call Div(1, out r);
};
#end

/-- Whether a label is one the SMT pipelines give an obligation `callElim` makes: an `assert` of
a callee's precondition, a precondition site in an `init` of an argument, or a precondition site
in an `assert` or `assume` of a contract. The `$__` marks of generated names are ignored. -/
def isCallLabel (l : String) : Bool :=
  ["callElimAssert_", "init_calls_", "assert_callElimAssert_", "assume_callElimAssume_"].any
    fun pfx => (l.replace "$__" "").startsWith pfx

/-- The call-site labels of `p` when verifying the procedures `procs` (all when `none`): the
labels the Lean modes report (`reportedGoals`), each with the goal's owner and its id's label,
and the labels of the `assert` commands of the program the default SMT pipeline produces before
loop elimination, over the factory `Core.Factory`. -/
def callSiteLabels (p : Core.Program) (procs : Option (List String) := none) :
    IO (List (String × String × String) × List String) := do
  let lean := (reportedGoals p procs).filter (isCallLabel ·.reported) |>.map fun g =>
    (g.owner, g.label, g.reported)
  let options := { Core.VerifyOptions.quiet with proceduresToVerify := procs }
  let phases := (Core.transformPipelinePhases options).takeWhile
    (·.phase.name != Core.loopElimPipelinePhase.phase.name)
  let (q, _) ← (Core.runTransforms p phases
    { Core.Transform.CoreTransformState.emp with factory := Core.Factory }).toIO
    (fun e => IO.userError e.message)
  let smt := (q.decls.filterMap Core.Decl.getProc?).flatMap (bodyAssertIds ·.body)
    |>.map (·.1) |>.filter isCallLabel
  return (lean, smt)

/-- Prints the call-site labels of `p` when verifying `procs` (`callSiteLabels`), one line per
Lean goal (owner, id label, reported label), then whether the Lean modes report the same labels as
the SMT pipeline, as multisets. -/
def printCallSiteLabels (p : Core.Program) (procs : Option (List String) := none) : IO Unit := do
  let (lean, smt) ← callSiteLabels p procs
  let tag := match procs with
    | some ps => s!"{ps} "
    | none => ""
  for (owner, l, r) in lean do IO.println s!"{tag}{owner}: {l} reported as {r}"
  let sort (ls : List String) := ls.toArray.qsort (· < ·) |>.toList
  IO.println s!"{tag}same labels as the SMT pipeline: {sort (lean.map (·.2.2)) == sort smt}"

/--
info: Main: incPre reported as $__callElimAssert_incPre_3
Main: dpre reported as $__callElimAssert_dpre_7
Main: polyPre reported as $__callElimAssert_polyPre_11
Main: incPre reported as $__callElimAssert_incPre_16
Other: dpre reported as $__callElimAssert_dpre_20
Main: assert_$__callElimAssert_dpre_7_calls_safeDiv_0 reported as assert_$__callElimAssert_dpre_7_calls_safeDiv_0
Main: assume_$__callElimAssume_dpost_8_calls_safeDiv_0 reported as assume_$__callElimAssume_dpost_8_calls_safeDiv_0
Other: assert_$__callElimAssert_dpre_20_calls_safeDiv_0 reported as assert_$__callElimAssert_dpre_20_calls_safeDiv_0
Other: assume_$__callElimAssume_dpost_21_calls_safeDiv_0 reported as assume_$__callElimAssume_dpost_21_calls_safeDiv_0
same labels as the SMT pipeline: true
-/
#guard_msgs in
#eval printCallSiteLabels (tc callPgm)

/-! Verifying some procedures, the SMT pipeline removes the others before `callElim` draws its
names, and the labels follow. -/

/--
info: [Other] Other: dpre reported as $__callElimAssert_dpre_2
[Other] Other: assert_$__callElimAssert_dpre_2_calls_safeDiv_0 reported as assert_$__callElimAssert_dpre_2_calls_safeDiv_0
[Other] Other: assume_$__callElimAssume_dpost_3_calls_safeDiv_0 reported as assume_$__callElimAssume_dpost_3_calls_safeDiv_0
[Other] same labels as the SMT pipeline: true
[Main] Main: incPre reported as $__callElimAssert_incPre_3
[Main] Main: dpre reported as $__callElimAssert_dpre_7
[Main] Main: polyPre reported as $__callElimAssert_polyPre_11
[Main] Main: incPre reported as $__callElimAssert_incPre_16
[Main] Main: assert_$__callElimAssert_dpre_7_calls_safeDiv_0 reported as assert_$__callElimAssert_dpre_7_calls_safeDiv_0
[Main] Main: assume_$__callElimAssume_dpost_8_calls_safeDiv_0 reported as assume_$__callElimAssume_dpost_8_calls_safeDiv_0
[Main] same labels as the SMT pipeline: true
-/
#guard_msgs in
#eval do
  for procs in [["Other"], ["Main"]] do printCallSiteLabels (tc callPgm) (some procs)

/-! Two calls with no source position have the same precondition id, so one certificate covers
both: the Lean modes report its verdict under each of the two labels the SMT pipeline gives them.
`noPos` removes the metadata of every call. -/

def twoCallPgm : StrataDDM.Program :=
#strata
program Core;

procedure Pos(n : int, out r : int)
spec {
  requires [posPre]: int.gt(n, 0);
  ensures [posPost]: (r == n);
}
{
  r := n;
};

procedure Twice(out r : int)
spec {
}
{
  call Pos(1, out r);
  call Pos(2, out r);
};
#end

/-- The statement list with the metadata of every call removed, through blocks, conditionals and
loop bodies. -/
partial def noPosStmts : List Core.Statement → List Core.Statement
  | [] => []
  | s :: ss =>
    let s' := match s with
      | .cmd (.call n tyArgs args _) => .cmd (.call n tyArgs args #[])
      | .block l b md => .block l (noPosStmts b) md
      | .ite c t e md => .ite c (noPosStmts t) (noPosStmts e) md
      | .loop g m invs b md => .loop g m invs (noPosStmts b) md
      | _ => s
    s' :: noPosStmts ss

/-- The program with the metadata of every call of a structured body removed. -/
def noPos (p : Core.Program) : Core.Program :=
  mapBodies p fun proc => match proc.body with
    | .structured ss o => .structured (noPosStmts ss) o
    | b => b

/--
info: Twice: posPre reported as $__callElimAssert_posPre_2
Twice: posPre reported as $__callElimAssert_posPre_6
same labels as the SMT pipeline: true
-/
#guard_msgs in
#eval printCallSiteLabels (noPos (tc twoCallPgm))

/--
info: posPost: valid
$__callElimAssert_posPre_2: valid
$__callElimAssert_posPre_6: valid
-/
#guard_msgs in
#eval verdicts (noPos (tc twoCallPgm))

/-! Two arguments of a call that call the same function have precondition sites with distinct
labels, which the Lean modes report as the SMT pipeline does. -/

def argPgm : StrataDDM.Program :=
#strata
program Core;

function safeDiv(x : int, y : int) : int
  requires y != 0;
{ int.safeDiv(x, y) }

procedure Two(a : int, b : int)
spec {
}
{
};

procedure Caller(n : int)
spec {
}
{
  call Two(safeDiv(n, 1), safeDiv(n, 2));
};
#end

/--
info: Caller: init_calls_safeDiv_0 reported as init_calls_safeDiv_0
Caller: init_calls_safeDiv_0_1 reported as init_calls_safeDiv_0_1
same labels as the SMT pipeline: true
SMT labels: [init_calls_safeDiv_0, init_calls_safeDiv_0_1]
-/
#guard_msgs in
#eval do
  let p := tc argPgm
  printCallSiteLabels p
  IO.println s!"SMT labels: {(← callSiteLabels p).2}"

end Core.Monadic.LeanVCGen.ObligationsTest
