/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import StrataDDM.Integration.Lean
import StrataDDM.Integration.Lean.HashCommands
meta import Strata.Languages.Core

meta section

open Strata

/-! # The checks an assumption stands for

A phase that assumes what a check establishes names that check in the assumption's metadata
(`Imperative.MetaData.withAssumedChecks`): a loop invariant assumed after its entry check, a
callee's postcondition assumed after a call. Symbolic evaluation keeps an assumption's metadata in
the path condition (`PathConditionEntry.assumption`), so each obligation tells which checks its
assumptions stand for, by label and source position.

Each test verifies a program and prints, for each obligation, each of its assumptions that names
checks, with the obligations each named check identifies (`AssumedCheck.isCheck`): `#i` is the
`i`-th obligation printed. A named check identifies the obligations of that one check, never those of
another check with the same label, and none when the run does not verify it. -/

namespace Core.AssumedChecksTests

/-- The lines `report` prints for the results `rs`: each result's index and label, then each
    assumption of its obligation that names checks, with each check it names and the indices of
    the results that are that check (`none` when no result is). -/
private def reportLines (rs : List Core.VCResult) : List String :=
  rs.zipIdx.flatMap fun (r, i) =>
    let named := (r.obligation.assumptions.flatten.filterMap fun
      | .assumption l _ md => if md.assumedChecks.isEmpty then none else some (l, md.assumedChecks)
      | _ => none).eraseDups
    s!"#{i} {r.obligation.label}" :: named.flatMap fun (l, cs) =>
      s!"  {l}" :: cs.map fun c =>
        let ids := (rs.zipIdx.filter fun (r', _) =>
          c.isCheck r'.obligation.label r'.obligation.metadata).map (s!"#{·.2}")
        s!"    {c.label} = {if ids.isEmpty then "none" else ", ".intercalate ids}"

/-- For each result of verifying `prog`, its label and the checks its obligation's assumptions
    name, each with the indices of the results that are that check (`reportLines`). -/
private def report (prog : Core.Program)
    (options : Core.VerifyOptions := Core.VerifyOptions.quiet) : IO Unit := do
  let rs ← (Core.verifyProgram prog options).toIO IO.userError
  IO.println ("\n".intercalate (reportLines rs.toList))

/-- `Q` and `R` both have a postcondition labeled `post`, and `Q` calls `R`: the assumption after
    the call stands for `R`'s `post`, not `Q`'s. -/
private def sharedLabel :=
#strata
program Core;
procedure R(out r : int)
spec { ensures [post]: int.ge(r, 0); }
{ r := 1; };
procedure Q(out q : int)
spec { ensures [post]: int.ge(q, 0); }
{ call R(out q); };
#end

/--
info: #0 post
#1 post
  $__callElimAssume_post_1
    post = #0
-/
#guard_msgs in
#eval report (Strata.Core.getProgram sharedLabel).1

/-- Labels and procedure names may contain any characters the parser accepts. The assumption
    after each call names its callee's postcondition, whatever its label. -/
private def oddNames :=
#strata
program Core;
procedure q(out r : int)
spec { ensures [x$__y]: int.ge(r, 0); }
{ r := 1; };
procedure $__free_q(out r : int)
spec { ensures [qp]: int.ge(r, 0); }
{ r := int.sub(0, 1); };
procedure p() {
  var y : int;
  var z : int;
  call q(out y);
  assert [use]: int.ge(y, 0);
  call $__free_q(out z);
  assert [use2]: int.ge(z, 0);
};
#end

/--
info:

Obligation qp: failed!

Result obtained during evaluation.
#0 x$__y
#1 qp
#2 use
  $__callElimAssume_x$__y_1
    x$__y = #0
#3 use2
  $__callElimAssume_x$__y_1
    x$__y = #0
  $__callElimAssume_qp_3
    qp = #1
-/
#guard_msgs in
#eval report (Strata.Core.getProgram oddNames).1

/-- `p` calls `q`, whose `free ensures` nothing checks: its assumption names no check. -/
private def freeEnsures :=
#strata
program Core;
procedure q(out r : int)
spec { free ensures [qFree]: int.ge(r, 0); ensures [qPost]: int.ge(r, 0); }
{ r := 1; };
procedure p() {
  var y : int;
  call q(out y);
  assert [use]: int.ge(y, 0);
};
#end

/--
info: #0 qPost
#1 use
  $__callElimAssume_qPost_2
    qPost = #0
-/
#guard_msgs in
#eval report (Strata.Core.getProgram freeEnsures).1

/-- The program `freeEnsures` with `q`'s body set by `f`. -/
private def withCalleeBody (f : Core.Procedure.Body → Core.Procedure.Body) : Core.Program :=
  let (prog, _) := Strata.Core.getProgram freeEnsures
  { prog with decls := prog.decls.map fun
    | .proc q md => if q.header.name.name == "q" then .proc { q with body := f q.body } md
                    else .proc q md
    | d => d }

-- An opaque callee with a body has its postconditions checked against that body, so the
-- assumption after the call stands for the checked one.
/--
info: #0 qPost
#1 use
  $__callElimPost_qPost_2
    qPost = #0
-/
#guard_msgs in
#eval report (withCalleeBody fun
  | .structured ss _ => .structured ss true
  | b => b)

-- An abstract callee is known only through its postconditions, which nothing checks: the
-- assumption after the call names no check.
/--
info: #0 use
-/
#guard_msgs in
#eval report (withCalleeBody fun _ => .abstract)

/-- A loop's invariant, assumed before the loop, at the start of an iteration and after the loop,
    stands for its entry check and, from the start of an iteration on, its maintenance check. -/
private def loop :=
#strata
program Core;
procedure countUp(n : int, out i : int)
spec {
  requires (int.ge(n, 0));
  ensures [done]: (i == n);
}
{
  i := 0;
  while (int.lt(i, n))
    invariant int.le(i, n)
  {
    i := int.add(i, 1);
  }
};
#end

/--
info: #0 insertLoopInvAssert_entry_invariant_loop_0_0
#1 insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_0_0
  $__insertLoopInvAssume_entry_invariant_loop_0_0
    insertLoopInvAssert_entry_invariant_loop_0_0 = #0
  $__insertLoopInvAssume_invariant_loop_0_0
    insertLoopInvAssert_entry_invariant_loop_0_0 = #0
    insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_0_0 = #1
#2 done
  $__insertLoopInvAssume_entry_invariant_loop_0_0
    insertLoopInvAssert_entry_invariant_loop_0_0 = #0
  $__insertLoopInvAssume_invariant_loop_0_0
    insertLoopInvAssert_entry_invariant_loop_0_0 = #0
    insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_0_0 = #1
  $__insertLoopInvAssume_exit_invariant_loop_0_0
    insertLoopInvAssert_entry_invariant_loop_0_0 = #0
    insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_0_0 = #1
-/
#guard_msgs in
#eval report (Strata.Core.getProgram loop).1

/-- A cut loop's invariant, assumed at its header, stands for its entry check and for its
    maintenance check on each back edge. `P`'s header `a` is a prefix of `Q`'s header `a_b`, and
    `P`'s back edge comes from `b_x`: `maintain_a_b_x_0` is `P`'s check, and `Q`'s assumption never
    names it. -/
private def cfgPrefixHeaders :=
#strata
program Core;
procedure P(n : int, out y : int)
spec { ensures [pPost]: int.ge(y, 0); }
cfg entry {
  entry: { y := 0; goto a; }
  @[loopInvariant = (int.ge(y, 0))]
  a: { branch (int.lt(y, n)) goto b_x else goto done; }
  b_x: { y := int.add(y, 1); goto a; }
  done: { return; }
};
procedure Q(n : int, out y : int)
spec { ensures [qPost]: int.ge(y, 0); }
cfg entry {
  entry: { y := 0; goto a_b; }
  @[loopInvariant = (int.ge(y, 0))]
  a_b: { branch (int.lt(y, n)) goto body else goto done; }
  body: { y := int.add(y, 1); goto a_b; }
  done: { return; }
};
#end

/--
info: #0 $__cfgLoopElimAssert_entry_a_0
#1 $__cfgLoopElimAssert_maintain_a_b_x_0
  $__cfgLoopElimAssume_invariant_a_0
    $__cfgLoopElimAssert_entry_a_0 = #0
    $__cfgLoopElimAssert_maintain_a_b_x_0 = #1
#2 pPost
  $__cfgLoopElimAssume_invariant_a_0
    $__cfgLoopElimAssert_entry_a_0 = #0
    $__cfgLoopElimAssert_maintain_a_b_x_0 = #1
#3 $__cfgLoopElimAssert_entry_a_b_0
#4 $__cfgLoopElimAssert_maintain_a_b_body_0
  $__cfgLoopElimAssume_invariant_a_b_0
    $__cfgLoopElimAssert_entry_a_b_0 = #3
    $__cfgLoopElimAssert_maintain_a_b_body_0 = #4
#5 qPost
  $__cfgLoopElimAssume_invariant_a_b_0
    $__cfgLoopElimAssert_entry_a_b_0 = #3
    $__cfgLoopElimAssert_maintain_a_b_body_0 = #4
-/
#guard_msgs in
#eval report (Strata.Core.getProgram cfgPrefixHeaders).1
  (options := { Core.VerifyOptions.quiet with vcgen := .symexec .always })

-- A check derived from an assumption, the well-formedness of its expression, does not carry the
-- checks the assumption stands for: `eraseAssumedChecks` removes exactly the entries naming them.
private def namingMd : Imperative.MetaData Core.Expression :=
  Imperative.MetaData.withAssumedChecks (Imperative.MetaData.ofProvenance default)
    [{ label := "c", provenance := none }]

#guard namingMd.assumedChecks == [{ label := "c", provenance := none }]
#guard namingMd.eraseAssumedChecks == Imperative.MetaData.ofProvenance default

-- A check without provenance is never identified: a callee's postcondition and its caller's own
-- with the same label would be indistinguishable.
#guard !({ label := "post", provenance := none } : Imperative.AssumedCheck).isCheck "post"
  (#[] : Imperative.MetaData Core.Expression)

-- A program cannot make an assumption claim to stand for a check: the entries are
-- variable-keyed, and a source annotation writes a label key, which names no check.
private def writtenMark :=
#strata
program Core;
procedure q(out r : int)
spec { ensures [post]: int.ge(r, 0); }
{ r := 1; };
procedure p() {
  var y : int;
  @[$__assumedCheckLabel = "post", $__assumedCheckAt] assume [a]: int.ge(y, 0);
  assert [use]: int.ge(y, 0);
};
#end

-- The annotation is on the assumption, under label keys.
#guard ((Strata.Core.getProgram writtenMark).1.decls.findSome? fun
    | .proc p _ => match p.body with
      | .structured ss _ => ss.findSome? fun
        | .cmd (.cmd (.assume "a" _ md)) =>
          some (md.toList.filterMap fun e => match e.fld with
            | .label l => some l
            | .var _ => none)
        | _ => none
      | _ => none
    | _ => none) == some ["provenance", "$__assumedCheckLabel", "$__assumedCheckAt"]

/--
info: #0 post
#1 use
-/
#guard_msgs in
#eval report (Strata.Core.getProgram writtenMark).1

-- A run that verifies only `p` has no obligation for `q`'s `qPost`: the assumption after the
-- call still names it, and it identifies no obligation of the run.
/--
info: #0 use
  $__callElimAssume_qPost_2
    qPost = none
-/
#guard_msgs in
#eval report (Strata.Core.getProgram freeEnsures).1
  (options := { Core.VerifyOptions.quiet with proceduresToVerify := some ["p"] })

/-- A recursive procedure: the assumption at the recursive call names the procedure's own
    postcondition, so `post` rests on itself, the induction step over the depth of calls. -/
private def recursive :=
#strata
program Core;
procedure P(n : int, out r : int)
spec { ensures [post]: int.ge(r, 0); }
{
  if (int.gt(n, 0)) { call P(int.sub(n, 1), out r); } else { r := 0; }
};
#end

/--
info: #0 post
  $__callElimAssume_post_2
    post = #0
-/
#guard_msgs in
#eval report (Strata.Core.getProgram recursive).1

/-- A callee called twice: both assumptions name the same postcondition. -/
private def calledTwice :=
#strata
program Core;
procedure q(out r : int)
spec { ensures [qPost]: int.ge(r, 0); }
{ r := 1; };
procedure p() {
  var y : int;
  var z : int;
  call q(out y);
  call q(out z);
  assert [use]: int.ge(int.add(y, z), 0);
};
#end

/--
info: #0 qPost
#1 use
  $__callElimAssume_qPost_1
    qPost = #0
  $__callElimAssume_qPost_3
    qPost = #0
-/
#guard_msgs in
#eval report (Strata.Core.getProgram calledTwice).1

/-- A loop with two invariants, nested in another loop: each invariant's assumptions name its own
    entry and maintenance checks (index `_0` or `_1`, loop `0` or `1`), never another's. -/
private def nestedLoops :=
#strata
program Core;
procedure countUp(n : int, out i : int)
spec { requires (int.ge(n, 0)); }
{
  var j : int;
  i := 0;
  while (int.lt(i, n))
    invariant int.le(i, n)
  {
    j := 0;
    while (int.lt(j, i))
      invariant int.le(0, j)
      invariant int.le(j, i)
    {
      j := int.add(j, 1);
    }
    assert [inner]: int.le(j, i);
    i := int.add(i, 1);
  }
};
#end

/--
info: #0 insertLoopInvAssert_entry_invariant_loop_0_0
#1 insertLoopInvAssert_entry_invariant_loop_1_0
  $__insertLoopInvAssume_entry_invariant_loop_0_0
    insertLoopInvAssert_entry_invariant_loop_0_0 = #0
  $__insertLoopInvAssume_invariant_loop_0_0
    insertLoopInvAssert_entry_invariant_loop_0_0 = #0
    insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_0_0 = #6
#2 insertLoopInvAssert_entry_invariant_loop_1_1
  $__insertLoopInvAssume_entry_invariant_loop_0_0
    insertLoopInvAssert_entry_invariant_loop_0_0 = #0
  $__insertLoopInvAssume_invariant_loop_0_0
    insertLoopInvAssert_entry_invariant_loop_0_0 = #0
    insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_0_0 = #6
#3 insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_1_0
  $__insertLoopInvAssume_entry_invariant_loop_0_0
    insertLoopInvAssert_entry_invariant_loop_0_0 = #0
  $__insertLoopInvAssume_invariant_loop_0_0
    insertLoopInvAssert_entry_invariant_loop_0_0 = #0
    insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_0_0 = #6
  $__insertLoopInvAssume_entry_invariant_loop_1_0
    insertLoopInvAssert_entry_invariant_loop_1_0 = #1
  $__insertLoopInvAssume_entry_invariant_loop_1_1
    insertLoopInvAssert_entry_invariant_loop_1_1 = #2
  $__insertLoopInvAssume_invariant_loop_1_0
    insertLoopInvAssert_entry_invariant_loop_1_0 = #1
    insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_1_0 = #3
  $__insertLoopInvAssume_invariant_loop_1_1
    insertLoopInvAssert_entry_invariant_loop_1_1 = #2
    insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_1_1 = #4
#4 insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_1_1
  $__insertLoopInvAssume_entry_invariant_loop_0_0
    insertLoopInvAssert_entry_invariant_loop_0_0 = #0
  $__insertLoopInvAssume_invariant_loop_0_0
    insertLoopInvAssert_entry_invariant_loop_0_0 = #0
    insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_0_0 = #6
  $__insertLoopInvAssume_entry_invariant_loop_1_0
    insertLoopInvAssert_entry_invariant_loop_1_0 = #1
  $__insertLoopInvAssume_entry_invariant_loop_1_1
    insertLoopInvAssert_entry_invariant_loop_1_1 = #2
  $__insertLoopInvAssume_invariant_loop_1_0
    insertLoopInvAssert_entry_invariant_loop_1_0 = #1
    insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_1_0 = #3
  $__insertLoopInvAssume_invariant_loop_1_1
    insertLoopInvAssert_entry_invariant_loop_1_1 = #2
    insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_1_1 = #4
#5 inner
  $__insertLoopInvAssume_entry_invariant_loop_0_0
    insertLoopInvAssert_entry_invariant_loop_0_0 = #0
  $__insertLoopInvAssume_invariant_loop_0_0
    insertLoopInvAssert_entry_invariant_loop_0_0 = #0
    insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_0_0 = #6
  $__insertLoopInvAssume_entry_invariant_loop_1_0
    insertLoopInvAssert_entry_invariant_loop_1_0 = #1
  $__insertLoopInvAssume_entry_invariant_loop_1_1
    insertLoopInvAssert_entry_invariant_loop_1_1 = #2
  $__insertLoopInvAssume_invariant_loop_1_0
    insertLoopInvAssert_entry_invariant_loop_1_0 = #1
    insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_1_0 = #3
  $__insertLoopInvAssume_invariant_loop_1_1
    insertLoopInvAssert_entry_invariant_loop_1_1 = #2
    insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_1_1 = #4
  $__insertLoopInvAssume_exit_invariant_loop_1_0
    insertLoopInvAssert_entry_invariant_loop_1_0 = #1
    insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_1_0 = #3
  $__insertLoopInvAssume_exit_invariant_loop_1_1
    insertLoopInvAssert_entry_invariant_loop_1_1 = #2
    insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_1_1 = #4
#6 insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_0_0
  $__insertLoopInvAssume_entry_invariant_loop_0_0
    insertLoopInvAssert_entry_invariant_loop_0_0 = #0
  $__insertLoopInvAssume_invariant_loop_0_0
    insertLoopInvAssert_entry_invariant_loop_0_0 = #0
    insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_0_0 = #6
  $__insertLoopInvAssume_entry_invariant_loop_1_0
    insertLoopInvAssert_entry_invariant_loop_1_0 = #1
  $__insertLoopInvAssume_entry_invariant_loop_1_1
    insertLoopInvAssert_entry_invariant_loop_1_1 = #2
  $__insertLoopInvAssume_invariant_loop_1_0
    insertLoopInvAssert_entry_invariant_loop_1_0 = #1
    insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_1_0 = #3
  $__insertLoopInvAssume_invariant_loop_1_1
    insertLoopInvAssert_entry_invariant_loop_1_1 = #2
    insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_1_1 = #4
  $__insertLoopInvAssume_exit_invariant_loop_1_0
    insertLoopInvAssert_entry_invariant_loop_1_0 = #1
    insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_1_0 = #3
  $__insertLoopInvAssume_exit_invariant_loop_1_1
    insertLoopInvAssert_entry_invariant_loop_1_1 = #2
    insertLoopInvAssert_arbitrary_iter_maintain_invariant_loop_1_1 = #4
-/
#guard_msgs in
#eval report (Strata.Core.getProgram nestedLoops).1

/-- A cut loop with two back edges and two invariants: each invariant's header assumption names
    its entry check and its maintenance check on both back edges. -/
private def cfgTwoBackEdges :=
#strata
program Core;
procedure P(n : int, out y : int)
spec { ensures [pPost]: int.ge(y, 0); }
cfg entry {
  entry: { y := 0; goto a; }
  @[loopInvariant = (int.ge(y, 0)), loopInvariant = (int.le(0, int.add(y, 1)))]
  a: { branch (int.lt(y, n)) goto b1 else goto done; }
  b1: { branch (int.lt(y, 5)) goto b2 else goto b3; }
  b2: { y := int.add(y, 1); goto a; }
  b3: { y := int.add(y, 2); goto a; }
  done: { return; }
};
#end

/--
info: #0 $__cfgLoopElimAssert_entry_a_0
#1 $__cfgLoopElimAssert_entry_a_1
#2 $__cfgLoopElimAssert_maintain_a_b2_0
  $__cfgLoopElimAssume_invariant_a_0
    $__cfgLoopElimAssert_entry_a_0 = #0
    $__cfgLoopElimAssert_maintain_a_b2_0 = #2
    $__cfgLoopElimAssert_maintain_a_b3_0 = #4
  $__cfgLoopElimAssume_invariant_a_1
    $__cfgLoopElimAssert_entry_a_1 = #1
    $__cfgLoopElimAssert_maintain_a_b2_1 = #3
    $__cfgLoopElimAssert_maintain_a_b3_1 = #5
#3 $__cfgLoopElimAssert_maintain_a_b2_1
  $__cfgLoopElimAssume_invariant_a_0
    $__cfgLoopElimAssert_entry_a_0 = #0
    $__cfgLoopElimAssert_maintain_a_b2_0 = #2
    $__cfgLoopElimAssert_maintain_a_b3_0 = #4
  $__cfgLoopElimAssume_invariant_a_1
    $__cfgLoopElimAssert_entry_a_1 = #1
    $__cfgLoopElimAssert_maintain_a_b2_1 = #3
    $__cfgLoopElimAssert_maintain_a_b3_1 = #5
#4 $__cfgLoopElimAssert_maintain_a_b3_0
  $__cfgLoopElimAssume_invariant_a_0
    $__cfgLoopElimAssert_entry_a_0 = #0
    $__cfgLoopElimAssert_maintain_a_b2_0 = #2
    $__cfgLoopElimAssert_maintain_a_b3_0 = #4
  $__cfgLoopElimAssume_invariant_a_1
    $__cfgLoopElimAssert_entry_a_1 = #1
    $__cfgLoopElimAssert_maintain_a_b2_1 = #3
    $__cfgLoopElimAssert_maintain_a_b3_1 = #5
#5 $__cfgLoopElimAssert_maintain_a_b3_1
  $__cfgLoopElimAssume_invariant_a_0
    $__cfgLoopElimAssert_entry_a_0 = #0
    $__cfgLoopElimAssert_maintain_a_b2_0 = #2
    $__cfgLoopElimAssert_maintain_a_b3_0 = #4
  $__cfgLoopElimAssume_invariant_a_1
    $__cfgLoopElimAssert_entry_a_1 = #1
    $__cfgLoopElimAssert_maintain_a_b2_1 = #3
    $__cfgLoopElimAssert_maintain_a_b3_1 = #5
#6 pPost
  $__cfgLoopElimAssume_invariant_a_0
    $__cfgLoopElimAssert_entry_a_0 = #0
    $__cfgLoopElimAssert_maintain_a_b2_0 = #2
    $__cfgLoopElimAssert_maintain_a_b3_0 = #4
  $__cfgLoopElimAssume_invariant_a_1
    $__cfgLoopElimAssert_entry_a_1 = #1
    $__cfgLoopElimAssert_maintain_a_b2_1 = #3
    $__cfgLoopElimAssert_maintain_a_b3_1 = #5
-/
#guard_msgs in
#eval report (Strata.Core.getProgram cfgTwoBackEdges).1
  (options := { Core.VerifyOptions.quiet with vcgen := .symexec .always })

/-- A callee's checked postcondition with a partial operation: precondition elimination derives a
    well-formedness check from the assumption after the call, and that check names nothing, while
    the assertion after the call still names `post`. Both rest on the call's precondition check,
    which the call assumes after asserting it (`$__callElimPre_…`). -/
private def partialPost :=
#strata
program Core;
procedure q(d : int, out r : int)
spec { requires (int.gt(d, 0)); ensures [post]: int.ge(int.safeDiv(r, d), 0); }
{ r := 1; };
procedure p(k : int) {
  var y : int;
  call q(k, out y);
  assert [use]: int.ge(y, 0);
};
#end

/--
info: #0 q_post_post_calls_Int.SafeDiv_0
#1 post
#2 $__callElimAssert_q_requires_0_2
#3 assume_$__callElimAssume_post_3_calls_Int.SafeDiv_0
  $__callElimPre_q_requires_0_2
    $__callElimAssert_q_requires_0_2 = #2
#4 use
  $__callElimPre_q_requires_0_2
    $__callElimAssert_q_requires_0_2 = #2
  $__callElimAssume_post_3
    post = #1
-/
#guard_msgs in
#eval report (Strata.Core.getProgram partialPost).1

-- The well-formedness check's own metadata names no check (`MetaData.eraseAssumedChecks`).
/-- info: [("assume_$__callElimAssume_post_3_calls_Int.SafeDiv_0", [])] -/
#guard_msgs in
#eval show IO Unit from do
  let rs ← (Core.verifyProgram (Strata.Core.getProgram partialPost).1
    Core.VerifyOptions.quiet).toIO IO.userError
  IO.println (repr (rs.toList.filterMap fun r =>
    if r.obligation.label.startsWith "assume_" then
      some (r.obligation.label, r.obligation.metadata.assumedChecks.map (·.label))
    else none))

-- Symbolic evaluation of a call, without call elimination: the assumption it adds of the
-- callee's checked postcondition names it; the free one names nothing.
/--
info: qPost: []
use: [(Origin_q_Ensures)qFree: [], (Origin_q_Ensures)qPost: [qPost]]
-/
#guard_msgs in
#eval show IO Unit from do
  let prog := (Strata.Core.getProgram freeEnsures).1
  match Core.evalProgramDecls Core.VerifyOptions.quiet prog with
  | .error e => IO.println s!"error: {e}"
  | .ok (_, _, deferred, _) =>
    for ob in deferred do
      let names := ob.assumptions.flatten.filterMap fun
        | .assumption l _ md => some s!"{l}: {(md.assumedChecks.map (·.label))}"
        | _ => none
      IO.println s!"{ob.label}: {names}"

end Core.AssumedChecksTests

end
