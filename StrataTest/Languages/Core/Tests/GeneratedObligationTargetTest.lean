/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

import Strata.Languages.Core.Verifier
import Strata.Languages.Core
import Strata.MetaVerifier
import StrataTest.Languages.Core.Tests.CounterexampleTestUtils

/-! # Point and declaration checks: obligations `precondElim` and `termCheck` generate

* `pointRun` decides a point check on a small synthetic unit: the check fires just before
  the statement with the check's metadata, in that statement's store, and not elsewhere;
* along the `--vcgen symbolic` pipeline, `precondElim`'s call-site checks name the point check of
  the statement they precede (also inside a call argument, which call elimination turns
  into an `init` carrying the call's metadata); its well-formedness checks and
  `termCheck`'s termination checks are lemmas, whose targets are the lemma's declaration
  check, which symbolic evaluation's link makes of the lemma's obligation; a
  call-site label two procedures hold names the point check in the procedure of the
  assertion's metadata;
* end to end (`--vcgen wp`), the call-site checks (two calls to the same partial function
  in one statement, a partial call in a call argument, a call-site label two procedures
  hold) are reported with a claim at the top of the source procedure; the
  well-formedness checks, lemmas, with a claim at the top of the lemma's obligation unit
  (evaluating the lemma under the model shows it false); the termination check, whose
  obligation assumes quantified facts about `adtRank` that evaluation does not decide,
  with no claim. -/

namespace GeneratedObligationTargetTest

open Core Lambda Imperative Core.CexTestUtils

/-- Metadata labelled `a`. -/
private def mdA : MetaData Expression := #[.mk (.label "a") (.msg "a")]
/-- Metadata labelled `b`. -/
private def mdB : MetaData Expression := #[.mk (.label "b") (.msg "b")]
/-- `x ≠ 0`. -/
private def nonzero (x : String) : Expression.Expr :=
  .app default boolNotOp (.eq default (v x) (int 0))

/-- The store mapping `y` to the given value and `z` to 0. -/
private def env (y : Int) : IEnv Expression :=
  .ofStore (fun x => if x == ident "y" then some (int y)
      else if x == ident "z" then some (int 0) else none) Core.Factory

/-- `z := z + 1 @a; y := y + 1 @b`; the check `y ≠ 0` belongs to the statement `@b`. -/
private def unit : List Statement := [setS "z" (plus1 "z") mdA, setS "y" (plus1 "y") mdB]

/-- Whether the point check `y ≠ 0` at the statement with metadata `md` fails when `unit`
    runs from `env y`. -/
private def run (md : MetaData Expression) (y : Int) : Bool :=
  pointRun noPi { stmtMd := md, expr := nonzero "y" } replayFuelGuess ⟨.stmts unit (env y), []⟩

-- Fires at `@b` when `y = 0` there …
#guard run mdB 0
-- … not when `y ≠ 0`;
#guard !run mdB 3
-- the check at `@a` is evaluated in `@a`'s store (y = 0 there too) …
#guard run mdA 0
-- … and a metadata no statement has never fires.
#guard !run #[.mk (.label "c") (.msg "c")] 0

end GeneratedObligationTargetTest

namespace Strata.GeneratedObligationTargetTest

/-- A program with partial calls in assignments, a precondition, a function body, a call
    argument, a duplicated label, and a non-terminating recursive function. -/
def genPgm :=
#strata
program Core;

datatype IntList { Nil(), Cons(hd: int, tl: IntList) };

rec function bad (@[cases] xs : IntList) : int
{
  if IntList..isNil(xs) then 0 else bad(xs)
};

function g(y : int) : int
{ int.safeDiv(1, y) }

procedure c(x : int)
spec {
  requires int.gt(int.safeDiv(10, x), 0);
}
{
};

procedure d(x : int, y : int)
{
  var z : int;
  z := int.safeDiv(x, y);
};

procedure two(a : int, b : int, w : int)
spec {
  requires b != 0;
}
{
  var r : int;
  r := int.add(int.safeDiv(a, b), int.safeDiv(a, w));
};

procedure callee(p : int)
{
};

procedure e(x : int, y : int)
{
  call callee(int.safeDiv(x, y));
};

procedure dup1(x : int, y : int)
{
  var q : int;
  q := int.safeDiv(x, y);
};

procedure dup2(x : int, y : int)
{
  var q : int;
  q := int.safeDiv(x, y);
};
#end

/-- The test program translated to Core (the empty program if translation fails). -/
private def corePgm : Core.Program :=
  match strataProgramToCore genPgm with
  | .ok p => p
  | .error _ => default

-- The target each generated check names at the top of the `--vcgen symbolic` pipeline.
/--
info: bad_terminates_0 -> declCheck bad_terminates_0 Core.DeclCheckKind.lemma
g_body_calls_Int.SafeDiv_0 -> declCheck g_body_calls_Int.SafeDiv_0 Core.DeclCheckKind.lemma
c_pre_c_requires_0_calls_Int.SafeDiv_0 -> declCheck c_pre_c_requires_0_calls_Int.SafeDiv_0 Core.DeclCheckKind.lemma
set_z_calls_Int.SafeDiv_0 -> atPoint
set_r_calls_Int.SafeDiv_1 -> atPoint
init_calls_Int.SafeDiv_0 -> atPoint
set_q_calls_Int.SafeDiv_0 -> atPoint
-/
#guard_msgs in
#eval Core.CexTestUtils.upstreamTargets corePgm
  ["bad_terminates_0", "g_body_calls_Int.SafeDiv_0",
    "c_pre_c_requires_0_calls_Int.SafeDiv_0", "set_z_calls_Int.SafeDiv_0",
    "set_r_calls_Int.SafeDiv_1", "init_calls_Int.SafeDiv_0", "set_q_calls_Int.SafeDiv_0"]

/-- Each obligation the solver does not prove, with whether its lifted outcome is a lone
    claim (`Fail`). -/
private def claims (opts : Core.VerifyOptions) : IO Unit := do
  let rs ← Core.verify genPgm
    (options := Core.CexTestUtils.recordingReconstruction opts)
  for r in rs do
    let proved := match r.outcome with
      | .ok o => match o.validityProperty with | .unsat => true | _ => false
      | .error _ => false
    unless proved do
      match r.reconstruction with
      | .reconstructed o =>
        let claimed := if o.slices.isEmpty && o.claim.isSome then "claim" else "no claim"
        IO.println s!"{r.obligation.label}: {claimed}"
      | .reconstructedCFG _ => IO.println s!"{r.obligation.label}: CFG outcome"
      | .pending _ => IO.println s!"{r.obligation.label}: pending"

/--
info: bad_terminates_0: no claim
g_body_calls_Int.SafeDiv_0: claim
c_pre_c_requires_0_calls_Int.SafeDiv_0: claim
set_z_calls_Int.SafeDiv_0: claim
set_r_calls_Int.SafeDiv_1: claim
init_calls_Int.SafeDiv_0: claim
set_q_calls_Int.SafeDiv_0: claim
set_q_calls_Int.SafeDiv_0: claim
-/
#guard_msgs in
#eval claims { Core.VerifyOptions.quiet with vcgen := .wp }

end Strata.GeneratedObligationTargetTest
