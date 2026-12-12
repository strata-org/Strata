/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
meta import Strata.Transform.PrecondElim
meta import StrataTest.Languages.Core.Tests.ReparseTestUtils
import StrataDDM.Integration.Lean.HashCommands

/-! # `precondElim` keeps procedure blocks whole

The well-formedness lemmas `precondElim` generates for the contract of a member of a procedure
block go before the whole block, not right before the member, so they never split the run of
members. Here `Pong`, the second member of the block of `Ping`, has a precondition with a
partial call (`int.safeDiv`). Its lemma goes before `Ping`: the output keeps one block of two
members, type checks, and prints and parses back as one block. -/

meta section
open StrataDDM (Program)

namespace Strata.PrecondElimProcBlockTest

def pingPongPgm : Program :=
#strata
program Core;
rec procedure Ping(n : int, out r : int)
spec {
  requires int.ge(n, 0);
}
{
  if (int.gt(n, 0)) { call Pong(int.sub(n, 1), out r); } else { r := 0; }
}
procedure Pong(n : int, out r : int)
spec {
  requires int.ge(int.safeDiv(10, int.add(n, 1)), 0);
}
{
  if (int.gt(n, 0)) { call Ping(int.sub(n, 1), out r); } else { r := 1; }
};
#end

/-- `pingPongPgm` after `precondElim`. -/
private def elimPgm : Except String _root_.Core.Program :=
  let p := (TransM.run Inhabited.default (translateProgram pingPongPgm)).fst
  match _root_.Core.Transform.run p _root_.Core.PrecondElim.precondElim
      { _root_.Core.Transform.CoreTransformState.emp with factory := _root_.Core.Factory } with
  | .ok (_, p) => .ok p
  | .error e => .error (toString e)

/-- The kind of each declaration of `p`, with the block tag of each procedure. -/
private def shape (p : _root_.Core.Program) : List String :=
  p.decls.map fun d => match d with
    | .proc q _ => s!"proc {q.header.name.name} {d.procBlockTag?}"
    | .lemma .. => "lemma"
    | _ => "other"

-- The lemma of `Pong`'s precondition goes before the block, which stays one run of two members.
/-- info: [lemma, proc Ping (some Ping), proc Pong (some Ping)] -/
#guard_msgs in
#eval do
  let p ← IO.ofExcept elimPgm
  IO.println (shape p)

-- The output type checks, so `Ping`'s call to `Pong` is a call within one block.
#guard match elimPgm with
  | .ok p => (_root_.Core.typeCheck .quiet p).isOk
  | .error _ => false

-- Printing and parsing again gives one block, which type checks.
/-- info: [lemma, proc Ping (some Ping), proc Pong (some Ping)] -/
#guard_msgs in
#eval do
  let p ← IO.ofExcept elimPgm
  let text := toString (Core.formatProgram p (annFilter := .all))
  let q ← IO.ofExcept (← Strata.Test.CoreReparse.parseAndTranslate text)
  unless (_root_.Core.typeCheck .quiet q).isOk do
    throw (IO.userError "the reparsed program does not type check")
  IO.println (shape q)

end Strata.PrecondElimProcBlockTest
