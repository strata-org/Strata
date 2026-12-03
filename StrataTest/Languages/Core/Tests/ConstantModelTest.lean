/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
import StrataDDM.Integration.Lean.HashCommands

/-! # A counterexample reports the program's uninterpreted constants

A constant is no free variable of an obligation, but the solver gives its value, and a
counterexample without it may not show why the property fails. Here the assertion fails
exactly when the constant `c` is not positive: the counterexample reports `c`, beside the
procedure's input `x`, under every VC generator and back end. A constant with a value, an
`inline` one in particular, is not uninterpreted: it never reaches the solver as a constant
of its own, so it is not reported. -/

meta section

namespace Strata.ConstantModelTest

private def constPgm :=
#strata
program Core;

const c : int;
inline const k : int := 3;

procedure p (x : int) {
  assert [c_pos]: int.gt(int.add(c, int.mul(x, 0)), 0);
};

procedure q () {
  assert [c_pos_alone]: int.gt(c, k);
};
#end

/-- The variables of each failing obligation's model, with, for `c`, whether its value makes
    `c_pos_alone` fail (`c ≤ 3`), so the test does not depend on which value the solver
    picks. -/
private def report (options : Core.VerifyOptions) : IO Unit := do
  let results ← Core.verify constPgm (options := options)
  for r in results do
    let model := r.lexprModel.map fun (v, e) =>
      if v.name == "c" then s!"c ≤ 3: {(Lambda.LExpr.denoteInt e).map fun v => decide (v ≤ 3)}" else v.name
    IO.println s!"{r.obligation.label}: {model}{r.partialModelMarker}"

/--
info: c_pos: [x@0, c ≤ 3: (some true)]
c_pos_alone: [c ≤ 3: (some true)]
-/
#guard_msgs in
#eval report Core.VerifyOptions.quiet

/--
info: c_pos: [x@0, c ≤ 3: (some true)]
c_pos_alone: [c ≤ 3: (some true)]
-/
#guard_msgs in
#eval report { Core.VerifyOptions.quiet with incremental := true }

-- Under a passive VC generator the model is given in the program's variables at the check,
-- the constant included.
/--
info: c_pos: [x, c ≤ 3: (some true)]
c_pos_alone: [c ≤ 3: (some true)]
-/
#guard_msgs in
#eval report { Core.VerifyOptions.quiet with vcgen := .usp }

/-! A polymorphic constant reaches the solver as its copy at each type it is used at, and the
model reports the copy under its own name, which tells the copies at different types apart. -/

private def polyConstPgm :=
#strata
program Core;

function anyval<a>() : a;

procedure p () {
  assert [poly_pos]: int.gt(anyval(), 0);
};
#end

/-- The names of each obligation's model, each with whether its value is positive. -/
private def reportAll (p : StrataDDM.Program) (options : Core.VerifyOptions) : IO Unit := do
  for r in ← Core.verify p (options := options) do
    IO.println s!"{r.obligation.label}: {r.lexprModel.map fun (v, e) =>
      s!"{v.name}={(Lambda.LExpr.denoteInt e).map fun i => decide (i ≤ 0)}"}"

/--
info: poly_pos: [$__mono#anyval#int=(some true)]
-/
#guard_msgs in
#eval reportAll polyConstPgm Core.VerifyOptions.quiet

/-! A constant that a variable of the program shares a name with is left out of the model, so
the name never reads as the variable: here the output parameter `c` fails the assertion with
the value 5, while the constant `c` is above 100. The default VC generator names the parameter
by its version or not at all, and a passive one names it `c`. -/

private def sharedNamePgm :=
#strata
program Core;

const c : int;
axiom [c_big]: int.gt(c, 100);

procedure p (out c : int) {
  c := 5;
  assert [shadowed]: int.gt(c, 10);
};
#end

/-- The names and integer values of each obligation's model, in order. -/
private def reportValues (p : StrataDDM.Program) (options : Core.VerifyOptions) : IO Unit := do
  for r in ← Core.verify p (options := options) do
    IO.println s!"{r.obligation.label}: {r.lexprModel.map fun (v, e) =>
      s!"{v.name}={(Lambda.LExpr.denoteInt e).getD 0}"}; \
      lookup c = {(r.lexprModel.find? (·.1.name == "c")).bind (Lambda.LExpr.denoteInt ·.2)}"

/--
info: shadowed: []; lookup c = none
-/
#guard_msgs in
#eval reportValues sharedNamePgm Core.VerifyOptions.quiet

/--
info: shadowed: []; lookup c = none
-/
#guard_msgs in
#eval reportValues sharedNamePgm { Core.VerifyOptions.quiet with vcgen := .symbolic }

/--
info: shadowed: []; lookup c = none
-/
#guard_msgs in
#eval reportValues sharedNamePgm { Core.VerifyOptions.quiet with incremental := true }

/--
info: shadowed: [c=5]; lookup c = (some 5)
-/
#guard_msgs in
#eval reportValues sharedNamePgm { Core.VerifyOptions.quiet with vcgen := .usp }

/-! A map constant: the model reports it when the model reader reads its value back, and a
constant whose value it cannot read is left out without marking the model partial, which only a
missing variable does. -/

private def mapConstPgm :=
#strata
program Core;

function m () : Map int int;

procedure p (x : int) {
  assert [map_c]: m()[x] == 1;
};
#end

/-- The names of each obligation's model and its partial-model marker. -/
private def reportNames (p : StrataDDM.Program) (options : Core.VerifyOptions) : IO Unit := do
  for r in ← Core.verify p (options := options) do
    IO.println s!"{r.obligation.label}: {r.lexprModel.map (·.1.name)}{r.partialModelMarker}"

/--
info: map_c: [x@0, m]
-/
#guard_msgs in
#eval reportNames mapConstPgm Core.VerifyOptions.quiet

/--
info: map_c: [x@0, m]
-/
#guard_msgs in
#eval reportNames mapConstPgm { Core.VerifyOptions.quiet with incremental := true }

/--
info: map_c: [x, m]
-/
#guard_msgs in
#eval reportNames mapConstPgm { Core.VerifyOptions.quiet with vcgen := .usp }

/-! A constant whose value the solver refuses to report, such as a regular expression, which cvc5
answers with `(error ...)`: the incremental back end asks again without it, the batch back end
does not ask cvc5 for it, and the variables keep their values either way. -/

private def regexConstPgm :=
#strata
program Core;

function r () : regex;

procedure p (x : int, s : string) {
  assume x == 1;
  assert [rx]: str.in.re(s, r) && x == 2;
};
#end

/--
info: rx: [s@1, x@0]
-/
#guard_msgs in
#eval reportNames regexConstPgm { Core.VerifyOptions.quiet with incremental := true }

-- The batch back end does not ask cvc5 for the value of a `RegLan` constant at all.
/--
info: rx: [s@1, x@0]
-/
#guard_msgs in
#eval reportNames regexConstPgm Core.VerifyOptions.quiet

/--
info: rx: [s@1, x@0]
-/
#guard_msgs in
#eval reportNames regexConstPgm { Core.VerifyOptions.quiet with parallelWorkers := 2 }

/-! A refused request loses only the `RegLan` values. The program has a regex constant `r`, an
integer constant `c` and a map of regexes `rs`, all read by a failing assertion. cvc5 refuses a
request holding `r`, but gives `rs` a value. Every back end reports `rs` and `c`: the incremental
ones ask again without `r`, and the batch one never asks for `r`. The session walk runs with every
goal walked, so that its own retry is the one tested. -/

private def regexAndIntConstPgm :=
#strata
program Core;

function r () : regex;
function rs () : Map int regex;
const c : int;

procedure p (x : int, s : string) {
  assume x == 1;
  assert [rxc]: str.in.re(s, r) && str.in.re(s, rs()[x]) && x == 2 && int.gt(c, 0);
};
#end

/-- The names of each obligation's model on the batch back end, with `--incremental`, and with
    every goal walked in a session. -/
private def reportNamesEveryBackEnd (p : StrataDDM.Program) : IO Unit := do
  let prog := (TransM.run Inhabited.default (translateProgram p)).fst
  for (mode, incremental, walkAll) in
      [("batch", false, false), ("incremental", true, false), ("walked", true, true)] do
    let options := { Core.VerifyOptions.quiet with incremental }
    let solver := if walkAll then
        some (Core.IncrementalSolve.coreSMTSolver options.parallelWorkers options
          (axiomProgram := some prog) (sendAlone := false))
      else none
    match ← (Strata.Core.verifyProgram prog options (solver := solver)).toBaseIO with
    | .ok rs =>
      for r in rs do
        IO.println s!"{mode} {r.obligation.label}: {r.lexprModel.map (·.1.name)}\
          {r.partialModelMarker}"
    | .error e => IO.println s!"{mode}: error {e}"

/--
info: batch rxc: [s@1, x@0, rs, c]
incremental rxc: [s@1, x@0, rs, c]
walked rxc: [s@1, x@0, rs, c]
-/
#guard_msgs in
#eval reportNamesEveryBackEnd regexAndIntConstPgm

#guard Imperative.SMT.isErrorReply "(error \"Regular expression variables are not supported.\")"
#guard !Imperative.SMT.isErrorReply "((x 1) (s \"\"))"
#guard !Imperative.SMT.isErrorReply "((errorCount 1))"

end Strata.ConstantModelTest

end
