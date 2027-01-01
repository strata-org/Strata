/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core.CFGLinks
meta import Strata.Transform.PrecondElim
meta import StrataTest.Languages.Core.Tests.SymExecTestSupport
import StrataDDM.Integration.Lean.HashCommands
meta import StrataTest.Languages.Core.Tests.LiftWorkBudgetTestUtils

meta section

local instance : _root_.Core.LiftWorkBudget := _root_.Core.testLiftWorkBudget

/-! # CFG back-links above symbolic execution

Each test lifts a hand-built CFG outcome through one carrier of `CFGLinks` by the runtime fold
(`CexLift.composeRuntime`), at the bracketed CFG of the procedure in the phase's input. The
incoming outcome is one unconfirmed slice at the top of the procedure's bracketed CFG, with an
oracle written by hand. The tests pin: the direct link's rerun confirms a failing oracle and
keeps a passing one as an unconfirmed slice; the guarded identity passes the outcome through
where the unit is unchanged and reruns where it changed; precondition elimination's link maps
an inserted check to the point before the command it guards, and the rerun decides it there; a
rerun that stops at an expression it cannot evaluate gives the reason `cannotEvaluateExpr`. -/

namespace Strata.Test.CFGLinks

open _root_.Core Imperative SymExecTestSupport

private abbrev E := _root_.Core.Expression

private def int (i : Int) : E.Expr := .const default (.intConst i)

/-- The id of the assertion `label` of the bracketed CFG of `n` in `p`. -/
private def idOf (p : Program) (n label : String) : AssertId E :=
  { label, md := ((CFGLinks.assertIds (CFGLinks.unitOf p (some n))).find? (·.label == label)).map
      (·.md) |>.getD .empty }

/-- One unconfirmed slice at the top of the bracketed CFG of `n` in `p`, with `n`'s factory and
    the oracle `oracle`. -/
private def topOf (p : Program) (n : String) (oracle : List Int) :
    Imperative.CFGLift.BackLinkOutcome E Command :=
  ⟨[CFGSymExecLink.topCex (CFGSourceReplay.factoryFor p n) (CFGLinks.unitOf p (some n))
    (oracle.map int)], .unconfirmed .notGenuine⟩

/-- `o` lifted through the carrier `link` for the target `t` and the procedure `n`, under the
    procedure table of `p`: the number of unconfirmed slices, the oracle of the first, and the
    entry label of the claim's CFG. -/
private def liftThrough (p : Program) (link : CFGLift.RuntimeBackLink CFGSourceReplay.CFGTarget)
    (t : CFGSourceReplay.CFGTarget) (n : String)
    (o : Imperative.CFGLift.BackLinkOutcome E Command) :
    Nat × Option (List String) × Option String :=
  let π := CFGSourceReplay.tableOf (CFGSourceReplay.procsOf p)
  let r := CexLift.composeRuntime t π [link] o (some n)
  (r.slices.length, r.slices.head?.map (·.oracle.map (toString <| Std.format ·)),
   r.claim.get?.map fun (c, _) => match c.cfg with | .atBlock _ l _ => l | _ => "?")

/-! ## The direct link

`P`'s run with `x = 1` takes the `a` branch; its oracle gives the entry values of `x` and `r`,
the declaration of `z` and the havoc. With `z = 2` the run fails `small`; with `z = 0` it
passes. -/

private def failing := progOf <|
#strata
program Core;
procedure P(x : int, out r : int)
cfg entry {
  entry: { branch (int.gt(x, 0)) goto a else goto b; }
  a: { var z : int; havoc z; r := z; check [small]: int.lt(r, x); return; }
  b: { r := 0; return; }
};
#end

private def small (p : Program) : CFGSourceReplay.CFGTarget := .assert (idOf p "P" "small") false

/-- info: some (0, none, some "$entry") -/
#guard_msgs in
#eval failing.map fun p =>
  liftThrough p (CFGLinks.directCexLink "simplify" p) (small p) "P" (topOf p "P" [1, 0, 0, 2])

/-- info: some (1, some ["1", "0", "0", "0"], none) -/
#guard_msgs in
#eval failing.map fun p =>
  liftThrough p (CFGLinks.directCexLink "simplify" p) (small p) "P" (topOf p "P" [1, 0, 0, 0])

-- An outcome with nothing lifts to nothing.
#guard (failing.map fun p =>
  liftThrough p (CFGLinks.directCexLink "simplify" p) (small p) "P" ⟨[],
      .unconfirmed .notGenuine⟩) ==
  some (0, none, none)

/-! ## The identity where the unit is unchanged

The incoming slice has the failing oracle but no claim. Where the phase left `P`'s bracketed
CFG unchanged, the slice passes through; where it changed `P` (here, the output's `b` branch
sets `r` to `1`), the link reruns the input's CFG and confirms the oracle. -/

private def changed := progOf <|
#strata
program Core;
procedure P(x : int, out r : int)
cfg entry {
  entry: { branch (int.gt(x, 0)) goto a else goto b; }
  a: { var z : int; havoc z; r := z; check [small]: int.lt(r, x); return; }
  b: { r := 1; return; }
};
#end

/-- info: some (1, some ["1", "0", "0", "2"], none) -/
#guard_msgs in
#eval failing.map fun p =>
  liftThrough p (CFGLinks.unchangedOrDirectCexLink "nondetElim" p p) (small p) "P"
    (topOf p "P" [1, 0, 0, 2])

/-- info: some (some (0, none, some "$entry")) -/
#guard_msgs in
#eval failing.map fun p => changed.map fun q =>
  liftThrough p (CFGLinks.unchangedOrDirectCexLink "nondetElim" p q) (small p) "P"
    (topOf q "P" [1, 0, 0, 2])

/-! ## Precondition elimination

`D` divides by `y` with `int.safeDiv`, whose precondition asks `y ≠ 0`; precondition
elimination inserts its check before the assignment. The check maps upstream to the point just
before the assignment, and the rerun at the input's CFG decides it there: `y = 0` reaches the
assignment with the precondition false, `y = 1` does not. -/

private def divProg := progOf <|
#strata
program Core;
procedure D(x : int, y : int, out r : int)
cfg entry {
  entry: { r := int.safeDiv(x, y); return; }
};
#end

/-- The output of precondition elimination on `p`. -/
private def precondOut (p : Program) : Option Program :=
  match _root_.Core.Transform.run p (fun p => _root_.Core.PrecondElim.precondElim p)
      { _root_.Core.Transform.CoreTransformState.emp with factory := _root_.Core.Factory } with
  | .ok (_, p') => some p'
  | .error _ => none

/-- The assertion precondition elimination inserted in `D`'s CFG body in `p'`. -/
private def insertedId (p' : Program) : Option (AssertId E) :=
  (CFGLinks.bodyOf? p' "D").bind fun (_, g) =>
    (CFGLinks.assertIds g).find? (precondElimExt ·.label)

/-- The metadata of the first command of `D`'s CFG body in `p`. -/
private def firstCmdMd (p : Program) : Option (MetaData E) :=
  (CFGLinks.bodyOf? p "D").bind fun (_, g) =>
    (CFGSourceReplay.cmdsOf g).head?.map CFGSourceReplay.cmdMd

/-- info: some (some "set_r_calls_Int.SafeDiv_0") -/
#guard_msgs in
#eval divProg.map fun p => (precondOut p).bind fun p' => (insertedId p').map (·.label)

-- The inserted check maps to the point before the assignment (not at a branch).
#guard (divProg.bind fun p => (precondOut p).bind fun p' => (insertedId p').map fun a =>
  match CFGLinks.precondElimCFGTarget p p' (.assert a false) (some "D") with
  | .point md false _ => some md == firstCmdMd p
  | _ => false) == some true

-- A check of the input keeps its target.
#guard (divProg.bind fun p => (precondOut p).map fun p' =>
  match CFGLinks.precondElimCFGTarget p p' (.assert { label := "other", md := .empty } false)
    (some "D") with
  | .assert a _ => a.label == "other"
  | _ => false) == some true

/-- The lift of the slice with the entry values `x`, `y` and `r` through precondition
    elimination's link for its inserted check. -/
private def divLift (oracle : List Int) : Option (Nat × Option (List String) × Option String) :=
  divProg.bind fun p => (precondOut p).bind fun p' => (insertedId p').map fun a =>
    liftThrough p (CFGLinks.precondElimCexLink "precondElim" p p') (.assert a false) "D"
      (topOf p' "D" oracle)

/-- info: some (0, none, some "$entry") -/
#guard_msgs in
#eval divLift [1, 0, 0]

/-- info: some (1, some ["1", "1", "0"], none) -/
#guard_msgs in
#eval divLift [1, 1, 0]

/-! ## A rerun that cannot evaluate an expression

`U` reads `g(x)`, and `g` has no body, so the direct link's rerun stops at an expression it
cannot evaluate: it keeps the slice unconfirmed and claims nothing, with the reason
`cannotEvaluateExpr`. -/

/-- A program whose procedure `U` reads `g(x)`, for a function `g` with no body. -/
private def uninterp := progOf <|
#strata
program Core;
function g (x : int) : int;
procedure U(x : int, out r : int)
cfg entry {
  entry: { r := g(x); check [pos]: int.gt(r, 0); return; }
};
#end

/-- info: some (1, true, Imperative.CexLift.UnconfirmedReason.cannotEvaluateExpr) -/
#guard_msgs in
#eval uninterp.map fun p =>
  let o := CexLift.composeRuntime (.assert (idOf p "U" "pos") false)
    (CFGSourceReplay.tableOf (CFGSourceReplay.procsOf p)) [CFGLinks.directCexLink "simplify" p]
    (topOf p "U" [1, 0]) (some "U")
  (o.slices.length, o.claim.isNone, o.reason)

end Strata.Test.CFGLinks

end
