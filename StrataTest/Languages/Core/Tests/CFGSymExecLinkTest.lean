/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core.CFGSymExecLink
meta import Strata.Languages.Core.Verifier
meta import StrataTest.Languages.Core.Tests.SymExecTestSupport
import StrataDDM.Integration.Lean.HashCommands
meta import StrataTest.Languages.Core.Tests.LiftWorkBudgetTestUtils

meta section

local instance : _root_.Core.LiftWorkBudget := _root_.Core.testLiftWorkBudget

/-! # From symbolic execution's model to a CFG run

The path explorer runs each test program as `--vcgen symexec` runs it (`symExecRuns`), with the
obligations indexed by check as its counterexample back-link indexes them. A model is written by
hand over the run's symbols. The tests pin:
* the holder, the path the model picks, the seed it gives, and the decision of the seed's run
  of the holder's bracketed CFG; and a model of no path;
* a cover and an assertion with one id, told apart by kind;
* the cross back-link (`CFGSymExecLink.crossLink`) for a check of a given kind, on a statement
  outcome whose head holds the model;
* which runs the holder lookup reads, and a structured check that shares a CFG check's id. -/

namespace Strata.Test.CFGSymExecLink

open _root_.Core Imperative SymExecTestSupport
open Imperative.StmtLift hiding CexValidity

private abbrev E := _root_.Core.Expression

private def opts : VerifyOptions :=
  { VerifyOptions.default with verbose := .quiet, vcgen := .symexec .never }

/-- The path explorer's runs of `prog` under `--vcgen symexec`, each with its obligations by
    check, keyed as the explorer's counterexample back-link keys them, and the factory they run
    under. -/
private def runsOf (prog : Program) : Option (Lambda.Factory CoreLParams × CFGSymExecLink.Runs) :=
  match symExecRuns opts prog with
  | .ok (F, rs) =>
    let ix := symExecInputIndex prog
    some (F, rs.map fun _ r =>
      Thunk.mk fun _ => (r.get, SymExec.checkIndex
        (fun o => (symExecInputId ix ⟨o.label, o.md⟩).md) r.get))
  | .error _ => none

/-- What finding a check's holder reads about `prog`, with the checks of the structured
    procedures' bodies (`ObligationIds.programObls`) as the structured procedures' ids. -/
private def holdersOf (prog : Program) : CFGSymExecLink.Holders :=
  .of prog fun a => (ObligationIds.programObls prog).any (ObligationIds.sameId a)

/-- The id of the assertion (or, when `isCover`, the cover) `label` of the CFG body of `n`. -/
private def idOf (prog : Program) (n label : String) (isCover : Bool := false) :
    AssertId E :=
  let md := (prog.findProcByString? n).bind fun q => match q.body with
    | .cfg g _ => (CFGSourceReplay.cmdsOf g).findSome? fun c => match c with
      | .cmd (.check l _ md)
      | .cmd (.assert l _ md) => if !isCover && l == label then some md else none
      | .cmd (.cover l _ md) => if isCover && l == label then some md else none
      | _ => none
    | _ => none
  { label, md := md.getD .empty }

/-- The environment whose store gives each symbol listed in `bs` (by full name) its paired
    `int` value, at the factory `F`. -/
private def envOf (F : Lambda.Factory CoreLParams) (bs : List (String × Int)) : IEnv E :=
  { store := .ofStore fun x =>
      (bs.find? (·.1 == x.name)).map fun (_, v) => .intConst valueLoc v,
    factory := F }

/-- The obligations of the run of `n`. -/
private def oblsOf (prog : Option Program) (n : String) : IO Unit :=
  printObls <| prog.bind fun p => (runsOf p).bind fun (_, rs) => rs[n]?.map (·.get.1)

/-- The name of the holder of the check `a`. -/
private def holderOf (prog : Option Program) (a : Program → AssertId E) : Option String :=
  prog.bind fun p => (runsOf p).bind fun (_, rs) =>
    (CFGSymExecLink.holder? (holdersOf p) (Thunk.pure rs) (a p)).map (·.1.header.name.name)

/-- The label and path-condition labels of the obligation the model `bs` picks for the check
    `a` (a cover when `isCover`). -/
private def pathOf (prog : Option Program) (a : Program → AssertId E) (isCover : Bool)
    (bs : List (String × Int)) : Option (String × SymExec.OblKind × List String) :=
  prog.bind fun p => (runsOf p).bind fun (F, rs) =>
    (CFGSymExecLink.holder? (holdersOf p) (Thunk.pure rs) (a p)).bind fun (_, _, trie) =>
      ((CFGSymExecLink.path? isCover trie (envOf F bs)).run' liftWorkBudget).map fun (ob, _) =>
        (ob.label, ob.kind, ob.pc.reverse.map (·.1))

/-- The seed the model `bs` gives along the path it picks for the check `a`, in Core's text. -/
private def seedOf (prog : Option Program) (a : Program → AssertId E) (isCover : Bool)
    (bs : List (String × Int)) : Option (List (String × String) × List String) :=
  prog.bind fun p => (runsOf p).bind fun (F, rs) =>
    (CFGSymExecLink.holder? (holdersOf p) (Thunk.pure rs) (a p)).bind fun (_, r, trie) =>
      let env := envOf F bs
      ((CFGSymExecLink.path? isCover trie env).run' liftWorkBudget).bind fun (ob, cm) =>
        ((CFGSymExecLink.seed? env.factory r ob cm).run' liftWorkBudget).map fun s =>
          (s.entry.map fun (x, v) => (x, toString (Std.format v)),
           s.oracle.map (toString <| Std.format ·))

/-- Whether the model `bs` gives a claim for the check `a`, and the text of why not that its
    reason (`CexLift.UnconfirmedReason`) does not say. -/
private def decisionOf (prog : Option Program) (a : Program → AssertId E) (isCover : Bool)
    (bs : List (String × Int)) : Option (Bool × Option String) :=
  prog.bind fun p => (runsOf p).map fun (F, rs) =>
    let π := CFGSourceReplay.tableOf (CFGSourceReplay.procsOf p)
    let d := CFGSymExecLink.decideModel π (CFGSourceReplay.factoryFor p "P") (holdersOf p)
      (Thunk.pure rs) isCover (a p) (envOf F bs)
    (d.1.isSome, d.2.2)

/-! ## An assertion that fails on one path

`P` branches on `x`; on the `a` branch it havocs `z` and asserts `r < x` with `r := z`. A model
with `x > 0` and `z ≥ x` picks that path and gives a run that fails the assertion. -/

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

private def small (p : Program) : AssertId E := idOf p "P" "small"

/-- info: [small] under [int.gt($__sym0_x_0, 0)]  check: int.lt($__sym0_z_3, $__sym0_x_0) -/
#guard_msgs in
#eval oblsOf failing "P"

#guard holderOf failing small == some "P"

/-- The model `x = 1`, with the havoc's choice `z = 2`. -/
private def fails : List (String × Int) := [("$__sym0_x_0", 1), ("$__sym0_z_3", 2)]

/--
info: some ("small", Core.SymExec.OblKind.assert, ["<label_ite_cond_true: int.gt($__sym0_x_0, 0)>"])
-/
#guard_msgs in
#eval pathOf failing small false fails

-- The seed: `x`'s entry value, the output's default, and the two choices (the declaration of
-- `z`, which the model leaves at its default, and the havoc).
/-- info: some ([("x", "1"), ("r", "0")], ["0", "2"]) -/
#guard_msgs in
#eval seedOf failing small false fails

/-- info: some (true, none) -/
#guard_msgs in
#eval decisionOf failing small false fails

-- A model along the path whose run passes the assertion: the decision says why not.
/-- info: some (false, some "its replay does not fail the check") -/
#guard_msgs in
#eval decisionOf failing small false [("$__sym0_x_0", 1), ("$__sym0_z_3", 0)]

-- A model of no path to the check (`x ≤ 0` takes the other branch): no path, no seed, no claim.
#guard pathOf failing small false [("$__sym0_x_0", -1)] == none
#guard seedOf failing small false [("$__sym0_x_0", -1)] == none
/--
info: some (false, some "the solver's model describes no path of the path explorer's run of `P`
  to the check")
-/
#guard_msgs (whitespace := lax) in
#eval decisionOf failing small false [("$__sym0_x_0", -1)]

-- A check no procedure's run has gives neither a claim nor a reason.
#guard holderOf failing (fun p => { idOf p "P" "small" with label := "nosuch" }) == none
#guard decisionOf failing (fun p => { idOf p "P" "small" with label := "nosuch" }) false fails ==
  some (false, none)

/-! ## A cover and an assertion with one id

`P` asserts `x < 5` on the `a` branch and covers `x < 5` on the `b` branch, both labeled `c`;
the cover is given the assertion's metadata, so both checks have one id and their obligations
are one group of the run's index. The path the model picks must be of the reported check's
kind. -/

/-- `prog` with each cover labeled `label` of `P`'s CFG body given the metadata `md`. -/
private def withCoverMd (label : String) (md : MetaData E) (prog : Program) : Program :=
  { prog with decls := prog.decls.map fun
    | .proc q dmd => match q.body with
      | .cfg g opq =>
        let fc : Command → Command := fun
          | .cmd (.cover l e m) => .cmd (.cover l e (if l == label then md else m))
          | c => c
        .proc { q with body := .cfg (_root_.Core.DetCFG.mapCmdsGuards g fc id) opq } dmd
      | _ => .proc q dmd
    | d => d }

private def sameId := (progOf <|
#strata
program Core;
procedure P(x : int, out r : int)
cfg entry {
  entry: { branch (int.gt(x, 0)) goto a else goto b; }
  a: { r := 1; check [c]: int.lt(x, 5); return; }
  b: { r := 2; cover [c]: int.lt(x, 5); return; }
};
#end).map fun p => withCoverMd "c" (idOf p "P" "c").md p

private def cId (p : Program) : AssertId E := idOf p "P" "c"

#guard (sameId.map fun p => idOf p "P" "c" true == cId p) == some true

/--
info: [c] under [int.gt($__sym0_x_0, 0)]  check: int.lt($__sym0_x_0, 5)
[c] under [if int.gt($__sym0_x_0, 0) then false else true]  check: int.lt($__sym0_x_0, 5)
-/
#guard_msgs in
#eval oblsOf sameId "P"

-- `x = 7` is on the assertion's path: the assertion is picked, the cover is not.
/--
info: some ("c", Core.SymExec.OblKind.assert, ["<label_ite_cond_true: int.gt($__sym0_x_0, 0)>"])
-/
#guard_msgs in
#eval pathOf sameId cId false [("$__sym0_x_0", 7)]
#guard pathOf sameId cId true [("$__sym0_x_0", 7)] == none
/-- info: some (true, none) -/
#guard_msgs in
#eval decisionOf sameId cId false [("$__sym0_x_0", 7)]

-- `x = -1` is on the cover's path: the cover is picked and reached with its condition true.
/--
info: some ("c", Core.SymExec.OblKind.cover, ["<label_ite_cond_false: !(int.gt($__sym0_x_0, 0))>"])
-/
#guard_msgs in
#eval pathOf sameId cId true [("$__sym0_x_0", -1)]
#guard pathOf sameId cId false [("$__sym0_x_0", -1)] == none
/-- info: some (true, none) -/
#guard_msgs in
#eval decisionOf sameId cId true [("$__sym0_x_0", -1)]
/--
info: some (false, some "the solver's model describes no path of the path explorer's run of `P`
  to the check")
-/
#guard_msgs (whitespace := lax) in
#eval decisionOf sameId cId false [("$__sym0_x_0", -1)]

/-! ## The cross back-link

The cross back-link at the explorer's phase, wired as the verifier wires it (a check's id at the
input is `symExecInputId` of its id at the output), lifts a statement outcome whose head's store
is the model. Each test shows whether the link applies to the check, the procedure it names, and
the lifted outcome's unconfirmed slices and claim, with the entry label of the CFG the claim
starts at. -/

/-- The cross back-link's reading of the check `a` (a cover when `isCover`) with the model `bs`:
    whether it applies, the procedure it names, and, lifted at its unit, the number of
    unconfirmed slices and the label of the block the claim starts at. -/
private def crossOf (prog : Option Program) (a : Program → AssertId E)
    (bs : List (String × Int)) (isCover : Bool := false) :
    Option (Bool × Option String × Nat × Option String) :=
  prog.bind fun p => (runsOf p).map fun (F, rs) =>
    let x := CFGSymExecLink.crossLink "symExec" (symExecInputId (symExecInputIndex p))
      (Thunk.pure (holdersOf p)) (Thunk.pure rs) symExecHeadEnv isCover
    let t : Target := .assert (a p)
    let π := CFGSourceReplay.tableOf (CFGSourceReplay.procsOf p)
    let o : BackLinkOutcome E Command :=
      ⟨[{ cfg := .stmts [] (envOf F bs), oracle := [] }], .unconfirmed .notGenuine⟩
    let r := (x.build (x.upstreamTarget t none) none π).lift (x.sourceUnit t none) o
    (x.applies t none, x.rename t none, r.slices.length,
     r.claim.get?.map fun (c, _) => match c.cfg with | .atBlock _ l _ => l | _ => "?")

-- The failing model gives a claim at the top of `P`'s bracketed CFG.
/-- info: some (true, some "P", 0, some "$entry") -/
#guard_msgs in
#eval crossOf failing small fails

-- A model whose run passes the check gives the run's start as an unconfirmed slice.
/-- info: some (true, some "P", 1, none) -/
#guard_msgs in
#eval crossOf failing small [("$__sym0_x_0", 1), ("$__sym0_z_3", 0)]

-- A model of no path gives nothing.
/-- info: some (true, some "P", 0, none) -/
#guard_msgs in
#eval crossOf failing small [("$__sym0_x_0", -1)]

-- The link reads the path of the reported check's kind. For the cover, `x = -1` is on its path,
-- and its run reaches the cover with its condition true: a claim.
/-- info: some (true, some "P", 0, some "$entry") -/
#guard_msgs in
#eval crossOf sameId cId [("$__sym0_x_0", -1)] (isCover := true)

-- For the assertion, `x = -1` is on no path of its kind, so the cover's run is not its claim.
/-- info: some (true, some "P", 0, none) -/
#guard_msgs in
#eval crossOf sameId cId [("$__sym0_x_0", -1)]

-- For the assertion, `x = 7` is on its path, and its run fails it: a claim.
/-- info: some (true, some "P", 0, some "$entry") -/
#guard_msgs in
#eval crossOf sameId cId [("$__sym0_x_0", 7)]

/-! A structured procedure holds its own checks: the cross back-link does not apply, and it
lifts nothing. -/

private def structured := progOf <|
#strata
program Core;
procedure Q(x : int, out r : int)
{
  r := x;
  check [big]: int.gt(r, 0);
};
#end

/-- The id of the assertion `label` of the structured body of `n`. -/
private def stmtIdOf (prog : Program) (n label : String) : AssertId E :=
  let md := (prog.findProcByString? n).bind fun q => match q.body with
    | .structured ss _ => (ObligationIds.stmtsObls ss).findSome? fun i =>
        if i.label == label then some i.md else none
    | _ => none
  { label, md := md.getD .empty }

/-- info: some (false, none, 0, none) -/
#guard_msgs in
#eval crossOf structured (stmtIdOf · "Q" "big") [("$__sym0_x_0", 0)]

/-! ## Which runs the holder reads

The holder lookup reads only the runs of the procedures with a CFG body that have a check with
the label (`CFGSymExecLink.cfgProcsByLabel`). A program with no CFG body has none, so its
checks read no run at all. -/

#guard (structured.map fun p => (CFGSymExecLink.cfgProcsByLabel p).isEmpty) == some true

/-! `R` has no check labeled `small`, so its run is not read: here `R`'s run is replaced by
`P`'s, which has the check, and `P` is still the one holder. -/

private def twoCfg := progOf <|
#strata
program Core;
procedure P(x : int, out r : int)
cfg entry {
  entry: { branch (int.gt(x, 0)) goto a else goto b; }
  a: { var z : int; havoc z; r := z; check [small]: int.lt(r, x); return; }
  b: { r := 0; return; }
};
procedure R(y : int, out s : int)
cfg entry {
  entry: { s := y; check [other]: int.ge(s, y); return; }
};
#end

/-- The name of the holder of the check `a`, with the run of `R` replaced by that of `P`. -/
private def holderSwapped (prog : Option Program) (a : Program → AssertId E) : Option String :=
  prog.bind fun p => (runsOf p).bind fun (_, rs) =>
    let rs := match rs["P"]? with | some r => rs.insert "R" r | none => rs
    (CFGSymExecLink.holder? (holdersOf p) (Thunk.pure rs) (a p)).map (·.1.header.name.name)

#guard (twoCfg.map fun p => ((CFGSymExecLink.cfgProcsByLabel p).getD "small" #[]).map
  (·.header.name.name)) == some #["P"]
#guard holderSwapped twoCfg small == some "P"

/-! A structured procedure `Q` whose unit has a check with the id of `P`'s check: neither is
the one holder, so the cross back-link does not apply. -/

/-- `prog` with each top-level assertion labeled `label` of the structured body of `n` given
    the metadata `md`. -/
private def withStmtAssertMd (n label : String) (md : MetaData E) (prog : Program) : Program :=
  { prog with decls := prog.decls.map fun
    | .proc q dmd => match q.body with
      | .structured ss opq =>
        if q.header.name.name != n then .proc q dmd else
        let fs : Statement → Statement := fun
          | .cmd (.cmd (.assert l e m)) => .cmd (.cmd (.assert l e (if l == label then md else m)))
          | .cmd (.cmd (.check l e m)) => .cmd (.cmd (.check l e (if l == label then md else m)))
          | s => s
        .proc { q with body := .structured (ss.map fs) opq } dmd
      | _ => .proc q dmd
    | d => d }

private def shared := (progOf <|
#strata
program Core;
procedure P(x : int, out r : int)
cfg entry {
  entry: { r := x; check [small]: int.lt(r, 5); return; }
};
procedure Q(x : int, out r : int)
{
  r := x;
  check [small]: int.lt(r, 5);
};
#end).map fun p => withStmtAssertMd "Q" "small" (idOf p "P" "small").md p

#guard (shared.map fun p => stmtIdOf p "Q" "small" == small p) == some true
#guard holderOf shared small == none
/-- info: some (false, none, 0, none) -/
#guard_msgs in
#eval crossOf shared small [("$__sym0_x_0", 7)]

end Strata.Test.CFGSymExecLink

end
