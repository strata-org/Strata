/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
meta import Strata.Languages.Core.DDMTransform.Translate
meta import Strata.Languages.Core.CFGSourceReplay
meta import Strata.Transform.CFGLoopElim
import StrataDDM.Integration.Lean.HashCommands
meta import StrataTest.Languages.Core.Tests.LiftWorkBudgetTestUtils

meta section

/-! # Deciding CFG counterexamples by rerunning them

`CFGSourceReplay.decideAtW` reruns a source CFG procedure, bracketed with its contract
(`CFGSourceReplay.prepare`), from a seed (entry values and choices), and gives a claim only
when that run fails the target. Each test writes the check (`SourceCheck`) itself. Loop
invariants and precondition-elimination checks are decided by walks over the run. Each section
pins one behavior: the kinds of check (an assertion, a postcondition, a loop invariant on entry
and after an iteration, a callee's precondition from call elimination, a
precondition-elimination check), an output's entry value, the seed's choices, a callee that
leaves its contract, a failing check before the target, failures in a recursive activation,
a cover reached in one, and an assertion and a cover with the same id, each decided by the
checks of its own kind. -/

namespace Strata.Test.CFGSourceReplay

open Strata _root_.Strata.Core

local instance : _root_.Core.LiftWorkBudget := _root_.Core.testLiftWorkBudget

private abbrev E := _root_.Core.Expression

private def translate (p : StrataDDM.Program) : _root_.Core.Program :=
  (TransM.run Inhabited.default (translateProgram p)).fst

private def int (i : Int) : E.Expr := .const default (.intConst i)

private def procOf (p : _root_.Core.Program) (n : String) : Option _root_.Core.Procedure :=
  _root_.Core.CFGSourceReplay.procsOf p |>.find? (·.header.name.name == n)

/-- The metadata of the assertion or checked postcondition `label` of procedure `n`. -/
private def mdOf (p : _root_.Core.Program) (n label : String) : Imperative.MetaData E :=
  match procOf p n with
  | some q => match q.body with
    | .cfg cfg _ =>
      let g := _root_.Core.CFGLoopElim.bracketed q cfg
      ((_root_.Core.CFGSourceReplay.cmdsOf g).findSome? fun c => match c with
        | .cmd (.check l _ md)
        | .cmd (.assert l _ md) => if l == label then some md else none
        | _ => none).getD .empty
    | _ => .empty
  | none => .empty

/-- Decide the seed for the check `c` of procedure `n` at its bracketed CFG, callees resolved
    by the program's procedure table. -/
private def decision (p : _root_.Core.Program) (n : String)
    (c : _root_.Core.CFGSourceReplay.SourceCheck) (entry : List (String × E.Expr))
    (oracle : List E.Expr := []) :
    Option (Option (_root_.Core.CFGLift.CFGCex × Nat) × Imperative.CexLift.UnconfirmedReason ×
      Option String) := do
  let q ← procOf p n
  let (g, target) ← _root_.Core.CFGSourceReplay.prepare q c
  let F := _root_.Core.CFGSourceReplay.factoryFor p n
  let o ← _root_.Core.CFGSourceReplay.oracleOf F q { entry, oracle }
  let π := _root_.Core.CFGSourceReplay.tableOf (_root_.Core.CFGSourceReplay.procsOf p)
  return _root_.Core.CFGSourceReplay.decideAtW π F g target o

/-- Whether the seed gives a claim for the check `c` of procedure `n`: `none` when the
    check's target cannot be built. -/
private def confirms (p : _root_.Core.Program) (n : String)
    (c : _root_.Core.CFGSourceReplay.SourceCheck) (entry : List (String × E.Expr))
    (oracle : List E.Expr := []) : Option Bool :=
  (decision p n c entry oracle).map (·.1.isSome)

/-- The assertion or checked postcondition `label` of procedure `n`. -/
private def chk (p : _root_.Core.Program) (n label : String) :
    _root_.Core.CFGSourceReplay.SourceCheck :=
  .check label (mdOf p n label)

/-! ## An assertion and a postcondition of an acyclic CFG

`P`'s assertion `pos` fails exactly when `x ≤ 0`, and its postcondition `post` when
`x = 3`. -/

def acyclic :=
#strata
program Core;
procedure P(x : int, out y : int)
spec { ensures [post]: (y != 3); }
cfg entry {
  entry: { branch (int.gt(x, 0)) goto pos else goto neg; }
  pos: { y := x; goto done; }
  neg: { y := 0; check [pos]: int.gt(y, 0); goto done; }
  done: { return; }
};
#end

/-- info: (some true, some false, some true, some false) -/
#guard_msgs in
#eval
  let p := translate acyclic.program
  (confirms p "P" (chk p "P" "pos") [("x", int 0)],
   confirms p "P" (chk p "P" "pos") [("x", int 5)],
   confirms p "P" (chk p "P" "post") [("x", int 3)],
   confirms p "P" (chk p "P" "post") [("x", int 4)])

/-! ## An output read before it is written

`O`'s assertion reads its output `y` before any write; it fails when `y = 5`. The seed's entry
value of `y` is the value the run starts with. -/

def outRead :=
#strata
program Core;
procedure O(out y : int)
cfg entry {
  entry: { check [y5]: y != 5; return; }
};
#end

/-- info: (some true, some false) -/
#guard_msgs in
#eval
  let p := translate outRead.program
  (confirms p "O" (chk p "O" "y5") [("y", int 5)],
   confirms p "O" (chk p "O" "y5") [("y", int 4)])

/-! ## A nondeterministic choice

`Q` declares `z` without a value and then havocs it; its assertion fails when the run's
second choice, the havoc's, is negative. The seed's oracle supplies both choices. -/

def choice :=
#strata
program Core;
procedure Q(out y : int)
cfg entry {
  entry: { var z : int; havoc z; y := z; check [nn]: int.ge(y, 0); return; }
};
#end

/-- info: (some true, some false) -/
#guard_msgs in
#eval
  let p := translate choice.program
  (confirms p "Q" (chk p "Q" "nn") [] [int 5, int (-1)],
   confirms p "Q" (chk p "Q" "nn") [] [int (-1), int 2])

/-! ## Loop invariants

`L`'s loop at `head` has the invariant `i ≤ n`. With `n < 0` it fails on entry (`i = 0`);
with `n ≥ 0` it holds on entry and is maintained. `M`'s invariant `i ≤ 2` holds on entry
and fails after the iteration that ends with `i = 3`. The checks' names are the ones CFG loop
elimination gives them. -/

def loops :=
#strata
program Core;
procedure L(n : int, out i : int)
cfg entry {
  entry: { i := 0; goto head; }
  @[loopInvariant = (int.le(i, n))]
  head: { branch (int.lt(i, n)) goto body else goto done; }
  body: { i := int.add(i, 1); goto head; }
  done: { return; }
};
procedure M(n : int, out i : int)
cfg entry {
  entry: { i := 0; goto head; }
  @[loopInvariant = (int.le(i, 2))]
  head: { branch (int.lt(i, n)) goto body else goto done; }
  body: { i := int.add(i, 1); goto head; }
  done: { return; }
};
#end

/-- The loop-invariant checks of CFG loop elimination for procedure `n`, each with its name
    (`entry_<h>_<i>` on entry to the loop at `h`, `maintain_<h>_<b>_<i>` after an iteration
    ending in the back edge from `b`), from the loops of its CFG and their invariants. -/
private def loopChecksOf (p : _root_.Core.Program) (n : String) :
    List (String × _root_.Core.CFGSourceReplay.SourceCheck) :=
  match procOf p n with
  | some q => match q.body with
    | .cfg cfg _ => (_root_.Core.CFGSourceReplay.loopEdges cfg).toList.flatMap fun (h, srcs) =>
      let invs : List E.Expr := match cfg.blocks.lookup h with
        | some b => b.md.loopInvariantValues.filterMap fun v => match v with
          | .expr x => some x
          | _ => none
        | none => []
      let entries := invs.zipIdx.map fun (inv, i) => (s!"entry_{h}_{i}", .loopEntry h inv)
      let maintains := srcs.toList.flatMap fun b =>
        invs.zipIdx.map fun (inv, i) => (s!"maintain_{h}_{b}_{i}", .loopMaintain h b inv)
      entries ++ maintains
    | _ => []
  | none => []

/-- Whether each loop check of `n` is confirmed from the entry value `v` of `n`. -/
private def loopConfirms (p : _root_.Core.Program) (n : String) (v : Int) :
    List (String × Option Bool) :=
  (loopChecksOf p n).map fun (l, c) => (l, confirms p n c [("n", int v)])

/--
info: [(entry_head_0, (some true)), (maintain_head_body_0, (some false))]
[(entry_head_0, (some false)), (maintain_head_body_0, (some false))]
[(entry_head_0, (some false)), (maintain_head_body_0, (some true))]
[(entry_head_0, (some false)), (maintain_head_body_0, (some false))]
-/
#guard_msgs in
#eval do
  let p := translate loops.program
  IO.println (loopConfirms p "L" (-1))
  IO.println (loopConfirms p "L" 5)
  IO.println (loopConfirms p "M" 5)
  IO.println (loopConfirms p "M" 2)

/-! ## A callee's precondition, checked by call elimination

`C` calls `D`, whose precondition `pre` asks `a > 0`, with `a = x`. Call elimination's
assertion of `pre` at the call fails when `x ≤ 0`. -/

def callee :=
#strata
program Core;
procedure D(a : int, out b : int)
spec { requires [pre]: int.gt(a, 0); ensures [dpost]: (b == a); }
{ b := a; };
procedure C(x : int, out y : int)
cfg entry {
  entry: { call D(x, out y); return; }
};
#end

/-- Call elimination's assertion of `D`'s `pre` at `C`'s call. -/
private def callElimCheck (p : _root_.Core.Program) :
    Option _root_.Core.CFGSourceReplay.SourceCheck := do
  let callMd : Imperative.MetaData E := match procOf p "C" with
    | some q => match q.body with
      | .cfg cfg _ => ((_root_.Core.CFGSourceReplay.cmdsOf cfg).findSome? fun c => match c with
        | .call _ _ _ md => some md
        | _ => none).getD .empty
      | _ => .empty
    | none => .empty
  let d ← procOf p "D"
  let pre ← d.spec.preconditions.find? "pre"
  return .precondition d "pre" pre.md callMd

/-- info: (some true, some false) -/
#guard_msgs in
#eval
  let p := translate callee.program
  (callElimCheck p |>.bind fun c => confirms p "C" c [("x", int 0)],
   callElimCheck p |>.bind fun c => confirms p "C" c [("x", int 1)])

/-! ## A precondition-elimination check

The check sits before `R`'s assignment `y := …`, where precondition elimination would insert
it; the walk watches for that assignment and evaluates the check's expression there. The
check's expression is `S`'s assertion `x ≥ 1`. -/

def point :=
#strata
program Core;
procedure R(x : int, out y : int)
cfg entry {
  entry: { y := x; return; }
};
procedure S(x : int, out y : int)
cfg entry {
  entry: { check [s]: int.ge(x, 1); return; }
};
#end

/-- The check of `S`'s assertion expression just before `R`'s first command, as precondition
    elimination places its checks. -/
private def pointCheck (p : _root_.Core.Program) :
    Option _root_.Core.CFGSourceReplay.SourceCheck := do
  let r ← procOf p "R"
  let s ← procOf p "S"
  let .cfg rc _ := r.body | none
  let .cfg sc _ := s.body | none
  let e ← (_root_.Core.CFGSourceReplay.cmdsOf sc).findSome? fun c => match c with
    | .cmd (.check _ e _)
    | .cmd (.assert _ e _) => some e
    | _ => none
  let c ← (_root_.Core.CFGSourceReplay.cmdsOf rc).head?
  return .point (_root_.Core.CFGSourceReplay.cmdMd c) false e

/-- info: (some true, some false) -/
#guard_msgs in
#eval
  let p := translate point.program
  (pointCheck p |>.bind fun c => confirms p "R" c [("x", int 0)],
   pointCheck p |>.bind fun c => confirms p "R" c [("x", int 3)])

/-! ## A callee that leaves its contract

`G`'s body returns `v + 1`, breaking its postcondition `r == v`. `H`'s assertion `w == u`
fails on every run, but only because `G` broke that postcondition. A call assumes its callee's
postconditions when it returns, as the verification condition does, so the run stops there and
no seed is confirmed. -/

def leaves :=
#strata
program Core;
procedure G(v : int, out r : int)
spec { ensures [gpost]: (r == v); }
{ r := int.add(v, 1); };
procedure H(u : int, out w : int)
cfg entry {
  entry: { call G(u, out w); check [eq]: (w == u); return; }
};
#end

/-- info: some false -/
#guard_msgs in
#eval
  let p := translate leaves.program
  confirms p "H" (chk p "H" "eq") [("u", int 0)]

/-! ## A callee that breaks a free postcondition

`G2`'s body returns `v + 1`, breaking its free postcondition `gfree`, which no check states but
every call assumes when it returns. `H2`'s assertion fails only because of that, so the run
stops at the assumption and no seed is confirmed. -/

def leavesFree :=
#strata
program Core;
procedure G2(v : int, out r : int)
spec { free ensures [gfree]: (r == v); }
{ r := int.add(v, 1); };
procedure H2(u : int, out w : int)
cfg entry {
  entry: { call G2(u, out w); check [eq2]: (w == u); return; }
};
#end

/-- info: some false -/
#guard_msgs in
#eval
  let p := translate leavesFree.program
  confirms p "H2" (chk p "H2" "eq2") [("u", int 0)]

/-! ## Past a failing assertion, and up to a failing call precondition

`A`'s assertion `early` fails when `x ≤ 5` and `late` when `x ≤ 0`. The replay goes on past
a failing assertion, so with `x = 0` both are confirmed.

`T` calls `U` twice with `a = x`; `U`'s precondition asks `a > 0`. A call asserts its callee's
preconditions and then assumes them, so with `x = 0` the first call's check is confirmed and the
run stops at the assumption after it: the second call's check is not confirmed. With `x = 3` no
check fails. -/

def pastFailures :=
#strata
program Core;
procedure A(x : int, out y : int)
cfg entry {
  entry: { check [early]: int.gt(x, 5); check [late]: int.gt(x, 0); return; }
};
procedure U(a : int, out b : int)
spec { requires [upre]: int.gt(a, 0); ensures [upost]: int.gt(b, 0); }
{ b := 1; };
procedure T(x : int, out y : int)
cfg entry {
  entry: { var z : int; call U(x, out z); call U(x, out y); return; }
};
#end

/-- Call elimination's assertions of `U`'s `upre` at `T`'s two calls, in order. -/
private def callChecks (p : _root_.Core.Program) :
    List _root_.Core.CFGSourceReplay.SourceCheck :=
  let calls : List (Imperative.MetaData E) := match procOf p "T" with
    | some q => match q.body with
      | .cfg cfg _ => (_root_.Core.CFGSourceReplay.cmdsOf cfg).filterMap fun c => match c with
        | .call _ _ _ md => some md
        | _ => none
      | _ => []
    | none => []
  match procOf p "U" with
  | some u => match u.spec.preconditions.find? "upre" with
    | some pre => calls.map fun callMd => .precondition u "upre" pre.md callMd
    | none => []
  | none => []

/--
info: ((some true), (some true))
[(some true), (some false)]
[(some false), (some false)]
-/
#guard_msgs in
#eval do
  let p := translate pastFailures.program
  IO.println (confirms p "A" (chk p "A" "early") [("x", int 0)],
    confirms p "A" (chk p "A" "late") [("x", int 0)])
  -- `z`'s declaration draws a value first.
  IO.println ((callChecks p).map fun c => confirms p "T" c [("x", int 0)] [int 0])
  IO.println ((callChecks p).map fun c => confirms p "T" c [("x", int 3)] [int 0])

/-! ## A failure in a recursive activation

`R` calls itself with `n - 1` and `d + 1` while `n > 0`; `b` fails at the base case when
`d ≥ 1`, which only a recursive activation reaches from `d = 0`. With `n = 1, d = 0` the
failure is in the recursive activation, and it confirms `b`; with `n = 0, d = 0` no activation
fails. -/

def recursive :=
#strata
program Core;
procedure R(n : int, d : int, out y : int)
cfg entry {
  entry: { branch (int.gt(n, 0)) goto again else goto base; }
  again: { call R(int.sub(n, 1), int.add(d, 1), out y); return; }
  base: { check [b]: int.lt(d, 1); y := 0; return; }
};
#end

/-- info: (some true, some false) -/
#guard_msgs in
#eval
  let p := translate recursive.program
  (confirms p "R" (chk p "R" "b") [("n", int 1), ("d", int 0)],
   confirms p "R" (chk p "R" "b") [("n", int 0), ("d", int 0)])

/-! `F`'s postcondition `fpost`, `y < 1`, fails at the base case when `d ≥ 1`. With
`n = 1, d = 0` only the recursive activation fails it, and that confirms `fpost`; with
`n = 0, d = 0` it holds. -/

def recursivePost :=
#strata
program Core;
procedure F(n : int, d : int, out y : int)
spec { ensures [fpost]: int.lt(y, 1); }
cfg entry {
  entry: { branch (int.gt(n, 0)) goto again else goto base; }
  again: { call F(int.sub(n, 1), int.add(d, 1), out y); return; }
  base: { y := d; return; }
};
#end

/-- info: (some true, some false) -/
#guard_msgs in
#eval
  let p := translate recursivePost.program
  (confirms p "F" (chk p "F" "fpost") [("n", int 1), ("d", int 0)],
   confirms p "F" (chk p "F" "fpost") [("n", int 0), ("d", int 0)])

/-! ## A cover reached in a recursive activation

`RC`'s cover `rc` holds at the base case when `d ≥ 1`, which only a recursive activation
reaches from `d = 0`. The seed `n = 1, d = 0` confirms it through the recursive activation,
and `n = 0, d = 0` does not. -/

def recursiveCover :=
#strata
program Core;
procedure RC(n : int, d : int, out y : int)
cfg entry {
  entry: { branch (int.gt(n, 0)) goto again else goto base; }
  again: { call RC(int.sub(n, 1), int.add(d, 1), out y); return; }
  base: { cover [rc]: int.ge(d, 1); y := 0; return; }
};
#end

/-- The metadata of the cover `label` of procedure `n`. -/
private def coverMdOf (p : _root_.Core.Program) (n label : String) : Imperative.MetaData E :=
  match procOf p n with
  | some q => match q.body with
    | .cfg cfg _ =>
      let g := _root_.Core.CFGLoopElim.bracketed q cfg
      ((_root_.Core.CFGSourceReplay.cmdsOf g).findSome? fun c => match c with
        | .cmd (.cover l _ md) => if l == label then some md else none
        | _ => none).getD .empty
    | _ => .empty
  | none => .empty

/-- info: (some true, some false) -/
#guard_msgs in
#eval
  let p := translate recursiveCover.program
  let c := .cover "rc" (coverMdOf p "RC" "rc")
  (confirms p "RC" c [("n", int 1), ("d", int 0)],
   confirms p "RC" c [("n", int 0), ("d", int 0)])

/-! ## An assertion and a cover with the same id

`K` reaches the cover `k` with its condition true and then the assertion `k`, which holds; `J`
fails the assertion `k` and then reaches the cover `k` with its condition false. The two
checks of each have the same metadata (`sameIds`). An assertion target is decided by
assertions only and a cover target by covers only: `K`'s assertion and `J`'s cover are not
confirmed, `K`'s cover and `J`'s assertion are. `I` reaches the cover `k` with its condition
true and then fails the assertion `k`: the cover does not stop the run for the assertion
target, so `I`'s assertion is confirmed. -/

def sharedIds :=
#strata
program Core;
procedure K(out y : int)
cfg entry {
  entry: { y := 0; cover [k]: (y == 0); check [k]: (y == 0); return; }
};
procedure J(out y : int)
cfg entry {
  entry: { y := 0; check [k]: (y == 1); cover [k]: (y == 1); return; }
};
procedure I(out y : int)
cfg entry {
  entry: { y := 0; cover [k]: (y == 0); check [k]: (y == 1); return; }
};
#end

/-- `p` with the metadata of every assertion and cover of a CFG body empty. -/
private def sameIds (p : _root_.Core.Program) : _root_.Core.Program :=
  let clear : _root_.Core.Command → _root_.Core.Command
    | .cmd (.assert l e _) => .cmd (.assert l e #[])
    | .cmd (.check l e _) => .cmd (.check l e #[])
    | .cmd (.cover l e _) => .cmd (.cover l e #[])
    | c => c
  { p with decls := p.decls.map fun
    | .proc q md => .proc { q with body := match q.body with
        | .cfg g o => .cfg { g with blocks := g.blocks.map fun (l, b) =>
            (l, { b with cmds := b.cmds.map clear }) } o
        | b => b } md
    | d => d }

/-- info: (some false, some true, some true, some false, some true) -/
#guard_msgs in
#eval
  let p := sameIds (translate sharedIds.program)
  (confirms p "K" (.check "k" #[]) [], confirms p "K" (.cover "k" #[]) [],
   confirms p "J" (.check "k" #[]) [], confirms p "J" (.cover "k" #[]) [],
   confirms p "I" (.check "k" #[]) [])

/-! ## Why a seed is not confirmed

`CFGSourceReplay.decideAtW` says what the run did instead of confirming, as a reason with the text
of what the reason does not say: `H`'s run stops at the assumption of `G`'s postcondition
`gpost`, which `G`'s body breaks (`stopsAt`); `T`'s run, for its second call's check with
`x = 0`, stops at the assumption of the first call's precondition `upre` (`stopsAt`); `A`'s run
for `late` with `x = 5` ends without failing it (`notGenuine`, with the text). -/

/-- Why the seed is not confirmed for the check `c` of procedure `n`: the reason, with the text
    of what it does not say. -/
private def why (p : _root_.Core.Program) (n : String)
    (c : _root_.Core.CFGSourceReplay.SourceCheck) (entry : List (String × E.Expr))
    (oracle : List E.Expr := []) : Option (Imperative.CexLift.UnconfirmedReason × Option String) :=
  (decision p n c entry oracle).map (·.2)

/--
info: some (Imperative.CexLift.UnconfirmedReason.stopsAt "gpost", none)
some (Imperative.CexLift.UnconfirmedReason.stopsAt "upre", none)
some (Imperative.CexLift.UnconfirmedReason.notGenuine, some "its replay does not fail the check")
-/
#guard_msgs in
#eval do
  let lv := translate leaves.program
  IO.println (repr (why lv "H" (chk lv "H" "eq") [("u", int 0)]))
  let pf := translate pastFailures.program
  IO.println (repr ((callChecks pf).getLast?.bind fun c => why pf "T" c [("x", int 0)] [int 0]))
  IO.println (repr (why pf "A" (chk pf "A" "late") [("x", int 5)]))

end Strata.Test.CFGSourceReplay

end
