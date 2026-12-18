/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core.SymExecTreeProps
meta import Strata.Languages.Core.PathExplorer.OblRun
meta import StrataTest.Languages.Core.Tests.SymExecTestSupport
import StrataDDM.Integration.Lean.HashCommands

/-! # The path explorer's trees have the shape the obligation program relies on

`treeShapedB` decides the conditions of `Core.SymExec.TreeShaped` on a run's tree, comparing
expressions with `==`. Each test runs the explorer per path (`.never`) and merged (`.always`) and
checks the tree, so a change to the explorer that breaks the shape `Result.treeStmts` relies on
fails here. The programs have structured bodies, and one (`cfgPgm`) a CFG body.
-/

meta section

namespace SymExecTreeShapeTest

open Core Core.SymExec SymExecTestSupport

/-- `a` is a suffix of `b`, comparing entries with `eq`. -/
private def suffixB {α : Type} (eq : α → α → Bool) (a b : List α) : Bool :=
  a.length ≤ b.length && (a.zip (b.drop (b.length - a.length))).all fun (x, y) => eq x y

/-- The two definitions are equal, symbol, value and counter alike. -/
private def defEq (a b : Def) : Bool := a.sym == b.sym && a.value == b.value && a.idx == b.idx

/-- `SnapExt a b`, decided. -/
private def snapExtB (a b : Snap) : Bool :=
  suffixB (fun x y => x.1 == y.1 && x.2 == y.2) a.1 b.1 && suffixB defEq a.2 b.2

/-- Each point of the list extends the one before. -/
private def chainB (pts : List Snap) : Bool :=
  (pts.zip pts.tail).all fun (a, b) => snapExtB a b

/-- The conditions of `TreeShaped nodes`, decided. -/
private def treeShapedB (nodes : Array Node) : Bool :=
  (List.range nodes.size).all fun i =>
    match nodes[i]? with
    | none => true
    | some n =>
      chainB (n.startSnap :: n.obls.toList.map Obl.snap) &&
      (match n.parent with
       | some p => p < i && (match nodes[p]? with
         | some np => snapExtB np.lastSnap n.startSnap
         | none => false)
       | none => i == 0 || nodes.any (·.cont == some i)) &&
      (match n.cont with
       | some c => i < c && (match nodes[c]? with
         | some nc => nc.parent.isNone && snapExtB n.lastSnap nc.startSnap
         | none => false)
       | none => true)

/-- The names the definitions of `r`'s tree and unreached checks define. -/
private def defNames (r : Result) : List CoreIdent :=
  (r.nodes.toList.flatMap fun n => n.startDefs ++ n.obls.toList.flatMap (·.defs)) ++
    r.unreached.flatMap (·.defs) |>.filterMap Def.symName?

/-- The names in `D` among the free variables of `e`. -/
private def namesIn (D : List CoreIdent) (e : Expression.Expr) : List CoreIdent :=
  (Lambda.LExpr.freeVars e).filterMap fun (x, _) => if D.contains x then some x else none

/-- The conditions of `PtScoped D Y`, decided. -/
private def ptScopedB (D : List CoreIdent) (Y : Snap) : Bool :=
  let names := Y.2.filterMap Def.symName?
  Y.2.all (fun d => match d.symName? with | some x => D.contains x | none => false) &&
    names.length == names.eraseDups.length &&
    (List.range Y.2.length).all (fun i => match Y.2[i]? with
      | some d => (namesIn D d.value).all ((Y.2.drop (i + 1)).filterMap Def.symName?).contains
      | none => true) &&
    Y.1.all fun p => (namesIn D p.2.1).all names.contains

/-- The points of `r`'s tree are scoped for the names its definitions define, and each
    obligation's condition mentions those names only among its own definitions'. -/
private def scopedB (r : Result) : Bool :=
  let D := defNames r
  r.nodes.all fun n => ptScopedB D n.startSnap && n.obls.all fun o =>
    ptScopedB D o.snap && (namesIn D o.cond).all (o.defs.filterMap Def.symName?).contains

/-- The tree of `p` is shaped and scoped, per path and merged, and per path it has more than one
    node when `forks` is set (so the check sees a fork). -/
private def shaped (p : Option Procedure) (forks : Bool := true) : Bool :=
  match run p (pol := .never), run p (pol := .always) with
  | some r, some r' => treeShapedB r.nodes && treeShapedB r'.nodes && scopedB r && scopedB r' &&
      (!forks || r.nodes.size > 1)
  | _, _ => false

/-- The tree of `p` per path has definitions (so the scoping check sees some). -/
private def hasDefs (p : Option Procedure) : Bool :=
  match run p (pol := .never) with
  | some r => !(defNames r).isEmpty
  | none => false

/-- Straight-line code with an assumption after an assertion. -/
private def straightPgm := procOf <|
#strata
program Core;
procedure P(x : int, out r : int) {
  assert [a]: int.gt(int.add(x, 1), x);
  assume [h]: int.gt(x, 0);
  r := int.add(x, 1);
  assert [b]: int.gt(r, 1);
};
#end

/-- A fork with an obligation before it, in each branch, and after the join. -/
private def forkPgm := procOf <|
#strata
program Core;
procedure P(x : int, out r : int) {
  assert [pre]: int.ge(int.mul(x, x), 0);
  if (int.gt(x, 0)) { r := 1; assert [t]: int.gt(r, 0); } else { r := 2; assert [e]: int.gt(r, 1); }
  assume [h]: int.gt(r, 0);
  assert [a]: int.gt(r, 0);
};
#end

/-- Nested forks, with definitions from named values and assumptions inside the branches. -/
private def nestedPgm := procOf <|
#strata
program Core;
procedure P(x : int, y : int, out r : int) {
  var z : int := int.add(x, y);
  if (int.gt(x, 0)) {
    assume [hy]: int.gt(y, 0);
    if (int.gt(y, 5)) { r := z; } else { r := int.add(z, 1); }
    assert [inner]: int.gt(r, 0);
  } else {
    r := 0;
  }
  assert [outer]: int.ge(r, 0);
};
#end

/-- A precondition and a postcondition around a fork. -/
private def contractPgm := procOf <|
#strata
program Core;
procedure P(x : int, out r : int)
spec {
  requires [px]: int.ge(x, 0);
  ensures [pr]: int.ge(r, 0);
} {
  if (int.gt(x, 3)) { r := x; } else { r := int.sub(3, x); }
};
#end

/-- Large values named by definitions in both branches, read after the join and in
    assumptions. -/
private def namedPgm := procOf <|
#strata
program Core;
procedure P(x : int, out r : int) {
  r := int.add(int.add(int.add(x, x), int.add(x, x)), int.add(int.add(x, x), int.add(x, x)));
  if (int.gt(x, 0)) {
    r := int.add(int.add(int.add(r, r), int.add(r, r)), int.add(int.add(r, r), int.add(r, r)));
    assert [inThen]: int.ge(r, r);
  } else {
    r := int.add(int.add(int.add(r, x), int.add(r, x)), int.add(int.add(r, x), int.add(r, x)));
  }
  r := int.add(int.add(int.add(r, r), int.add(r, r)), int.add(int.add(r, r), int.add(r, r)));
  assume [big]: int.gt(r, 0);
  assert [after]: int.gt(r, 0);
};
#end
/-- A CFG body with a conditional jump, a nondeterministic jump, a free postcondition and a large
    value named by a definition in one block. -/
private def cfgPgm := procOf <|
#strata
program Core;
procedure P(x : int, out r : int)
spec {
  requires [px]: int.ge(x, 0);
  ensures [pr]: int.ge(r, 0);
  free ensures [fr]: int.ge(r, x);
}
cfg entry {
  entry: { branch (int.gt(x, 3)) goto a else goto b; }
  a: { r := x; goto c, d; }
  b: { r := int.sub(3, x); assert [bp]: int.ge(r, 0); return; }
  c: { assert [cr]: int.gt(r, 3); return; }
  d: {
    r := int.add(int.add(int.add(r, r), int.add(r, r)), int.add(int.add(r, r), int.add(r, r)));
    return;
  }
};
#end
#guard shaped (forks := false) straightPgm
#guard shaped forkPgm
#guard shaped nestedPgm
#guard shaped contractPgm
#guard shaped namedPgm
#guard hasDefs namedPgm
#guard shaped cfgPgm
#guard hasDefs cfgPgm

-- The per-path tree of `namedPgm` has ten definitions (each path's own, with repeats across
-- paths), of five symbols.
#guard (run namedPgm (pol := .never)).map (fun r =>
  ((defNames r).length, ((defNames r).map (·.name)).eraseDups.length)) == some (10, 5)

-- The tree program of `forkPgm`, per path: the check before the fork, then an `if *` with each
-- branch's path-condition entry and checks.
/--
info: {
  assert [pre]: int.ge(int.mul($__symx_0, $__symx_0), 0);
  if * {
    assume [|<label_ite_cond_true: int.gt($__symx_0, 0)>|]: int.gt($__symx_0, 0);
    assert [t]: true;
    assert [a]: true;
  }
  else {
    assume [|<label_ite_cond_false: !(int.gt($__symx_0, 0))>|]: if int.gt($__symx_0, 0) then false else true;
    assert [e]: true;
    assert [a]: true;
  }
}
-/
#guard_msgs in
#eval IO.println <|
  ((run forkPgm (pol := .never)).map fun r => toString (Std.format r.treeStmts)).getD "none"

/-- The number of nodes of the per-path tree of `p`. -/
private def nodesNever (p : Option Procedure) : Option Nat :=
  (run p (pol := .never)).map (·.nodes.size)

/-- Whether some node of the merged tree of `p` has a merged continuation. -/
private def hasCont (p : Option Procedure) : Option Bool :=
  (run p (pol := .always)).map fun r => r.nodes.any (·.cont.isSome)

-- The per-path trees have the node counts these programs fork to.
#guard nodesNever straightPgm == some 1
#guard nodesNever forkPgm == some 3
#guard nodesNever nestedPgm == some 5
#guard nodesNever contractPgm == some 3
#guard nodesNever namedPgm == some 3

-- The tree program of `cfgPgm`, per path: the precondition and the conditional jump's
-- path-condition entry in each branch, an `if *` for the nondeterministic jump, the definition
-- of block `d`'s value, and the checked postcondition at the end of each path. The free
-- postcondition is `assume true` in the explorer's CFG and adds nothing to the tree.
/--
info: {
  if * {
    assume [px]: int.ge($__symx_0, 0);
    assume [|<label_ite_cond_true: int.gt($__symx_0, 3)>|]: int.gt($__symx_0, 3);
    if * {
      assume [|<label_ite_cond_true: $__sym2>|]: $__sym2;
      assert [cr]: int.gt($__symx_0, 3);
      assert [pr]: int.ge($__symx_0, 0);
    }
    else {
      assume [|<label_ite_cond_false: !($__sym2)>|]: if $__sym2 then false else true;
      var $__symr_3 : int := int.add(int.add(int.add($__symx_0, $__symx_0), int.add($__symx_0, $__symx_0)), int.add(int.add($__symx_0, $__symx_0), int.add($__symx_0, $__symx_0)));
      assert [pr]: int.ge($__symr_3, 0);
    }
  }
  else {
    assume [px]: int.ge($__symx_0, 0);
    assume [|<label_ite_cond_false: !(int.gt($__symx_0, 3))>|]: if int.gt($__symx_0, 3) then false else true;
    assert [bp]: int.ge(int.sub(3, $__symx_0), 0);
    assert [pr]: int.ge(int.sub(3, $__symx_0), 0);
  }
}
-/
#guard_msgs in
#eval IO.println <|
  ((run cfgPgm (pol := .never)).map fun r => toString (Std.format r.treeStmts)).getD "none"

-- The run of `cfgPgm` is complete, has five nodes per path and seven merged, and defines one
-- symbol.
#guard (run cfgPgm (pol := .never)).map (·.completeness matches .complete) == some true
#guard nodesNever cfgPgm == some 5
#guard (run cfgPgm (pol := .always)).map (·.nodes.size) == some 7
#guard (run cfgPgm (pol := .never)).map (fun r => (defNames r).map (·.name)) ==
  some ["$__symr_3"]

/-- The number of nodes of the merged tree of `p`. -/
private def nodesAlways (p : Option Procedure) : Option Nat :=
  (run p (pol := .always)).map (·.nodes.size)

-- The merged trees have the node counts their forks and joins give.
/-- info: [some 1, some 4, some 7, some 4, some 4] -/
#guard_msgs in
#eval [straightPgm, forkPgm, nestedPgm, contractPgm, namedPgm].map nodesAlways

-- The merged trees of the programs with a join have a merged continuation, so the shape check
-- sees one.
#guard hasCont forkPgm == some true
#guard hasCont nestedPgm == some true
#guard hasCont contractPgm == some true
#guard hasCont namedPgm == some true

-- The check rejects a node whose second obligation drops an entry of the first's path condition,
-- and accepts the two in the other order.
/-- An assertion of `true` under the path condition `pc`. -/
private def oblWith (pc : List PCEntry) : Obl :=
  { kind := .assert, label := "a", pc, cond := Core.true, md := #[] }
/-- A path-condition entry. -/
private def h : PCEntry := ("h", Core.true, #[])
/-- A node whose second obligation drops the first's path-condition entry. -/
private def dropsEntry : Array Node :=
  #[{ parent := none, cond := none, obls := #[oblWith [h], oblWith []] }]
/-- A node whose second obligation adds an entry to the first's path condition. -/
private def addsEntry : Array Node :=
  #[{ parent := none, cond := none, obls := #[oblWith [], oblWith [h]] }]
#guard !treeShapedB dropsEntry
#guard treeShapedB addsEntry
-- It rejects a child whose start drops an entry of its parent's last point.
/-- A child whose start drops an entry of its parent's last point. -/
private def childDrops : Array Node :=
  #[{ parent := none, cond := none, obls := #[oblWith [h]] }, { parent := some 0, cond := none }]
#guard !treeShapedB childDrops
-- It rejects a merged continuation that does not come after its node, and a second root that no
-- node continues to.
/-- A node whose merged continuation is itself. -/
private def contBack : Array Node := #[{ parent := none, cond := none, cont := some 0 }]
/-- Two roots, the second no node's merged continuation. -/
private def twoRoots : Array Node :=
  #[{ parent := none, cond := none }, { parent := none, cond := none }]
#guard !treeShapedB contBack
#guard !treeShapedB twoRoots

-- The scoping check rejects a path-condition entry that mentions a defined name its point does
-- not define, and accepts it once the point defines the name.
/-- The defined name `d`. -/
private def dVar : Expression.Expr :=
  .read (ExprSourceLoc.synthesized "test") ⟨"d", ()⟩ (some .int)
/-- A definition of `d`. -/
private def dDef : Def :=
  { sym := dVar, value := .intConst (ExprSourceLoc.synthesized "test") 1, idx := 0 }
#guard !ptScopedB [⟨"d", ()⟩] ([("h", dVar, #[])], [])
#guard ptScopedB [⟨"d", ()⟩] ([("h", dVar, #[])], [dDef])

end SymExecTreeShapeTest

end -- meta section
