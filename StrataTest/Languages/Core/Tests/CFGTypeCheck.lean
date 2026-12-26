/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core
meta import Strata.Languages.Core.DDMTransform.Translate
meta import Strata.Examples.EmbeddedData
meta import StrataDDM.Elab
meta import StrataDDM.BuiltinDialects.Init
import all Strata.DL.Imperative.CFGDominators
import all Strata.Languages.Core.ProcedureType
import StrataDDM.Integration.Lean.HashCommands
meta import StrataTest.Languages.Core.Tests.TestUtil

meta section

/-!
# `CFG.typeCheck` tests

A bare `#strata` block only runs DDM name resolution, not `CFG.typeCheck`, so
these drive the checker explicitly via `Core.typeCheck` on the translated
program.

## Negatives — each pins a well-formedness error `CFG.typeCheck`
(`ProcedureType.lean`) reports:

* duplicate block labels (`checkUniqueLabels`),
* an entry label with no matching block (`checkEntryExists`),
* a transfer to a label that does not exist, as a `goto` and as a `branch`'s
  false target (`checkTargetLabels`),
* a read of a local declared on non-dominating branches — rejected by the
  pre-loop `checkDomScoped` oracle guard, in two variants: the local declared
  on only one arm, and the local declared independently on both arms of a
  symmetric diamond,
* a branch condition that is not of type `bool` (the per-block `condGoto`
  guard check),
* the same local declared by two dominance-comparable blocks — rejected by the
  pre-loop `checkInitsIncomparable` guard (reachable blocks only),
* a local declared twice within one block — rejected by the pre-loop
  `checkBlockInitsNodup` guard,
* a branch guard resolved like a structured guard: an undeclared free variable is rejected, so
  a quantifier binder cannot capture it,
* a block-level declaration on a block that lies on a cycle, through a self-loop
  or through two blocks, including the hidden declaration of a nondeterministic
  `goto` — rejected by the pre-loop `checkNoLoopInits` guard (a loop-carried
  `init` would be re-initialized on re-entry),
* two declarers of the same local where one can reach the other, by one edge or
  two, three declarers where one is reachable from the other two, and three
  declarers that all reach a fourth — rejected by the pre-loop
  `checkInitsNotReachable` guard,
* a read after three chained diamonds of a local declared on one arm of the
  first — rejected by `checkDomScoped`,
* a CFG-local that shadows a formal — rejected by `checkInitsNotHeader`,
* a local declared at different types in two blocks, in either block order or
  with one block unreachable — rejected by `checkInitTypesAgree`,
* a local of a written type variable used at conflicting types in two reachable
  blocks — rejected by unification in the per-block loop,
* a procedure type parameter that a CFG body would refine — rejected because
  type parameters are rigid, and
* an unreachable block reading a local declared in another unreachable block —
  rejected by the per-block check.

## Positives — each drives `CFG.typeCheck` to an `.ok` result and pins the
annotated program it returns:

* a well-formed dominance-scoped CFG, covering the success path the guards gate
  (the per-block scope frame seeded from strict dominators, the per-block loop,
  the `condGoto` bool check, and annotated-block re-emission),
* order-independence: a dominator's local is in scope at its dominatee even when
  a dead-end sibling is listed between them in source order,
* a dead-code (unreachable) block re-declaring a reachable local is accepted —
  unreachable blocks are excluded from the incomparability check,
* a dominator's alias-typed local (`type MyInt := int`) is in scope at its
  dominatee — the seeded type is resolved the same way the declaring `init`
  stores it,
* locals are inherited across several dominator-tree levels, through a block
  that declares nothing and a merge whose immediate dominator is not one of its
  predecessors,
* a written type variable used at a conflicting type only in an unreachable block
  is accepted,
* a local declared as an alias on one arm and as its underlying type on the
  other is accepted,
* a loop with two back edges is accepted,
* three declarers of one local, none reachable from another, are accepted, and
* a branch on a local of a written type variable that another block uses at
  `bool` is accepted in either block order.

## Unreachable-block notes

When the reported error is the rejection of a use, in a block not reachable from the entry, of
locals that only other blocks declare, the error ends with one note per local the failing
check rejects, naming the block, the local and its first declaring block:

* uses in a command, a branch guard and `loopInvariant` metadata, and in an unreachable cycle,
* no note for a block reachable only through a nondeterministic jump, or for one that uses only
  its own locals and the formals,
* no note when the reported error has another cause: a type error, an unknown label or a
  dominance violation in reachable code, an error in another unreachable block, an error
  earlier in the same block, an error from a declaration, or a call to an undeclared
  procedure or with the wrong number of arguments, and
* a note only for the variables the failing check rejects: an assignment's target before its
  right-hand side, a call's results before its arguments.

## Type annotations

The printed program shows no expression types, so some tests read the type
annotations of the annotated commands and branch conditions directly:

* a type variable solved by a later block resolves an earlier block's
  annotations,
* an unreachable block does not share fresh type variables with a later live
  block, and
* a branch condition in a block that declares locals reads the formals it names,
  and may name a local the same block declares.

## Shipped examples

`Examples/CFGSimple.core.st` and `Examples/CFGNondet.core.st` are type-checked
(pinning the annotated program) and passed to `Core.verify`. The default
`--vcgen symbolic` refuses CFG bodies, and `--vcgen usp` verifies them; the refusal
and the verdicts of each obligation are pinned.

## Differential

Two checks run on every test program in this file (not the shipped examples):
`computeDominators` against the set-dataflow reference
`computeDominatorsFullFuel`, and the cycle guard against a per-label search and
the reach-comparability, incomparability and dominance-scoping guards against
pairwise reference formulas.
-/

namespace Strata.CFGTypeCheck

open _root_.Strata.Core

private def translatePgm (p : StrataDDM.Program) : Core.Program :=
  (TransM.run Inhabited.default (translateProgram p)).fst

/-! ## Duplicate block label. -/

private def dupLabelPgm :=
#strata
program Core;

procedure P(out y : int)
cfg entry {
  entry: {
    y := 1;
    goto done;
  }
  done: {
    return;
  }
  done: {
    return;
  }
};
#end

/--
info: error: Procedure 'P': [P]: Duplicate block labels in CFG: [done]
-/
#guard_msgs in
#eval (Std.format (Core.typeCheck .default (translatePgm dupLabelPgm).stripMetaData))

/-! ## Entry label with no matching block. -/

private def missingEntryPgm :=
#strata
program Core;

procedure P(out y : int)
cfg start {
  entry: {
    y := 1;
    return;
  }
};
#end

/--
info: error: Procedure 'P': [P]: Entry label "start" not found in CFG blocks. Available labels: [entry]
-/
#guard_msgs in
#eval (Std.format (Core.typeCheck .default (translatePgm missingEntryPgm).stripMetaData))

/-! ## Transfer to a label that does not exist. -/

private def badGotoPgm :=
#strata
program Core;

procedure P(out y : int)
cfg entry {
  entry: {
    y := 1;
    goto nowhere;
  }
};
#end

/--
info: error: Procedure 'P': [P]: Block "entry" branches to unknown label "nowhere". Available labels: [entry]
-/
#guard_msgs in
#eval (Std.format (Core.typeCheck .default (translatePgm badGotoPgm).stripMetaData))

/-! ## A `branch` whose false target does not exist. -/

private def badElsePgm :=
#strata
program Core;

procedure P(c : bool, out y : int)
cfg entry {
  entry: {
    y := 1;
    branch (c) goto entry else goto nowhere;
  }
};
#end

/--
info: error: Procedure 'P': [P]: Block "entry" branches to unknown label "nowhere". Available labels: [entry]
-/
#guard_msgs in
#eval (Std.format (Core.typeCheck .default (translatePgm badElsePgm).stripMetaData))

/-! ## Read of a local declared only on a non-dominating branch.

`entry` branches to `a` or `b`; only `a` declares `x`. `c` is reached from both,
so `a` does not dominate `c`, and `x` is out of scope at `c`. The read is placed
in `c`'s transfer guard so the diagnostic is not tied to a source byte range. -/

private def nonDomUsePgm :=
#strata
program Core;

procedure P(cond : bool, out y : int)
cfg entry {
  entry: {
    branch (cond) goto a else goto b;
  }
  a: {
    var x : int;
    x := 1;
    goto c;
  }
  b: {
    goto c;
  }
  c: {
    branch (x == 0) goto d else goto d;
  }
  d: {
    y := 1;
    return;
  }
};
#end

/--
info: error: Procedure 'P': [P]: a CFG-local is read or assigned on a path where its declaration does not dominate.
-/
#guard_msgs in
#eval (Std.format (Core.typeCheck .default (translatePgm nonDomUsePgm).stripMetaData))

/-! ## Read of a local declared independently on both arms of a symmetric diamond.

`entry` branches to `a` or `b`; **both** arms declare their own `x`, and `c` is
reached from both. Neither arm dominates `c`, so the read is rejected exactly as
in the single-arm case. -/

private def symDiamondPgm :=
#strata
program Core;

procedure P(cond : bool, out y : int)
cfg entry {
  entry: {
    branch (cond) goto a else goto b;
  }
  a: {
    var x : int;
    x := 1;
    goto c;
  }
  b: {
    var x : int;
    x := 2;
    goto c;
  }
  c: {
    branch (x == 0) goto d else goto d;
  }
  d: {
    y := 1;
    return;
  }
};
#end

/--
info: error: Procedure 'P': [P]: a CFG-local is read or assigned on a path where its declaration does not dominate.
-/
#guard_msgs in
#eval (Std.format (Core.typeCheck .default (translatePgm symDiamondPgm).stripMetaData))

/-! ## Branch condition that is not of type bool.

`CFG.typeCheck` resolves each `condGoto` guard and requires it to have type
`bool`; an `int`-typed guard is rejected. -/

private def nonBoolGuardPgm :=
#strata
program Core;

procedure P(x : int, out y : int)
cfg entry {
  entry: {
    branch (x) goto a else goto a;
  }
  a: {
    y := 1;
    return;
  }
};
#end

/--
info: error: Procedure 'P': [P]: Branch condition in block "entry" is not of type bool, got int
-/
#guard_msgs in
#eval (Std.format (Core.typeCheck .default (translatePgm nonBoolGuardPgm).stripMetaData))

/-! ## Expression-valued block metadata is type-checked.

Each `@[key = (e)]` on a block is resolved in the scope at the start of the
block, the formals plus the locals of its strict dominators, at any type (a
`loopInvariant` must be boolean). An ill-typed one is rejected even though nothing
consumes it. -/

private def illTypedBlockMdPgm :=
#strata
program Core;

procedure P(n : int, out y : int)
cfg entry {
  @[note = (int.add(y, true))]
  entry: {
    y := n;
    return;
  }
};
#end

/--
info: error: Procedure 'P': [P]: in metadata `note` of block "entry": Impossible to unify (arrow int int) with (arrow bool _).
First mismatch: int with bool.
-/
#guard_msgs in
#eval (Std.format (Core.typeCheck .default (translatePgm illTypedBlockMdPgm).stripMetaData))

/-! The translator scopes block annotations left to right, but the type checker
scopes them by dominance, as it does commands: `k` is declared in `left`, which
is earlier in the text but does not dominate `join`. -/

private def nonDomBlockMdPgm :=
#strata
program Core;

procedure P(n : int, out y : int)
cfg entry {
  entry: {
    branch (int.lt(n, 0)) goto left else goto right;
  }
  left: {
    var k : int := 1;
    goto join;
  }
  right: {
    goto join;
  }
  @[note = (int.le(k, n))]
  join: {
    y := n;
    return;
  }
};
#end

/--
info: error: Procedure 'P': [P]: in metadata `note` of block "join": No free variables are allowed here!
Free Variables: [k]
-/
#guard_msgs in
#eval (Std.format (Core.typeCheck .default (translatePgm nonDomBlockMdPgm).stripMetaData))

/-! A dominator's local is in scope, and any type is accepted: `size` is `int`-valued. -/

private def wellTypedBlockMdPgm :=
#strata
program Core;

procedure P(n : int, out y : int)
cfg entry {
  entry: {
    var k : int := 1;
    goto mid;
  }
  @[loopInvariant = (int.le(k, n)), size = (int.add(k, n)), note = "x"]
  mid: {
    y := k;
    branch (int.lt(k, n)) goto mid else goto done;
  }
  done: {
    return;
  }
};
#end

/--
info: [Strata.Core] Type checking succeeded.

---
info: ok: program Core;

procedure P (n : int, out y : int)
cfg entry {
  entry: {
    var k : int := 1;
    goto mid;
  }
  @[loopInvariant = ((int.le(k, n)))] mid: {
    y := k;
    branch (int.lt(k, n)) goto mid else goto done;
  }
  done: {
    return;
  }
};
-/
#guard_msgs in
#eval (Std.format (Core.typeCheck .default (translatePgm wellTypedBlockMdPgm).stripMetaData))

/-! ## Same local declared by two dominance-comparable blocks.

`a` dominates `b` and both declare `x`. The order-independent
`checkInitsIncomparable` guard runs before the per-block loop, so this
CFG-level message surfaces regardless of source block order (here `a` is listed
after `b`), rather than the low-level "already in context" from the loop. -/

private def comparableDeclPgm :=
#strata
program Core;

procedure P(out y : int)
cfg entry {
  entry: {
    goto a;
  }
  b: {
    var x : int;
    x := 2;
    y := x;
    return;
  }
  a: {
    var x : int;
    x := 1;
    goto b;
  }
};
#end

/--
info: error: Procedure 'P': [P]: a CFG-local is declared in two dominance-comparable blocks.
-/
#guard_msgs in
#eval (Std.format (Core.typeCheck .default (translatePgm comparableDeclPgm).stripMetaData))

/-! ## Same local declared twice within one block.

A single block declares `x` twice. The `checkBlockInitsNodup` guard runs before
the per-block loop, so this CFG-level message surfaces ahead of the low-level
"already in context" error the loop would otherwise report. -/

private def dupInitInBlockPgm :=
#strata
program Core;

procedure P(out y : int)
cfg entry {
  entry: {
    var x : int;
    var x : int;
    y := x;
    return;
  }
};
#end

/--
info: error: Procedure 'P': [P]: a block declares the same local more than once.
-/
#guard_msgs in
#eval (Std.format (Core.typeCheck .default (translatePgm dupInitInBlockPgm).stripMetaData))

/-! ## A well-formed dominance-scoped CFG type-checks successfully.

`entry` declares `x`, then branches on the bool guard `a == b` (over the int
formals) to block `p` or `q`; both go to `done`. `entry` dominates every block,
so its `x` is seeded into the frame at the read in `p`, and the branch guard
type-checks as bool. The assertion pins the annotated program the checker
returns. -/

private def wellFormedCFGPgm :=
#strata
program Core;

procedure P(a : int, b : int, out y : int)
cfg entry {
  entry: {
    var x : int;
    x := 1;
    branch (a == b) goto p else goto q;
  }
  p: {
    y := x;
    goto done;
  }
  q: {
    y := 2;
    goto done;
  }
  done: {
    return;
  }
};
#end

/--
info: [Strata.Core] Type checking succeeded.

---
info: ok: program Core;

procedure P (a : int, b : int, out y : int)
cfg entry {
  entry: {
    var x : int;
    x := 1;
    branch (a == b) goto p else goto q;
  }
  p: {
    y := x;
    goto done;
  }
  q: {
    y := 2;
    goto done;
  }
  done: {
    return;
  }
};
-/
#guard_msgs in
#eval (Std.format (Core.typeCheck .default (translatePgm wellFormedCFGPgm).stripMetaData))

/-! ## A dominator's local is in scope at its dominatee regardless of sibling order.

`entry` branches to `a` or `b`; `a` declares `x` and goes to `c`; `b` is a
dead-end sibling; `c` is reached only through `a`, so `a` dominates `c` and `x`
is validly in scope at the read in `c`. The dead-end sibling `b` is listed
between `a` and `c` in source order, so this pins that acceptance does not depend
on where a sibling sits in the block list: a dominator's local is in scope at its
dominatee regardless. -/

private def siblingBetweenDeclAndUsePgm :=
#strata
program Core;

procedure P(cond : bool, out y : int)
cfg entry {
  entry: {
    branch (cond) goto a else goto b;
  }
  a: {
    var x : int;
    x := 1;
    goto c;
  }
  b: {
    y := 2;
    return;
  }
  c: {
    y := x;
    return;
  }
};
#end

/--
info: [Strata.Core] Type checking succeeded.

---
info: ok: program Core;

procedure P (cond : bool, out y : int)
cfg entry {
  entry: {
    branch (cond) goto a else goto b;
  }
  a: {
    var x : int;
    x := 1;
    goto c;
  }
  b: {
    y := 2;
    return;
  }
  c: {
    y := x;
    return;
  }
};
-/
#guard_msgs in
#eval (Std.format
  (Core.typeCheck .default (translatePgm siblingBetweenDeclAndUsePgm).stripMetaData))

/-! ## A dead-code block re-declaring a reachable local does not cause a rejection.

`entry` is reachable and declares `x`; `dead` has no predecessor (nothing jumps
to it) and independently declares its own `x`. Because `dead` is unreachable
from `entry`, it is excluded from the incomparability check, so its declaration
is not treated as dominance-comparable with `entry`'s. (A preds-less non-entry
block's dominator set is defined to be every label, which — without the reachability
filter — would make `entry` "dominate" `dead` and flag the pair as comparable.)
The program type-checks. -/

private def deadCodeRedeclarePgm :=
#strata
program Core;

procedure P(out y : int)
cfg entry {
  entry: {
    var x : int;
    x := 1;
    y := x;
    return;
  }
  dead: {
    var x : int;
    x := 2;
    return;
  }
};
#end

/--
info: [Strata.Core] Type checking succeeded.

---
info: ok: program Core;

procedure P (out y : int)
cfg entry {
  entry: {
    var x : int;
    x := 1;
    y := x;
    return;
  }
  dead: {
    var x : int;
    x := 2;
    return;
  }
};
-/
#guard_msgs in
#eval (Std.format (Core.typeCheck .default (translatePgm deadCodeRedeclarePgm).stripMetaData))

/-! ## A dominator's alias-typed local is in scope at its dominatee.

`entry` declares `x : MyInt` (a type alias for `int`) and goes to `b`, which
`entry` dominates; `b` assigns and reads `x`. The dominated block's scope frame
is seeded with the alias-resolved type the declaring `init` stored (via the same
`preprocess`/`postprocess` path `init` uses), so the `set`/read in `b` unify
against the resolved type rather than the raw alias. -/

private def aliasLocalPgm :=
#strata
program Core;

type MyInt := int;

procedure P(out y : int)
cfg entry {
  entry: {
    var x : MyInt;
    x := 1;
    goto b;
  }
  b: {
    x := 2;
    y := x;
    return;
  }
};
#end

/--
info: [Strata.Core] Type checking succeeded.

---
info: ok: program Core;

type MyInt := int;
procedure P (out y : int)
cfg entry {
  entry: {
    var x : int;
    x := 1;
    goto b;
  }
  b: {
    x := 2;
    y := x;
    return;
  }
};
-/
#guard_msgs in
#eval (Std.format (Core.typeCheck .default (translatePgm aliasLocalPgm).stripMetaData))

/-! ## Locals inherited across several dominator-tree levels.

`entry` declares `x` and branches to `a` (which declares its own `z`) or `b`;
both reach `c`, whose immediate dominator is `entry` although `entry` is not one
of its predecessors. `c` declares `w` and continues through `e`, which declares
nothing, to `d`. `d` reads `x` (declared two dominator-tree levels above `c`) and
`w`, so its scope must carry both through the non-declaring `e`. -/

private def deepDomScopePgm :=
#strata
program Core;

procedure P(p : int, q : int, out y : int)
cfg entry {
  entry: {
    var x : int;
    x := 1;
    branch (p == q) goto a else goto b;
  }
  a: {
    var z : int;
    z := x;
    goto c;
  }
  b: {
    goto c;
  }
  c: {
    var w : int;
    w := x;
    goto e;
  }
  e: {
    goto d;
  }
  d: {
    y := x;
    y := w;
    return;
  }
};
#end

/--
info: [Strata.Core] Type checking succeeded.

---
info: ok: program Core;

procedure P (p : int, q : int, out y : int)
cfg entry {
  entry: {
    var x : int;
    x := 1;
    branch (p == q) goto a else goto b;
  }
  a: {
    var z : int;
    z := x;
    goto c;
  }
  b: {
    goto c;
  }
  c: {
    var w : int;
    w := x;
    goto e;
  }
  e: {
    goto d;
  }
  d: {
    y := x;
    y := w;
    return;
  }
};
-/
#guard_msgs in
#eval (Std.format (Core.typeCheck .default (translatePgm deepDomScopePgm).stripMetaData))

/-! ## A block-level declaration on a cycle is rejected.

`loop` declares `x` and can reach itself (`entry -> loop -> loop`), so the
declaration would be re-initialized on re-entry — which the Imperative `init`
semantics cannot step. The pre-loop `checkNoLoopInits` guard rejects it with a
CFG-level message rather than certifying a body that gets stuck at runtime. -/

private def loopInitPgm :=
#strata
program Core;

procedure P(cond : bool, out y : int)
cfg entry {
  entry: {
    goto loop;
  }
  loop: {
    var x : int;
    x := 1;
    branch (cond) goto loop else goto done;
  }
  done: {
    y := 0;
    return;
  }
};
#end

/--
info: error: Procedure 'P': [P]: a CFG-local is declared in a block that lies on a cycle; a loop-carried declaration would be re-initialized on re-entry.
-/
#guard_msgs in
#eval (Std.format (Core.typeCheck .default (translatePgm loopInitPgm).stripMetaData))

/-! ## Two reach-comparable declarers of the same local are rejected.

`entry` branches to `d` or `e`; `d` declares `x` and falls through to `e`; `e`
also declares `x`. `d` and `e` are dominance-incomparable (both reachable via a
distinct entry edge), so `checkInitsIncomparable` alone would accept this. But
the path `entry -> d -> e` runs `d`'s `init x` and then `e`'s `init x` with `x`
already set, which the Imperative `init` semantics cannot step. The
`checkInitsNotReachable` guard rejects the pair because `e` is reachable from
`d`. -/

private def reachComparableInitPgm :=
#strata
program Core;

procedure P(cond : bool, out y : int)
cfg entry {
  entry: {
    branch (cond) goto d else goto e;
  }
  d: {
    var x : int;
    x := 1;
    goto e;
  }
  e: {
    var x : int;
    x := 2;
    y := x;
    return;
  }
};
#end

/--
info: error: Procedure 'P': [P]: a CFG-local is declared in two blocks where one is reachable from the other; a single path would re-initialize it.
-/
#guard_msgs in
#eval (Std.format (Core.typeCheck .default (translatePgm reachComparableInitPgm).stripMetaData))

/-! ## A declaration on a two-block cycle is rejected.

`a` declares `x` and jumps to `b`, which can jump back to `a`. Neither block has
a self-loop; `a` lies on a cycle only through `b`. -/

private def loopInitTwoBlockPgm :=
#strata
program Core;

procedure P(cond : bool, out y : int)
cfg entry {
  entry: {
    goto a;
  }
  a: {
    var x : int;
    x := 1;
    goto b;
  }
  b: {
    branch (cond) goto a else goto done;
  }
  done: {
    y := 0;
    return;
  }
};
#end

/--
info: error: Procedure 'P': [P]: a CFG-local is declared in a block that lies on a cycle; a loop-carried declaration would be re-initialized on re-entry.
-/
#guard_msgs in
#eval (Std.format (Core.typeCheck .default (translatePgm loopInitTwoBlockPgm).stripMetaData))

/-! ## Reach-comparable declarers two edges apart are rejected.

As `reachComparableInitPgm`, but `d` reaches `e` only through `m`. -/

private def reachComparableFarPgm :=
#strata
program Core;

procedure P(cond : bool, out y : int)
cfg entry {
  entry: {
    branch (cond) goto d else goto e;
  }
  d: {
    var x : int;
    x := 1;
    goto m;
  }
  m: {
    goto e;
  }
  e: {
    var x : int;
    x := 2;
    y := x;
    return;
  }
};
#end

/--
info: error: Procedure 'P': [P]: a CFG-local is declared in two blocks where one is reachable from the other; a single path would re-initialize it.
-/
#guard_msgs in
#eval (Std.format (Core.typeCheck .default (translatePgm reachComparableFarPgm).stripMetaData))

/-! ## A read after three chained diamonds of a local declared on one arm.

`b0` declares `x` on one arm of the first diamond; `a3`, after two more diamonds,
reads it. `b0` does not dominate `a3`, so the read is rejected. -/

private def chainedDiamondPgm :=
#strata
program Core;

procedure P(c : bool, out y : int)
cfg a0 {
  a0: {
    branch (c) goto b0 else goto c0;
  }
  b0: {
    var x : int;
    x := 1;
    goto a1;
  }
  c0: {
    goto a1;
  }
  a1: {
    branch (c) goto b1 else goto c1;
  }
  b1: {
    goto a2;
  }
  c1: {
    goto a2;
  }
  a2: {
    branch (c) goto b2 else goto c2;
  }
  b2: {
    goto a3;
  }
  c2: {
    goto a3;
  }
  a3: {
    y := x;
    return;
  }
};
#end

/--
info: error: Procedure 'P': [P]: a CFG-local is read or assigned on a path where its declaration does not dominate.
-/
#guard_msgs in
#eval (Std.format (Core.typeCheck .default (translatePgm chainedDiamondPgm).stripMetaData))

/-! ## A loop with two back edges type-checks.

`h` is the loop header; `b1` jumps back to it directly and `b2` either jumps
back or exits. The annotated program keeps the entry and every block, in source
order. -/

private def multiBackEdgePgm :=
#strata
program Core;

procedure P(c : bool, out y : int)
cfg entry {
  entry: {
    y := 0;
    goto h;
  }
  h: {
    branch (c) goto b1 else goto b2;
  }
  b1: {
    y := 1;
    goto h;
  }
  b2: {
    branch (c) goto h else goto done;
  }
  done: {
    return;
  }
};
#end

/--
info: [Strata.Core] Type checking succeeded.

---
info: ok: program Core;

procedure P (c : bool, out y : int)
cfg entry {
  entry: {
    y := 0;
    goto h;
  }
  h: {
    branch (c) goto b1 else goto b2;
  }
  b1: {
    y := 1;
    goto h;
  }
  b2: {
    branch (c) goto h else goto done;
  }
  done: {
    return;
  }
};
-/
#guard_msgs in
#eval (Std.format (Core.typeCheck .default (translatePgm multiBackEdgePgm).stripMetaData))

/-! ## A local declared at different types in two blocks is rejected, in either block order.

`a` declares `x : int` and jumps to `c`; `b` declares `x : bool` and returns; `c`
reads `x`. Only `a` dominates `c`, but translation types the read from whichever
declaration of `x` comes last before `c` in the source, so acceptance would
depend on where `b` is listed. `checkInitTypesAgree` rejects both orders with the
same message. -/

private def typeConflictBeforeUsePgm :=
#strata
program Core;

procedure P(cond : bool, out y : int)
cfg entry {
  entry: {
    branch (cond) goto a else goto b;
  }
  a: {
    var x : int;
    x := 1;
    goto c;
  }
  b: {
    var x : bool;
    x := true;
    return;
  }
  c: {
    y := x;
    return;
  }
};
#end

/--
info: error: Procedure 'P': [P]: CFG-local `x` is declared at different types in different blocks.
-/
#guard_msgs in
#eval (Std.format (Core.typeCheck .default (translatePgm typeConflictBeforeUsePgm).stripMetaData))

private def typeConflictAfterUsePgm :=
#strata
program Core;

procedure P(cond : bool, out y : int)
cfg entry {
  entry: {
    branch (cond) goto a else goto b;
  }
  a: {
    var x : int;
    x := 1;
    goto c;
  }
  c: {
    y := x;
    return;
  }
  b: {
    var x : bool;
    x := true;
    return;
  }
};
#end

/--
info: error: Procedure 'P': [P]: CFG-local `x` is declared at different types in different blocks.
-/
#guard_msgs in
#eval (Std.format (Core.typeCheck .default (translatePgm typeConflictAfterUsePgm).stripMetaData))

/-! ## An unreachable block declaring a local at another type is rejected too.

`entry` declares `x : int` and jumps to `use`, which reads `x`; `dead` has no
incoming edge and declares `x : bool`. Listed between the two, `dead` is the
declaration translation would type the read from, so the check also covers
unreachable declarers. -/

private def typeConflictDeadPgm :=
#strata
program Core;

procedure P(out y : int)
cfg entry {
  entry: {
    var x : int;
    x := 1;
    goto use;
  }
  dead: {
    var x : bool;
    x := true;
    return;
  }
  use: {
    y := x;
    return;
  }
};
#end

/--
info: error: Procedure 'P': [P]: CFG-local `x` is declared at different types in different blocks.
-/
#guard_msgs in
#eval (Std.format (Core.typeCheck .default (translatePgm typeConflictDeadPgm).stripMetaData))

/-! ## A local declared as an alias and as its underlying type is accepted.

`a` declares `x : MyInt` and `b` declares `x : int`, where `type MyInt := int`.
`checkInitTypesAgree` compares the types after aliases are resolved, so the two
declarations agree and the program type-checks. -/

private def aliasAgreePgm :=
#strata
program Core;

type MyInt := int;

procedure P(cond : bool, out y : int)
cfg entry {
  entry: {
    branch (cond) goto a else goto b;
  }
  a: {
    var x : MyInt;
    x := 1;
    y := x;
    return;
  }
  b: {
    var x : int;
    x := 2;
    y := x;
    return;
  }
};
#end

/--
info: [Strata.Core] Type checking succeeded.

---
info: ok: program Core;

type MyInt := int;
procedure P (cond : bool, out y : int)
cfg entry {
  entry: {
    branch (cond) goto a else goto b;
  }
  a: {
    var x : int;
    x := 1;
    y := x;
    return;
  }
  b: {
    var x : int;
    x := 2;
    y := x;
    return;
  }
};
-/
#guard_msgs in
#eval (Std.format (Core.typeCheck .default (translatePgm aliasAgreePgm).stripMetaData))

/-! ## A CFG-local that shadows a formal is rejected.

`entry` declares `var x`, but `x` is already a procedure formal. The structured
path rejects the same shadowing with "already in context"; `checkInitsNotHeader`
gives the CFG-level message. -/

private def shadowFormalPgm :=
#strata
program Core;

procedure P(x : int, out y : int)
cfg entry {
  entry: {
    var x : int;
    x := 5;
    y := x;
    return;
  }
};
#end

/--
info: error: Procedure 'P': [P]: a CFG-local shadows a procedure formal, output, or `old` binding.
-/
#guard_msgs in
#eval (Std.format (Core.typeCheck .default (translatePgm shadowFormalPgm).stripMetaData))

/-- The variable `x`, unannotated. -/
private def xVar : Core.Expression.Expr := Lambda.LExpr.read Core.coreLoc "x" none

/-- A procedure `P` with no type parameters, the inputs `inputs`, the outputs `outputs`, and the
    CFG body `blocks` entered at `entry`. -/
private def cfgProgram (outputs : @Lambda.LMonoTySignature Unit)
    (blocks : List (String × Imperative.BasicBlock String Core.Command Core.Expression))
    (inputs : @Lambda.LMonoTySignature Unit := []) :
    Core.Program :=
  { decls := [.proc
      { header := { name := "P", typeArgs := [], inputs, outputs },
        spec := { preconditions := [], postconditions := [] },
        body := .cfg { entry := "entry", blocks } false } .empty] }

/-! ## Conflicting uses of one type variable across blocks are rejected.

`P<a>` takes `x : a` and assigns `x` to the `int` output `y`. The type
parameter `a` is rigid in the body, so the first use already rejects the
procedure. -/

private def polyConflictPgm :=
#strata
program Core;

procedure P<a>(x : a, out y : int, out b : bool)
cfg entry {
  entry: {
    y := x;
    goto n;
  }
  n: {
    b := x;
    return;
  }
};
#end

/-- The format carries a volatile `(lo-hi)` byte-range prefix; drop it and pin
the message, so a rejection for any other reason fails the test. Only the leading
`(lo-hi) ` segment is dropped: every later `) `-separated segment is rejoined, so a
message that itself contains `) ` is preserved in full. -/
private def errorTail (s : String) : String :=
  match s.splitOn ") " with
  | _ :: rest@(_ :: _) => ") ".intercalate rest
  | _ => s

/--
info: "Procedure 'P': Rigid type variable 'a' was refined to 'int'"
-/
#guard_msgs in
#eval errorTail
  (Std.format (Core.typeCheck .default (translatePgm polyConflictPgm).stripMetaData)).pretty

/-- `entry` declares `x` at the written type variable `b` and assigns it to the `int` output
    `y`; the reachable block `n` assigns it to the `bool` output `z`. The type substitution is
    threaded from one block to the next, so the two uses solve `b` to both `int` and `bool` and
    the body is rejected. -/
private def polyConflictAst : Core.Program :=
  cfgProgram [("y", .int), ("z", .bool)]
    [("entry", { cmds := [.cmd (.init "x" (.forAll [] (.ftvar "b")) .nondet .empty),
                          .cmd (.set "y" (.det xVar) .empty)],
                 transfer := .jump "n" }),
     ("n", { cmds := [.cmd (.set "z" (.det xVar) .empty)], transfer := .finish .empty })]

/--
info: "error: Procedure 'P': Impossible to unify bool with int."
-/
#guard_msgs in
#eval errorTail (Std.format (Core.typeCheck .default polyConflictAst)).pretty

/-! ## Unification across blocks, with and without an unreachable block

With the formal `x : a` of `P<a>`, the reachable `int` use in `entry` refines the
rigid `a` and is rejected whatever the unreachable block does. An unreachable block
cannot read another block's locals, so below each block declares its own local at the
same written type variable; an unreachable block does not poison unification. -/

private def deadPolyConflictPgm :=
#strata
program Core;

procedure P<a>(x : a, out y : int, out b : bool)
cfg entry {
  entry: {
    y := x;
    return;
  }
  dead: {
    b := x;
    return;
  }
};
#end

/--
info: "Procedure 'P': Rigid type variable 'a' was refined to 'int'"
-/
#guard_msgs in
#eval errorTail
  (Std.format (Core.typeCheck .default (translatePgm deadPolyConflictPgm).stripMetaData)).pretty

/-- `entry` declares `x` at the written type variable `b` and assigns it to the `int` output
    `y`, then goes to `next`; `dead` declares `w` at `b` and assigns it to the `bool` output
    `z`. `dead` is unreachable when `next` is `exit` and reachable when it is `dead`. Unreachable,
    its solution of `b` stays out of the carried substitution, so the body is accepted with
    `w : bool`; reachable, the two solutions conflict. -/
private def sharedVarAst (next : String) : Core.Program :=
  cfgProgram [("y", .int), ("z", .bool)]
    [("entry", { cmds := [.cmd (.init "x" (.forAll [] (.ftvar "b")) .nondet .empty),
                          .cmd (.set "y" (.det xVar) .empty)],
                 transfer := .jump next }),
     ("dead", { cmds := [.cmd (.init "w" (.forAll [] (.ftvar "b")) .nondet .empty),
                         .cmd (.set "z" (.det (.read Core.coreLoc "w" none)) .empty)],
                transfer := .finish .empty }),
     ("exit", { cmds := [], transfer := .finish .empty })]

/--
info: [Strata.Core] Type checking succeeded.

---
info: ok: program Core;

procedure P (out y : int, out z : bool)
cfg entry {
  entry: {
    var x : int;
    y := x;
    goto |exit|;
  }
  dead: {
    var w : bool;
    z := w;
    return;
  }
  |exit|: {
    return;
  }
};
-/
#guard_msgs in
#eval Std.format (Core.typeCheck .default (sharedVarAst "exit"))

/--
info: "error: Procedure 'P': Impossible to unify bool with int."
-/
#guard_msgs in
#eval errorTail (Std.format (Core.typeCheck .default (sharedVarAst "dead"))).pretty

/-! ## A branch condition whose type is not yet known.

With `c : a` a formal of `P<a>`, the rigid `a` is rejected in either block order: with
`entry` listed first, its guard check finds that `c` is not of type `bool`; with `t`
listed first, its use of `c` at `bool` would refine `a`. With `c` a local of a written
type variable `b` instead, the body is accepted in both orders: with `entry` listed
first, its guard check unifies `b` with `bool`; with `t` listed first, its use solves `b`
to `bool` before the guard is checked. -/

private def guardSolvedLaterPgm :=
#strata
program Core;

procedure P<a>(c : a, out y : int)
cfg entry {
  entry: {
    branch (c) goto t else goto t;
  }
  t: {
    assume (c == true);
    y := 0;
    return;
  }
};
#end

/--
info: error: Procedure 'P': [P]: Branch condition in block "entry" is not of type bool, got a
-/
#guard_msgs in
#eval (Std.format (Core.typeCheck .default (translatePgm guardSolvedLaterPgm).stripMetaData))

private def guardSolvedEarlierPgm :=
#strata
program Core;

procedure P<a>(c : a, out y : int)
cfg entry {
  t: {
    assume (c == true);
    y := 0;
    return;
  }
  entry: {
    branch (c) goto t else goto t;
  }
};
#end

/--
info: "Procedure 'P': Rigid type variable 'a' was refined to 'bool'"
-/
#guard_msgs in
#eval errorTail
  (Std.format (Core.typeCheck .default (translatePgm guardSolvedEarlierPgm).stripMetaData)).pretty

/-- The local `c`, unannotated. -/
private def cVar : Core.Expression.Expr := Lambda.LExpr.read Core.coreLoc "c" none

/-- `entry` declares `c` at the written type variable `b` and branches on it; the guard check
    unifies `b` with `bool`. -/
private def guardEntryBlock : String × Imperative.BasicBlock String Core.Command Core.Expression :=
  ("entry", { cmds := [.cmd (.init "c" (.forAll [] (.ftvar "b")) .nondet .empty)],
              transfer := .condGoto cVar "t" "t" .empty })

/-- The block `t`: assume `c == true`, then set `y`. -/
private def guardUseBlock : String × Imperative.BasicBlock String Core.Command Core.Expression :=
  ("t", { cmds := [.cmd (.assume "c_true" (.eq Core.coreLoc cVar (.boolConst Core.coreLoc true))
                         .empty),
                   .cmd (.set "y" (.det (.intConst Core.coreLoc 0)) .empty)],
          transfer := .finish .empty })

/--
info: [Strata.Core] Type checking succeeded.

---
info: ok: program Core;

procedure P (out y : int)
cfg entry {
  entry: {
    var c : bool;
    branch (c) goto t else goto t;
  }
  t: {
    assume [c_true]: c == true;
    y := 0;
    return;
  }
};
-/
#guard_msgs in
#eval Std.format
  (Core.typeCheck .default (cfgProgram [("y", .int)] [guardEntryBlock, guardUseBlock]))

/--
info: [Strata.Core] Type checking succeeded.

---
info: ok: program Core;

procedure P (out y : int)
cfg entry {
  t: {
    assume [c_true]: c == true;
    y := 0;
    return;
  }
  entry: {
    var c : bool;
    branch (c) goto t else goto t;
  }
};
-/
#guard_msgs in
#eval Std.format
  (Core.typeCheck .default (cfgProgram [("y", .int)] [guardUseBlock, guardEntryBlock]))

/-! ## A nondeterministic `goto` on a cycle is accepted.

`goto h, done` is a nondeterministic jump (`nondetGoto`), which declares nothing, so `h`
jumping back to itself puts no declaration on a cycle and `checkNoLoopInits` accepts the
body. -/

private def nondetLoopPgm :=
#strata
program Core;

procedure P(out y : int)
cfg entry {
  entry: {
    y := 0;
    goto h;
  }
  h: {
    goto h, done;
  }
  done: {
    return;
  }
};
#end

/--
info: [Strata.Core] Type checking succeeded.

---
info: ok: program Core;

procedure P (out y : int)
cfg entry {
  entry: {
    y := 0;
    goto h;
  }
  h: {
    goto h, done;
  }
  done: {
    return;
  }
};
-/
#guard_msgs in
#eval (Std.format (Core.typeCheck .default (translatePgm nondetLoopPgm).stripMetaData))

/-! ## An unreachable block cannot read a local declared in another one.

`d1` and `d2` are both unreachable. `d2` reads `x`, which `d1` declares, but an
unreachable block is checked against the base environment alone, so the read is
rejected. -/

private def deadReadsDeadPgm :=
#strata
program Core;

procedure P(out y : int)
cfg entry {
  entry: {
    y := 0;
    return;
  }
  d1: {
    var x : int;
    x := 1;
    goto d2;
  }
  d2: {
    y := x;
    return;
  }
};
#end

/--
info: "Procedure 'P': [y := (x : int)] No free variables are allowed here!\nFree Variables: [x]\nnote: block \"d2\" is not reachable from the entry block \"entry\", so it cannot use \"x\", a local declared in block \"d1\"."
-/
#guard_msgs in
#eval errorTail
  (Std.format (Core.typeCheck .default (translatePgm deadReadsDeadPgm).stripMetaData)).pretty

/-! ## The rejection of a local used in an unreachable block says why.

When the check of a CFG body fails on a use of locals that only other blocks declare, in a
block not reachable from the entry, a note follows the error for each such local at that use:
such a block is checked without the locals of any other block. Here `dead` reads `x`, which
`entry` declares. -/

private def deadReadsEntryLocalPgm :=
#strata
program Core;

procedure P(out y : int)
cfg entry {
  entry: {
    var x : int;
    x := 1;
    y := x;
    return;
  }
  dead: {
    y := x;
    return;
  }
};
#end

/--
info: "Procedure 'P': [y := (x : int)] No free variables are allowed here!\nFree Variables: [x]\nnote: block \"dead\" is not reachable from the entry block \"entry\", so it cannot use \"x\", a local declared in block \"entry\"."
-/
#guard_msgs in
#eval errorTail
  (Std.format (Core.typeCheck .default (translatePgm deadReadsEntryLocalPgm).stripMetaData)).pretty

/-! An unreachable cycle: `d1` and `d2` jump to each other and neither is reachable. `d1`
assigns `entry`'s `x` and `d2` reads it; `d1` is checked first and fails, so its use gets the
note. -/

private def deadCyclePgm :=
#strata
program Core;

procedure P(out y : int)
cfg entry {
  entry: {
    var x : int;
    x := 1;
    y := x;
    return;
  }
  d1: {
    x := 2;
    goto d2;
  }
  d2: {
    y := x;
    goto d1;
  }
};
#end

/--
info: "Procedure 'P': Cannot set undeclared variable x.\nnote: block \"d1\" is not reachable from the entry block \"entry\", so it cannot use \"x\", a local declared in block \"entry\"."
-/
#guard_msgs in
#eval errorTail
  (Std.format (Core.typeCheck .default (translatePgm deadCyclePgm).stripMetaData)).pretty

/-! An unreachable block that uses several locals of other blocks: `dead` assigns `z` (declared
in `d1`) before it reads `x` (declared in `entry`). The check fails at `z := 2`, so only `z`
gets a note. Its own local `w` and the output `y` get none. -/

private def deadManyLocalsPgm :=
#strata
program Core;

procedure P(out y : int)
cfg entry {
  entry: {
    var x : int;
    x := 1;
    y := x;
    return;
  }
  d1: {
    var z : int;
    z := 0;
    return;
  }
  dead: {
    var w : int;
    z := 2;
    w := x;
    y := x;
    y := w;
    return;
  }
};
#end

/--
info: "Procedure 'P': Cannot set undeclared variable z.\nnote: block \"dead\" is not reachable from the entry block \"entry\", so it cannot use \"z\", a local declared in block \"d1\"."
-/
#guard_msgs in
#eval errorTail
  (Std.format (Core.typeCheck .default (translatePgm deadManyLocalsPgm).stripMetaData)).pretty

/-! A local declared in more than one block: `entry` and the unreachable `d1` both declare `x`,
and the unreachable `d2` reads it. The note names the first declaring block in source order. -/

private def deadReadsTwiceDeclaredPgm :=
#strata
program Core;

procedure P(out y : int)
cfg entry {
  entry: {
    var x : int;
    x := 1;
    y := x;
    return;
  }
  d1: {
    var x : int;
    x := 2;
    return;
  }
  d2: {
    y := x;
    return;
  }
};
#end

/--
info: "Procedure 'P': [y := (x : int)] No free variables are allowed here!\nFree Variables: [x]\nnote: block \"d2\" is not reachable from the entry block \"entry\", so it cannot use \"x\", a local declared in block \"entry\"."
-/
#guard_msgs in
#eval errorTail
  (Std.format (Core.typeCheck .default (translatePgm deadReadsTwiceDeclaredPgm).stripMetaData)).pretty

/-! ## A note is added only when the uses it names cause the failure.

The check that rejects a variable records it in the error, and the note is added from that
record, so it is added only to the error of the check that rejected the use. In each of the
following programs the unreachable `d2` reads `entry`'s local `x`, but the body fails for
another reason, so the error carries no note.

A type error in the reachable `entry`. -/

private def reachableMismatchPgm :=
#strata
program Core;

procedure P(out y : int)
cfg entry {
  entry: {
    var x : int := 1;
    y := true;
    return;
  }
  d2: {
    y := x;
    return;
  }
};
#end

/--
info: "Procedure 'P': Impossible to unify int with bool."
-/
#guard_msgs in
#eval errorTail
  (Std.format (Core.typeCheck .default (translatePgm reachableMismatchPgm).stripMetaData)).pretty

/-! A transfer in the reachable `entry` to a label that does not exist. -/

private def reachableBadLabelPgm :=
#strata
program Core;

procedure P(out y : int)
cfg entry {
  entry: {
    var x : int := 1;
    y := x;
    goto nowhere;
  }
  d2: {
    y := x;
    return;
  }
};
#end

/--
info: "error: Procedure 'P': [P]: Block \"entry\" branches to unknown label \"nowhere\". Available labels: [entry, d2]"
-/
#guard_msgs in
#eval errorTail
  (Std.format (Core.typeCheck .default (translatePgm reachableBadLabelPgm).stripMetaData)).pretty

/-! A transfer in another unreachable block, `d1`, to a label that does not exist. -/

private def deadBadLabelPgm :=
#strata
program Core;

procedure P(out y : int)
cfg entry {
  entry: {
    var x : int := 1;
    y := x;
    return;
  }
  d1: {
    goto nowhere;
  }
  d2: {
    y := x;
    return;
  }
};
#end

/--
info: "error: Procedure 'P': [P]: Block \"d1\" branches to unknown label \"nowhere\". Available labels: [entry, d1, d2]"
-/
#guard_msgs in
#eval errorTail
  (Std.format (Core.typeCheck .default (translatePgm deadBadLabelPgm).stripMetaData)).pretty

/-! A dominance violation in reachable code: `m` reads `w`, declared on only one arm of a
nondeterministic jump. -/

private def reachableDomPgm :=
#strata
program Core;

procedure P(out y : int)
cfg entry {
  entry: {
    var x : int := 1;
    goto a, b;
  }
  a: {
    var w : int := 1;
    goto m;
  }
  b: {
    goto m;
  }
  m: {
    y := w;
    return;
  }
  d2: {
    y := x;
    return;
  }
};
#end

/--
info: "error: Procedure 'P': [P]: a CFG-local is read or assigned on a path where its declaration does not dominate."
-/
#guard_msgs in
#eval errorTail
  (Std.format (Core.typeCheck .default (translatePgm reachableDomPgm).stripMetaData)).pretty

/-! A type error in another unreachable block, `d1`, checked before `d2`. -/

private def deadMismatchPgm :=
#strata
program Core;

procedure P(out y : int)
cfg entry {
  entry: {
    var x : int := 1;
    y := x;
    return;
  }
  d1: {
    var b : bool := 1;
    return;
  }
  d2: {
    y := x;
    return;
  }
};
#end

/--
info: "Procedure 'P': Impossible to unify bool with int."
-/
#guard_msgs in
#eval errorTail
  (Std.format (Core.typeCheck .default (translatePgm deadMismatchPgm).stripMetaData)).pretty

/-! Declarations of one local at two types: `entry` declares `z : int` and the unreachable
`d1` declares `z : bool`. -/

private def deadInitTypesPgm :=
#strata
program Core;

procedure P(out y : int)
cfg entry {
  entry: {
    var x : int := 1;
    var z : int := 1;
    y := x;
    return;
  }
  d1: {
    var z : bool := true;
    return;
  }
  d2: {
    y := x;
    return;
  }
};
#end

/--
info: "error: Procedure 'P': [P]: CFG-local `z` is declared at different types in different blocks."
-/
#guard_msgs in
#eval errorTail
  (Std.format (Core.typeCheck .default (translatePgm deadInitTypesPgm).stripMetaData)).pretty

/-! The noted block itself declares a local at another type: `d2` declares `z : bool`, which
`entry` declares as `int`. The declaration stays in the second check, so its error is reported
again and no note is added. -/

private def notedInitTypesPgm :=
#strata
program Core;

procedure P(out y : int)
cfg entry {
  entry: {
    var x : int := 1;
    var z : int := 1;
    y := x;
    return;
  }
  d2: {
    var z : bool := true;
    y := x;
    return;
  }
};
#end

/--
info: "error: Procedure 'P': [P]: CFG-local `z` is declared at different types in different blocks."
-/
#guard_msgs in
#eval errorTail
  (Std.format (Core.typeCheck .default (translatePgm notedInitTypesPgm).stripMetaData)).pretty

/-! A use in a branch guard gets a note: the unreachable `d2` reads `entry`'s `x` only in its
guard. -/

private def deadGuardPgm :=
#strata
program Core;

procedure P(out y : int)
cfg entry {
  entry: {
    var x : int := 1;
    y := x;
    return;
  }
  d2: {
    branch (int.lt(x, 0)) goto d2 else goto d2;
  }
};
#end

/--
info: "error: Procedure 'P': [P] No free variables are allowed here!\nFree Variables: [x]\nnote: block \"d2\" is not reachable from the entry block \"entry\", so it cannot use \"x\", a local declared in block \"entry\"."
-/
#guard_msgs in
#eval errorTail
  (Std.format (Core.typeCheck .default (translatePgm deadGuardPgm).stripMetaData)).pretty

/-! A use in `loopInvariant` metadata gets a note: the unreachable `d3` reads `entry`'s `x`
only in its invariant. -/

private def deadInvariantPgm :=
#strata
program Core;

procedure P(out y : int)
cfg entry {
  entry: {
    var x : int := 1;
    y := x;
    return;
  }
  @[loopInvariant = (int.le(x, 0))]
  d3: {
    goto d3;
  }
};
#end

/--
info: "error: Procedure 'P': [P]: in metadata `loopInvariant` of block \"d3\": No free variables are allowed here!\nFree Variables: [x]\nnote: block \"d3\" is not reachable from the entry block \"entry\", so it cannot use \"x\", a local declared in block \"entry\"."
-/
#guard_msgs in
#eval errorTail
  (Std.format (Core.typeCheck .default (translatePgm deadInvariantPgm).stripMetaData)).pretty

/-! An earlier error in the same unreachable block: `d2` assigns `true` to the `int` output
before it reads `x`, so the check fails on the type error and the error carries no note. -/

private def notedOwnErrorPgm :=
#strata
program Core;

procedure P(out y : int)
cfg entry {
  entry: {
    var x : int := 1;
    y := x;
    return;
  }
  d2: {
    y := true;
    y := x;
    return;
  }
};
#end

/--
info: "Procedure 'P': Impossible to unify int with bool."
-/
#guard_msgs in
#eval errorTail
  (Std.format (Core.typeCheck .default (translatePgm notedOwnErrorPgm).stripMetaData)).pretty

/-! An error in a later unreachable block does not hide the note: `d1` reads `x` and fails
first, so its note is added although `d2` has a type error too. -/

private def noteThenOtherDeadErrorPgm :=
#strata
program Core;

procedure P(out y : int)
cfg entry {
  entry: {
    var x : int := 1;
    y := x;
    return;
  }
  d1: {
    y := x;
    return;
  }
  d2: {
    y := true;
    return;
  }
};
#end

/--
info: "Procedure 'P': [y := (x : int)] No free variables are allowed here!\nFree Variables: [x]\nnote: block \"d1\" is not reachable from the entry block \"entry\", so it cannot use \"x\", a local declared in block \"entry\"."
-/
#guard_msgs in
#eval errorTail
  (Std.format (Core.typeCheck .default (translatePgm noteThenOtherDeadErrorPgm).stripMetaData)).pretty

/-! The same blocks in the other order: `d2`'s type error comes first, so no note. -/

private def otherDeadErrorThenNotePgm :=
#strata
program Core;

procedure P(out y : int)
cfg entry {
  entry: {
    var x : int := 1;
    y := x;
    return;
  }
  d2: {
    y := true;
    return;
  }
  d1: {
    y := x;
    return;
  }
};
#end

/--
info: "Procedure 'P': Impossible to unify int with bool."
-/
#guard_msgs in
#eval errorTail
  (Std.format (Core.typeCheck .default (translatePgm otherDeadErrorThenNotePgm).stripMetaData)).pretty

/-! Two unreachable blocks that read `x`: `d1` fails first on its own type error, so neither
block gets a note. -/

private def twoNotedOwnErrorPgm :=
#strata
program Core;

procedure P(out y : int)
cfg entry {
  entry: {
    var x : int := 1;
    y := x;
    return;
  }
  d1: {
    y := true;
    y := x;
    return;
  }
  d2: {
    y := x;
    return;
  }
};
#end

/--
info: "Procedure 'P': Impossible to unify int with bool."
-/
#guard_msgs in
#eval errorTail
  (Std.format (Core.typeCheck .default (translatePgm twoNotedOwnErrorPgm).stripMetaData)).pretty

/-! Two unreachable blocks that read other blocks' locals: only `d1`, which fails first, gets a
note. -/

private def twoNotedPgm :=
#strata
program Core;

procedure P(out y : int)
cfg entry {
  entry: {
    var x : int := 1;
    var z : int := 1;
    y := x;
    return;
  }
  d1: {
    y := x;
    return;
  }
  d2: {
    y := z;
    return;
  }
};
#end

/--
info: "Procedure 'P': [y := (x : int)] No free variables are allowed here!\nFree Variables: [x]\nnote: block \"d1\" is not reachable from the entry block \"entry\", so it cannot use \"x\", a local declared in block \"entry\"."
-/
#guard_msgs in
#eval errorTail
  (Std.format (Core.typeCheck .default (translatePgm twoNotedPgm).stripMetaData)).pretty

/-! Two unreachable blocks with the same guard, whose errors read alike: `d1` fails first and
gets the note. -/

private def sameGuardTwiceInvalidPgm :=
#strata
program Core;

procedure P(out y : int)
cfg entry {
  entry: {
    var x : int := 1;
    y := x;
    return;
  }
  d1: {
    branch (int.lt(x, 0)) goto e else goto e;
  }
  d2: {
    branch (int.lt(x, 0)) goto e else goto e;
  }
  e: {
    return;
  }
};
#end

/--
info: "error: Procedure 'P': [P] No free variables are allowed here!\nFree Variables: [x]\nnote: block \"d1\" is not reachable from the entry block \"entry\", so it cannot use \"x\", a local declared in block \"entry\"."
-/
#guard_msgs in
#eval errorTail
  (Std.format (Core.typeCheck .default (translatePgm sameGuardTwiceInvalidPgm).stripMetaData)).pretty

/-! An unreachable block checked before a reachable block with an error: `d1` comes first in the
source, fails first, and gets the note. -/

private def noteBeforeReachableErrorPgm :=
#strata
program Core;

procedure P(out y : int)
cfg entry {
  entry: {
    var x : int := 1;
    y := x;
    goto r;
  }
  d1: {
    y := x;
    return;
  }
  r: {
    y := true;
    return;
  }
};
#end

/--
info: "Procedure 'P': [y := (x : int)] No free variables are allowed here!\nFree Variables: [x]\nnote: block \"d1\" is not reachable from the entry block \"entry\", so it cannot use \"x\", a local declared in block \"entry\"."
-/
#guard_msgs in
#eval errorTail
  (Std.format (Core.typeCheck .default (translatePgm noteBeforeReachableErrorPgm).stripMetaData)).pretty

/-! The same blocks with the reachable `r` first: `r`'s type error is reported, with no note. -/

private def reachableErrorBeforeNotePgm :=
#strata
program Core;

procedure P(out y : int)
cfg entry {
  entry: {
    var x : int := 1;
    y := x;
    goto r;
  }
  r: {
    y := true;
    return;
  }
  d1: {
    y := x;
    return;
  }
};
#end

/--
info: "Procedure 'P': Impossible to unify int with bool."
-/
#guard_msgs in
#eval errorTail
  (Std.format (Core.typeCheck .default (translatePgm reachableErrorBeforeNotePgm).stripMetaData)).pretty

/-! ## Only the variables a check rejects get a note.

A call to a procedure that is not declared is rejected before its arguments are checked, so
the unreachable `dead`, which passes `entry`'s `x`, gets no note. -/

private def deadCallUndeclaredPgm :=
#strata
program Core;

procedure P(out y : int)
cfg entry {
  entry: {
    var x : int := 1;
    var z : int := 2;
    var w : int := 3;
    y := x;
    return;
  }
  dead: {
    call missing(x);
    return;
  }
};
#end

/--
info: "Procedure 'P': [call missing(x);]: Ill-formed call: no procedure named missing is declared"
-/
#guard_msgs in
#eval errorTail
  (Std.format (Core.typeCheck .default (translatePgm deadCallUndeclaredPgm).stripMetaData)).pretty

/-! A call with the wrong number of arguments is rejected before its arguments are checked: no
note. -/

private def deadCallArityPgm :=
#strata
program Core;
procedure Q(a : int, out r : int)
spec {
  ensures (r == a);
};
procedure R(out a : int, out b : int)
spec {
  ensures (a == b);
};
procedure P(out y : int)
cfg entry {
  entry: {
    var x : int := 1;
    var z : int := 2;
    var w : int := 3;
    y := x;
    return;
  }
  dead: {
    call Q(x, x, out y);
    return;
  }
};
#end

/--
info: "Procedure 'P': [call Q(x, x, out y);]: Ill-formed call: the call to Q passes 2 input arguments, but Q has 1 input parameter (a)"
-/
#guard_msgs in
#eval errorTail
  (Std.format (Core.typeCheck .default (translatePgm deadCallArityPgm).stripMetaData)).pretty

/-! An assignment checks its target first: `z := x`, with both `z` and `x` declared in
`entry`, is rejected for `z`, which gets the only note. -/

private def deadSetForeignPgm :=
#strata
program Core;

procedure P(out y : int)
cfg entry {
  entry: {
    var x : int := 1;
    var z : int := 2;
    var w : int := 3;
    y := x;
    return;
  }
  dead: {
    z := x;
    return;
  }
};
#end

/--
info: "Procedure 'P': Cannot set undeclared variable z.\nnote: block \"dead\" is not reachable from the entry block \"entry\", so it cannot use \"z\", a local declared in block \"entry\"."
-/
#guard_msgs in
#eval errorTail
  (Std.format (Core.typeCheck .default (translatePgm deadSetForeignPgm).stripMetaData)).pretty

/-! A call's results are checked together: both `z` and `w` get a note. -/

private def deadCallResultsPgm :=
#strata
program Core;
procedure Q(a : int, out r : int)
spec {
  ensures (r == a);
};
procedure R(out a : int, out b : int)
spec {
  ensures (a == b);
};
procedure P(out y : int)
cfg entry {
  entry: {
    var x : int := 1;
    var z : int := 2;
    var w : int := 3;
    y := x;
    return;
  }
  dead: {
    call R(out z, out w);
    return;
  }
};
#end

/--
info: "Procedure 'P': [call R(out z, out w);]: All the return variables [z, w] must exist in the context!\nnote: block \"dead\" is not reachable from the entry block \"entry\", so it cannot use \"z\", a local declared in block \"entry\".\nnote: block \"dead\" is not reachable from the entry block \"entry\", so it cannot use \"w\", a local declared in block \"entry\"."
-/
#guard_msgs in
#eval errorTail
  (Std.format (Core.typeCheck .default (translatePgm deadCallResultsPgm).stripMetaData)).pretty

/-! A call's results are checked before its arguments: `call Q(x, out w)` is rejected for
`w`, which gets the only note. -/

private def deadCallResultBeforeArgPgm :=
#strata
program Core;
procedure Q(a : int, out r : int)
spec {
  ensures (r == a);
};
procedure R(out a : int, out b : int)
spec {
  ensures (a == b);
};
procedure P(out y : int)
cfg entry {
  entry: {
    var x : int := 1;
    var z : int := 2;
    var w : int := 3;
    y := x;
    return;
  }
  dead: {
    call Q(x, out w);
    return;
  }
};
#end

/--
info: "Procedure 'P': [call Q(x, out w);]: All the return variables [w] must exist in the context!\nnote: block \"dead\" is not reachable from the entry block \"entry\", so it cannot use \"w\", a local declared in block \"entry\"."
-/
#guard_msgs in
#eval errorTail
  (Std.format (Core.typeCheck .default (translatePgm deadCallResultBeforeArgPgm).stripMetaData)).pretty

/-! A call whose result is in scope is rejected for its argument `x`, which gets the note. -/

private def deadCallArgPgm :=
#strata
program Core;
procedure Q(a : int, out r : int)
spec {
  ensures (r == a);
};
procedure R(out a : int, out b : int)
spec {
  ensures (a == b);
};
procedure P(out y : int)
cfg entry {
  entry: {
    var x : int := 1;
    var z : int := 2;
    var w : int := 3;
    y := x;
    return;
  }
  dead: {
    call Q(x, out y);
    return;
  }
};
#end

/--
info: "Procedure 'P': [(x : int)] No free variables are allowed here!\nFree Variables: [x]\nnote: block \"dead\" is not reachable from the entry block \"entry\", so it cannot use \"x\", a local declared in block \"entry\"."
-/
#guard_msgs in
#eval errorTail
  (Std.format (Core.typeCheck .default (translatePgm deadCallArgPgm).stripMetaData)).pretty

/-! `havoc z` is rejected for its target `z`, which gets the note. -/

private def deadHavocPgm :=
#strata
program Core;

procedure P(out y : int)
cfg entry {
  entry: {
    var x : int := 1;
    var z : int := 2;
    var w : int := 3;
    y := x;
    return;
  }
  dead: {
    havoc z;
    return;
  }
};
#end

/--
info: "Procedure 'P': Cannot set undeclared variable z.\nnote: block \"dead\" is not reachable from the entry block \"entry\", so it cannot use \"z\", a local declared in block \"entry\"."
-/
#guard_msgs in
#eval errorTail
  (Std.format (Core.typeCheck .default (translatePgm deadHavocPgm).stripMetaData)).pretty

/-! A block reachable only through a nondeterministic jump is reachable: `b` reads the local
`x` of its dominator `entry`, which is accepted. The rejection of `a`, which reads the local `w`
of its sibling `b`, carries no note: every block is reachable. -/

private def nondetOnlyPgm :=
#strata
program Core;

procedure P(out y : int)
cfg entry {
  entry: {
    var x : int;
    x := 1;
    goto a, b;
  }
  b: {
    var w : int;
    w := x;
    y := w;
    return;
  }
  a: {
    y := w;
    return;
  }
};
#end

/--
info: "error: Procedure 'P': [P]: a CFG-local is read or assigned on a path where its declaration does not dominate."
-/
#guard_msgs in
#eval errorTail
  (Std.format (Core.typeCheck .default (translatePgm nondetOnlyPgm).stripMetaData)).pretty

/-! An unreachable block that uses only the procedure's formals and its own locals gets no
note: here the error is the reachable `entry` reading `dead`'s local `w`. -/

private def deadOwnLocalsPgm :=
#strata
program Core;

procedure P(out y : int)
cfg entry {
  dead: {
    var w : int;
    w := 1;
    y := w;
    return;
  }
  entry: {
    y := w;
    return;
  }
};
#end

/--
info: "error: Procedure 'P': [P]: a CFG-local is read or assigned on a path where its declaration does not dominate."
-/
#guard_msgs in
#eval errorTail
  (Std.format (Core.typeCheck .default (translatePgm deadOwnLocalsPgm).stripMetaData)).pretty

/-! ## Type annotations in the annotated body.

The printed program above shows no expression type annotations, so these tests
read them directly: for each block of the annotated CFG, the type annotation on
every free variable and operator in its commands and branch guard, in order. -/

open Lambda in
/-- The `(name, type)` annotation of every free variable and operator in `e`,
left to right. -/
private def exprAnnots : Core.Expression.Expr → List (String × String)
  | .read _ x ty => [(toString (Std.format x), toString (Std.format ty))]
  | .op _ o ty => [(toString (Std.format o), toString (Std.format ty))]
  | .app _ a b => exprAnnots a ++ exprAnnots b
  | .eq _ a b => exprAnnots a ++ exprAnnots b
  | .ite _ c t e => exprAnnots c ++ exprAnnots t ++ exprAnnots e
  | .abs _ _ _ e => exprAnnots e
  | .quant _ _ _ _ tr e => exprAnnots tr ++ exprAnnots e
  | _ => []

open Imperative in
/-- The annotations, in `exprAnnots` order, of the expressions a command carries:
a deterministic `init`/`set` right-hand side, an `assert`/`assume`/`cover`
condition, or a call's input arguments; `[]` for every other command. -/
private def cmdAnnots : Core.Command → List (String × String)
  | .cmd (.init _ _ (.det e) _) => exprAnnots e
  | .cmd (.set _ (.det e) _) => exprAnnots e
  | .cmd (.check _ e _)
  | .cmd (.assert _ e _) => exprAnnots e
  | .cmd (.assume _ e _) => exprAnnots e
  | .cmd (.cover _ e _) => exprAnnots e
  | .call _ _ args _ => args.flatMap fun
      | .inArg e => exprAnnots e
      | _ => []
  | _ => []

/-- For each block of each CFG body that `typeCheck` returns, the annotations of
its commands and of its branch guard. -/
private def annotatedTypes (p : Core.Program) :
    Except String (List (String × List (String × String))) := do
  let p' ← (Core.typeCheck .default p.stripMetaData).mapError (toString ·.message)
  pure <| p'.decls.flatMap fun d =>
    match d with
    | Core.Decl.proc q _ =>
      match q.body with
      | .cfg g _ => g.blocks.map fun (l, blk) =>
          (l, blk.cmds.flatMap cmdAnnots ++
            match blk.transfer with
            | .condGoto c _ _ _ => exprAnnots c
            | .finish _ | .nondetGoto .. => [])
      | .structured _ _ | .abstract => []
    | _ => []

/-! ### A type variable solved by a later block resolves an earlier block.

With `x : a` a formal of `P<a>`, `n`'s `int` use refines the rigid `a`, so the
body is rejected. With `x` a local of a written type variable, the later block's
solution resolves the earlier block's annotations. -/

private def laterSolvesEarlierPgm :=
#strata
program Core;

procedure P<a>(x : a, out y : int)
cfg entry {
  entry: {
    check (x == x);
    goto n;
  }
  n: {
    y := x;
    return;
  }
};
#end

/--
info: Except.error "Procedure 'P': Rigid type variable 'a' was refined to 'int'"
-/
#guard_msgs in
#eval annotatedTypes (translatePgm laterSolvesEarlierPgm)

/-- `entry` declares `x` at the written type variable `b` and only compares `x` with itself,
    which leaves `b` unsolved; `n` assigns `x` to the `int` output `y`, solving `b` to `int`.
    The final substitution is applied to every block, so `entry`'s annotations read `int`. -/
private def laterSolvesEarlierAst : Core.Program :=
  cfgProgram [("y", .int)]
    [("entry", { cmds := [.cmd (.init "x" (.forAll [] (.ftvar "b")) .nondet .empty),
                          .cmd (.check "x_eq" (.eq Core.coreLoc xVar xVar) .empty)],
                 transfer := .jump "n" }),
     ("n", { cmds := [.cmd (.set "y" (.det xVar) .empty)], transfer := .finish .empty })]

/--
info: [Strata.Core] Type checking succeeded.

---
info: Except.ok [("entry", [("x", "some int"), ("x", "some int")]), ("n", [("x", "some int")])]
-/
#guard_msgs in
#eval annotatedTypes laterSolvesEarlierAst

/-! ### Block metadata expressions are annotated, with the final substitution.

`entry` declares `x` at the written type variable `b`. `n`'s annotation compares `x`
with itself, at the start of `n`; `n` then assigns `x` to the `int` output `y`, solving
`b` to `int`, and the annotation's types read `int` too. -/

private def mdLaterSolvedAst : Core.Program :=
  cfgProgram [("y", .int)]
    [("entry", { cmds := [.cmd (.init "x" (.forAll [] (.ftvar "b")) .nondet .empty)],
                 transfer := .jump "n" }),
     ("n", { cmds := [.cmd (.set "y" (.det xVar) .empty)], transfer := .finish .empty,
             md := Imperative.MetaData.empty.pushElem (.label "note")
               (.expr (.eq Core.coreLoc xVar xVar)) })]

/-- For each block of each CFG body that `typeCheck` returns, the annotations of
its metadata expressions. -/
private def mdAnnotatedTypes (p : Core.Program) :
    Except String (List (String × List (String × String))) := do
  let p' ← (Core.typeCheck .default p.stripMetaData).mapError (toString ·.message)
  pure <| p'.decls.flatMap fun d =>
    match d with
    | Core.Decl.proc q _ =>
      match q.body with
      | .cfg g _ => g.blocks.map fun (l, blk) =>
          (l, blk.md.toList.flatMap fun elem => match elem.value with
            | .expr e => exprAnnots e
            | _ => [])
      | .structured _ _ | .abstract => []
    | _ => []

/--
info: [Strata.Core] Type checking succeeded.

---
info: Except.ok [("entry", []), ("n", [("x", "some int"), ("x", "some int")])]
-/
#guard_msgs in
#eval mdAnnotatedTypes mdLaterSolvedAst

/-! ### An unreachable block is checked on its own.

`dead` and the later live block `live` each build a `None()`, whose element type is fixed by the
declared type of the local it initializes: `int` in `dead`, `bool` in `live`. An unreachable block
is checked in its own substitution, so each block's instance is its own. Whether `live` draws a
different fresh variable from `dead`'s is not visible here: an accepted procedure keeps no
unsolved variable, and solved ones are shown as their solution. -/

private def deadThenLivePolyPgm :=
#strata
program Core;

datatype Opt (a : Type) { None(), Some(v: a) };

procedure P(out y : int)
cfg entry {
  entry: {
    goto live;
  }
  dead: {
    var a : Opt int := None();
    return;
  }
  live: {
    var b : Opt bool := None();
    y := 1;
    return;
  }
};
#end

/--
info: [Strata.Core] Type checking succeeded.

---
info: Except.ok [("entry", []), ("dead", [("None", "some (Opt int)")]),
  ("live", [("None", "some (Opt bool)")])]
-/
#guard_msgs (whitespace := lax) in
#eval annotatedTypes (translatePgm deadThenLivePolyPgm)

/-! ### A block that leaves a type undetermined is rejected, even when unreachable.

`dead` and `live` each compare two `None()`s, and nothing fixes the element type, so the
procedure is rejected at the first such assertion. -/

private def undeterminedBlocksPgm :=
#strata
program Core;

datatype Opt (a : Type) { None(), Some(v: a) };

procedure P(out y : int)
cfg entry {
  entry: {
    goto live;
  }
  dead: {
    check (None() == None());
    return;
  }
  live: {
    check (None() == None());
    y := 1;
    return;
  }
};
#end

/--
info: Except.error "Procedure 'P': assertion 'assert_0' leaves a type undetermined: it mentions
an unresolved type variable, which is not a type parameter of the procedure; fix the type, for
instance by writing a type ascription `(e : T)`, annotating a binder or through a local variable declared at it"
-/
#guard_msgs (whitespace := lax) in
#eval annotatedTypes (translatePgm undeterminedBlocksPgm)

/-! ## Calls inside a CFG body.

A `.call` in a block is checked against the callee's signature, as in a
structured body. -/

/-- `program` with the procedure `name` declared first: type parameters
    `typeArgs`, inputs `inputs`, outputs `outputs`, and an empty body. -/
private def withCallee (name : String) (typeArgs : List String)
    (inputs outputs : @Lambda.LMonoTySignature Unit) (program : Core.Program) :
    Core.Program :=
  { decls := Core.TestUtil.mkProc name typeArgs inputs outputs :: program.decls }

/-- `P` with the output `y : int` and the single block `entry`, which runs
    `call` and returns. -/
private def callBody (call : Core.Command) : Core.Program :=
  cfgProgram [("y", .int)]
    [("entry", { cmds := [call], transfer := .finish .empty })]

/-- `procedure Q (x : int, out r : int)`, called from `P` by `call`. -/
private def callQ (call : Core.Command) : Core.Program :=
  withCallee "Q" [] [("x", .int)] [("r", .int)] (callBody call)

-- A call with an input argument missing is rejected.
/--
info: "error: Procedure 'P': [call Q(out y);]: Ill-formed call: the call to Q passes 0 input
arguments, but Q has 1 input parameter (x)"
-/
#guard_msgs (whitespace := lax) in
#eval (Std.format (Core.typeCheck .default
  (callQ (.call "Q" none [.outArg "y"] .empty)))).pretty

-- A call to a procedure the program does not declare is rejected.
/--
info: "error: Procedure 'P': [call R(1, out y);]: Ill-formed call: no procedure named R is
declared"
-/
#guard_msgs (whitespace := lax) in
#eval (Std.format (Core.typeCheck .default
  (callBody
    (.call "R" none [.inArg (.intConst Core.coreLoc 1), .outArg "y"] .empty)))).pretty

-- A call that passes `y` for both outputs of `Q2` is rejected.
/--
info: "error: Procedure 'P': [call Q2(out y, out y);]: Ill-formed call: the call to Q2 passes
the variable y for more than one out parameter; the results of a call must be
distinct variables"
-/
#guard_msgs (whitespace := lax) in
#eval (Std.format (Core.typeCheck .default
  (withCallee "Q2" [] [] [("r", .int), ("s", .int)]
    (callBody (.call "Q2" none [.outArg "y", .outArg "y"] .empty))))).pretty

/-- `procedure Id<t> (x : t, out r : t)`, called from `P` by `call`. -/
private def callId (call : Core.Command) : Core.Program :=
  withCallee "Id" ["t"] [("x", .ftvar "t")] [("r", .ftvar "t")] (callBody call)

-- A call to `Id` at `int` is accepted.
/--
info: [Strata.Core] Type checking succeeded.

---
info: ok: program Core;

procedure Id<t> (x : t, out r : t)
{
  
};
procedure P (out y : int)
cfg entry {
  entry: {
    call Id(1, out y);
    return;
  }
};
-/
#guard_msgs in
#eval Std.format (Core.typeCheck .default
  (callId
    (.call "Id" none [.inArg (.intConst Core.coreLoc 1), .outArg "y"] .empty)))

-- A call to `Id` with a `bool` input and an `int` output is rejected.
/--
info: "error: Procedure 'P': [call Id]: argument types [bool] and return types [int] are
incompatible with signature ([t]) → ([t])"
-/
#guard_msgs (whitespace := lax) in
#eval (Std.format (Core.typeCheck .default
  (callId
    (.call "Id" none [.inArg (.boolConst Core.coreLoc true), .outArg "y"] .empty)))).pretty

/-! ## A branch condition reads the right variables after the block's own declarations.

The transfer is in scope of the block's commands, so a condition that names a
formal still resolves to that formal when the block declares locals first, and a
condition may name a local the same block declares. Each test reads the type
annotations of the condition's variables, which the printed program does not
show. -/

/-- `entry` declares `flag` and then branches on the formal `c`. -/
private def guardAfterLocalPgm :=
#strata
program Core;

procedure P(c : bool, out y : int)
cfg entry {
  entry: {
    var flag : bool;
    flag := false;
    branch (c) goto t else goto f;
  }
  t: {
    y := 1;
    return;
  }
  f: {
    y := 0;
    return;
  }
};
#end

/--
info: [Strata.Core] Type checking succeeded.

---
info: Except.ok [("entry", [("c", "some bool")]), ("t", []), ("f", [])]
-/
#guard_msgs in
#eval annotatedTypes (translatePgm guardAfterLocalPgm)

/-- `entry` branches on `flag`, a local it declares itself. -/
private def guardOnOwnLocalPgm :=
#strata
program Core;

procedure P(c : bool, out y : int)
cfg entry {
  entry: {
    var flag : bool;
    flag := c;
    branch (flag) goto t else goto f;
  }
  t: {
    y := 1;
    return;
  }
  f: {
    y := 0;
    return;
  }
};
#end

/--
info: [Strata.Core] Type checking succeeded.

---
info: Except.ok [("entry", [("c", "some bool"), ("flag", "some bool")]), ("t", []), ("f", [])]
-/
#guard_msgs in
#eval annotatedTypes (translatePgm guardOnOwnLocalPgm)

-- `wellFormedCFGPgm`'s `entry` declares `x`, then branches on the formals
-- `a == b`.
/--
info: [Strata.Core] Type checking succeeded.

---
info: Except.ok [("entry", [("a", "some int"), ("b", "some int")]), ("p", [("x", "some int")]), ("q", []), ("done", [])]
-/
#guard_msgs in
#eval annotatedTypes (translatePgm wellFormedCFGPgm)

/-! ## Three declarers of one local.

`checkInitsNotReachable` on locals with three or more reachable declarers: one
where a declarer is reachable from both others (rejected), one where no declarer
reaches another (accepted), and one where three declarers all reach a fourth
(rejected). The last is the case where `initsNotReachableB`'s search reaches a
block from more than two declarers. -/

/-- `c` is reachable from both `a` and `b`, which are themselves unrelated. -/
private def threeDeclReachPgm :=
#strata
program Core;

procedure P(cond : bool, out y : int)
cfg entry {
  entry: {
    branch (cond) goto a else goto m;
  }
  m: {
    branch (cond) goto b else goto c;
  }
  a: {
    var x : int;
    x := 1;
    y := x;
    goto c;
  }
  b: {
    var x : int;
    x := 2;
    y := x;
    goto c;
  }
  c: {
    var x : int;
    x := 3;
    y := x;
    return;
  }
};
#end

/--
info: error: Procedure 'P': [P]: a CFG-local is declared in two blocks where one is reachable from the other; a single path would re-initialize it.
-/
#guard_msgs in
#eval (Std.format (Core.typeCheck .default (translatePgm threeDeclReachPgm).stripMetaData))

/-- `a`, `b` and `c` declare the same local, and no one of them reaches another. -/
private def threeDeclApartPgm :=
#strata
program Core;

procedure P(cond : bool, out y : int)
cfg entry {
  entry: {
    branch (cond) goto a else goto m;
  }
  m: {
    branch (cond) goto b else goto c;
  }
  a: {
    var x : int;
    x := 1;
    y := x;
    return;
  }
  b: {
    var x : int;
    x := 2;
    y := x;
    return;
  }
  c: {
    var x : int;
    x := 3;
    y := x;
    return;
  }
};
#end

/--
info: [Strata.Core] Type checking succeeded.

---
info: ok: program Core;

procedure P (cond : bool, out y : int)
cfg entry {
  entry: {
    branch (cond) goto a else goto m;
  }
  m: {
    branch (cond) goto b else goto c;
  }
  a: {
    var x : int;
    x := 1;
    y := x;
    return;
  }
  b: {
    var x : int;
    x := 2;
    y := x;
    return;
  }
  c: {
    var x : int;
    x := 3;
    y := x;
    return;
  }
};
-/
#guard_msgs in
#eval (Std.format (Core.typeCheck .default (translatePgm threeDeclApartPgm).stripMetaData))

/-- `a`, `b` and `c` declare the same local, none reaches another, and all three
jump to `d`, which declares it too. -/
private def fourDeclMergePgm :=
#strata
program Core;

procedure P(cond : bool, out y : int)
cfg entry {
  entry: {
    branch (cond) goto a else goto m;
  }
  m: {
    branch (cond) goto b else goto c;
  }
  a: {
    var x : int;
    x := 1;
    y := x;
    goto d;
  }
  b: {
    var x : int;
    x := 2;
    y := x;
    goto d;
  }
  c: {
    var x : int;
    x := 3;
    y := x;
    goto d;
  }
  d: {
    var x : int;
    x := 4;
    y := x;
    return;
  }
};
#end

/--
info: error: Procedure 'P': [P]: a CFG-local is declared in two blocks where one is reachable from the other; a single path would re-initialize it.
-/
#guard_msgs in
#eval (Std.format (Core.typeCheck .default (translatePgm fourDeclMergePgm).stripMetaData))

/-! ## Differential: `computeDominators` matches the set-dataflow reference.

`computeDominators` numbers the immediate-dominator tree, so that block `a`
dominates `b` when `a`'s interval contains `b`'s; `computeDominatorsFullFuel`
computes the dominator sets directly from the textbook set equations. This check
runs both on the CFG body of every program above (a range of shapes:
straight-line, diamonds, a merge, an unreachable block, cycles, and an
alias-typed local) and asserts they agree on every ordered pair of labels. -/

open Imperative in
/-- Reference dominator sets: the fixpoint of `dom(entry) = {entry}` and
`dom(n) = {n} ∪ ⋂ dom(p)` over the predecessors `p` of `n`, iterated a fixed
`n*n+1` times, with every non-entry block starting at all labels. It is
quadratic in passes, so it lives beside its only consumer rather than in the
`CFGDominators` module, where the checker could call it. -/
private def computeDominatorsFullFuel
    (cfg : CFG String (BasicBlock String Core.Command Core.Expression)) :
    Std.HashMap String (List String) := Id.run do
  let allLabels := cfg.labels
  let preds := cfg.predMap
  let mut dom : Std.HashMap String (List String) := {}
  for l in allLabels do
    dom := dom.insert l (if l == cfg.entry then [cfg.entry] else allLabels)
  let fuel := allLabels.length * allLabels.length + 1
  for _ in List.range fuel do
    for l in allLabels do
      if l != cfg.entry then
        let ps := preds.getD l []
        let inter : List String :=
          match ps with
          | [] => allLabels
          | p :: rest =>
            let restSets := rest.map (fun q => Std.HashSet.ofList (dom.getD q []))
            (dom.getD p []).filter (fun x => restSets.all (·.contains x))
        let newDom := l :: inter.filter (· != l)
        dom := dom.insert l newDom
  return dom

open Imperative in
/-- Agreement of the dominator map with a reference of dominator sets over a CFG's
labels: for every ordered pair of labels, `dominates` is whether the first is in
the reference set of the second. -/
private def domMapsAgree (cfg : CFG String (BasicBlock String Core.Command Core.Expression))
    (d : CFG.Dom.DomMap) (ref : Std.HashMap String (List String)) : Bool :=
  cfg.labels.all (fun b => cfg.labels.all (fun a =>
    CFG.Dom.dominates d a b == (ref.getD b []).contains a))

open Imperative in
private def allCFGBodies (p : Core.Program) :
    List (CFG String (BasicBlock String Core.Command Core.Expression)) :=
  p.decls.flatMap fun d =>
    match d with
    | Core.Decl.proc q _ =>
      match q.body with
      | .cfg g _ => [g]
      | .structured _ _ | .abstract => []
    | _ => []

/-- Every test program above; both differential checks run on all of them. -/
private def allPgms : List Core.Program :=
  [ translatePgm dupLabelPgm, translatePgm missingEntryPgm, translatePgm badGotoPgm,
    translatePgm badElsePgm,
    translatePgm nonDomUsePgm, translatePgm symDiamondPgm, translatePgm nonBoolGuardPgm,
    translatePgm comparableDeclPgm, translatePgm dupInitInBlockPgm,
    translatePgm wellFormedCFGPgm, translatePgm siblingBetweenDeclAndUsePgm,
    translatePgm deadCodeRedeclarePgm, translatePgm aliasLocalPgm,
    translatePgm deepDomScopePgm,
    translatePgm loopInitPgm, translatePgm reachComparableInitPgm,
    translatePgm loopInitTwoBlockPgm, translatePgm reachComparableFarPgm,
    translatePgm chainedDiamondPgm, translatePgm multiBackEdgePgm,
    translatePgm typeConflictBeforeUsePgm, translatePgm typeConflictAfterUsePgm,
    translatePgm typeConflictDeadPgm,
    translatePgm aliasAgreePgm,
    translatePgm shadowFormalPgm, translatePgm polyConflictPgm,
    translatePgm deadPolyConflictPgm,
    translatePgm laterSolvesEarlierPgm, translatePgm deadThenLivePolyPgm,
    translatePgm threeDeclReachPgm, translatePgm threeDeclApartPgm,
    translatePgm fourDeclMergePgm,
    translatePgm guardSolvedLaterPgm, translatePgm guardSolvedEarlierPgm,
    translatePgm nondetLoopPgm, translatePgm deadReadsDeadPgm,
    translatePgm guardAfterLocalPgm, translatePgm guardOnOwnLocalPgm,
    polyConflictAst, sharedVarAst "exit", sharedVarAst "dead",
    cfgProgram [("y", .int)] [guardEntryBlock, guardUseBlock],
    cfgProgram [("y", .int)] [guardUseBlock, guardEntryBlock], laterSolvesEarlierAst ]

/-- `computeDominators` and the set-dataflow reference agree on every CFG body
of the program `p`. -/
private def domsAgreeOnPgm (p : Core.Program) : Bool :=
  (allCFGBodies p).all fun cfg =>
    domMapsAgree cfg cfg.computeDominators (computeDominatorsFullFuel cfg)

/-- info: true -/
#guard_msgs in
#eval allPgms.all (fun p => domsAgreeOnPgm p.stripMetaData)

/-! ## Differential check: guards with per-local grouping

`cycleLabelsWith` (one strongly-connected-components pass) must agree with a
per-label `onCycleWith` search, and `initsNotReachableB` (one capped multi-source
search per local), `initsIncomparableB` and `domScopedB` (per-local declarer
groups) must agree with the pairwise reference formulas below, on every CFG body
of the test programs. -/

/-- Reference for `cycleLabelsWith`: does `l` lie on a cycle, i.e. is it
reachable in one or more steps from itself? -/
private def onCycleWith (succs : Std.HashMap String (List String)) (fuel : Nat)
    (l : String) : Bool :=
  (Imperative.CFG.reachableSetFromSuccsWith succs fuel l).contains l

open Imperative in
/-- Pairwise reference for `initsNotReachableB`: a reach set per declarer, and a
check over every ordered pair of distinct same-local reachable declarers. -/
private def initsNotReachableRef (ds : List (Core.Expression.Ident × String))
    (reachable : Std.HashSet String) (succs : Std.HashMap String (List String))
    (fuel : Nat) : Bool :=
  let reaches := fun (a b : String) =>
    (CFG.reachableSetFromSuccsWith succs fuel a).contains b
  ds.all fun p1 => ds.all fun p2 =>
    !(reachable.contains p1.2 && reachable.contains p2.2 &&
      p1.1 == p2.1 && p1.2 != p2.2 && reaches p1.2 p2.2)

/-- Pairwise reference for `initsIncomparableB`: every ordered pair of distinct
same-local reachable declarers is dominance-incomparable. -/
private def initsIncomparableRef (dom : Imperative.CFG.Dom.DomMap)
    (reachable : Std.HashSet String) (ds : List (Core.Expression.Ident × String)) : Bool :=
  ds.all fun p1 => ds.all fun p2 =>
    !(reachable.contains p1.2 && reachable.contains p2.2 &&
      p1.1 == p2.1 && p1.2 != p2.2 && Imperative.CFG.Dom.dominates dom p1.2 p2.2)

/-- Reference for `domScopedB`: every use of a CFG-local in a reachable block is
checked against every declarer in `cfgInitDeclBlocks`. -/
private def domScopedRef (dom : Imperative.CFG.Dom.DomMap)
    (reachable : Std.HashSet String) (cfg : Core.DetCFG) : Bool :=
  let inits := Std.HashSet.ofList (Core.WF.cfgInitVars cfg)
  let ds := Core.Procedure.cfgInitDeclBlocks cfg
  cfg.blocks.all fun lb =>
    !(reachable.contains lb.1) ||
    (Core.WF.blockReadVars lb.2 ++ Core.WF.blockSetTargets lb.2).all fun x =>
      !(inits.contains x) ||
      ds.any (fun p => p.1 == x && Imperative.CFG.Dom.dominates dom p.2 lb.1)

open Imperative in
private def linearGuardsAgreeOnPgm (p : Core.Program) : Bool :=
  (allCFGBodies p).all fun cfg =>
    let succs := cfg.succMap
    let fuel := cfg.blocks.length
    let labels := cfg.labels
    let onCyc := CFG.cycleLabelsWith succs labels
    let reachable := cfg.reachableLabels
    let ds := Core.Procedure.cfgInitDeclBlocks cfg
    labels.all (fun l => onCyc.contains l == onCycleWith succs fuel l) &&
    Core.Procedure.initsNotReachableB ds reachable succs ==
      initsNotReachableRef ds reachable succs fuel &&
    (let dom := cfg.computeDominators
     Core.Procedure.initsIncomparableB dom reachable cfg ==
       initsIncomparableRef dom reachable ds &&
     Core.Procedure.domScopedB dom reachable cfg == domScopedRef dom reachable cfg)

/-- info: true -/
#guard_msgs in
#eval allPgms.all (fun p => linearGuardsAgreeOnPgm p.stripMetaData)

/-! ## The shipped CFG examples, end to end.

Each example is parsed from its embedded source text, type-checked, and passed
to `Core.verify`. Type checking accepts it and returns the annotated program.
Symbolic evaluation called directly, without the verifier's pipeline, rejects the
CFG body rather than dropping its obligations; so does `Core.verify` under the
default `--vcgen symbolic`, and under `--vcgen usp` it reports a verdict for each
obligation. -/

/-- The shipped example `name`, parsed as a Core program. -/
private def parseExample (name : String) : IO StrataDDM.Program := do
  let some (_, src) := embeddedExampleFiles.find? (·.1 == name)
    | throw (IO.userError s!"no embedded example {name}")
  let dialects :=
    StrataDDM.Elab.LoadedDialects.ofDialects! #[StrataDDM.initDialect, _root_.Strata.Core]
  let header := "program Core;\n\n"
  let body := if src.startsWith header then (src.drop header.length).toString else src
  StrataDDM.Elab.parseStrataProgramFromDialect dialects "Core"
    (StrataDDM.Parser.stringInputContext ⟨name⟩ body)

/-- Type-check, symbolically evaluate, and verify the shipped example `name`,
printing each result. -/
private def runExample (name : String) : IO Unit := do
  let p ← parseExample name
  IO.println (Std.format (Core.typeCheck .default (translatePgm p).stripMetaData))
  match Core.toCoreProofObligationProgram .quiet (translatePgm p) with
  | .ok _ => IO.println "symbolic evaluation: ok"
  | .error e => IO.println s!"symbolic evaluation: {e.message}"
  for (flag, mode) in [("", Core.VCGenMode.symbolic), (" --vcgen usp", .usp)] do
    try
      let results ← _root_.Strata.Core.verify p
        (options := { Core.VerifyOptions.default with vcgen := mode })
      IO.println s!"verify{flag}: {results.size} results"
      for r in results do
        IO.println s!"  {r.obligation.label}: {if r.isSuccess then "pass" else "not proved"}"
    catch e => IO.println s!"verify{flag}: {e}"

/--
info: [Strata.Core] Type checking succeeded.

ok: program Core;

procedure Max (x : int, y : int, out m : int)
spec {
  ensures [Max_ensures_0]: int.ge(m, x);
  ensures [Max_ensures_1]: int.ge(m, y);
  ensures [Max_ensures_2]: m == x || m == y;
  } cfg entry {
  entry: {
    branch (int.ge(x, y)) goto then_branch else goto else_branch;
  }
  then_branch: {
    m := x;
    goto done;
  }
  else_branch: {
    m := y;
    goto done;
  }
  done: {
    return;
  }
};
procedure CountUp (n : int, out y : int)
spec {
  requires [CountUp_requires_0]: int.ge(n, 0);
  ensures [CountUp_ensures_1]: y == n;
  } cfg entry {
  entry: {
    y := 0;
    goto loop;
  }
  @[loopInvariant = ((int.le(y, n)))] loop: {
    branch (int.lt(y, n)) goto body else goto done;
  }
  body: {
    y := int.add(y, 1);
    goto loop;
  }
  done: {
    return;
  }
};

symbolic evaluation: toCoreProofObligationProgram: procedure 'Max' has a CFG body; symbolic evaluation supports only structured bodies. To verify it, pass `--vcgen symexec`, or `--vcgen usp` / `--vcgen uwp` (experimental, not yet proved sound).
[Strata.Core] Type checking succeeded.

verify: ❌ Expected every procedure body to be structured, but found procedure Max with a CFG body. To verify it, pass `--vcgen symexec`, or `--vcgen usp` / `--vcgen uwp` (experimental, not yet proved sound). The whole program is refused unless `--procedures` names only procedures that neither have a CFG body nor call one, directly or indirectly.
[Strata.Core] Type checking succeeded.

verify --vcgen usp: 6 results
  Max_ensures_0: pass
  Max_ensures_1: pass
  Max_ensures_2: pass
  CountUp_ensures_1: pass
  $__cfgLoopElimAssert_entry_loop_0: pass
  $__cfgLoopElimAssert_maintain_loop_body_0: pass
-/
#guard_msgs in
#eval runExample "CFGSimple.core.st"

/--
info: [Strata.Core] Type checking succeeded.

ok: program Core;

procedure NondetChoice (out y : int)
spec {
  ensures [NondetChoice_ensures_0]: y == 1 || y == 2;
  } cfg entry {
  entry: {
    goto left, right;
  }
  left: {
    y := 1;
    goto done;
  }
  right: {
    y := 2;
    goto done;
  }
  done: {
    return;
  }
};

symbolic evaluation: toCoreProofObligationProgram: procedure 'NondetChoice' has a CFG body; symbolic evaluation supports only structured bodies. To verify it, pass `--vcgen symexec`, or `--vcgen usp` / `--vcgen uwp` (experimental, not yet proved sound).
[Strata.Core] Type checking succeeded.

verify: ❌ Expected every procedure body to be structured, but found procedure NondetChoice with a CFG body. To verify it, pass `--vcgen symexec`, or `--vcgen usp` / `--vcgen uwp` (experimental, not yet proved sound). The whole program is refused unless `--procedures` names only procedures that neither have a CFG body nor call one, directly or indirectly.
[Strata.Core] Type checking succeeded.

verify --vcgen usp: 1 results
  NondetChoice_ensures_0: pass
-/
#guard_msgs in
#eval runExample "CFGNondet.core.st"

/-! ## A branch guard may not capture an undeclared free variable.

A branch guard is resolved as a structured guard is. In
`∀ z. ($__var0 == $__var0)`, the free variable `$__var0` is undeclared, and
the binder `z` can be renamed to that same generated name. Resolution rejects
the guard, as it rejects any undeclared variable. A guard over a declared
variable is accepted. -/

/-- A procedure `P` with the single `bool` input `x` and the CFG body `blocks`. -/
private def guardBlocksProgram
    (blocks : List (String × Imperative.BasicBlock String Core.Command Core.Expression)) :
    Core.Program :=
  cfgProgram [] blocks (inputs := [("x", .tcons "bool" [])])

/-- A CFG whose entry block branches on `guard`. -/
private def guardProgram (guard : Core.Expression.Expr) : Core.Program :=
  guardBlocksProgram
    [("entry", { cmds := [], transfer := .condGoto guard "a" "a" .empty }),
     ("a", { cmds := [], transfer := .finish .empty })]

/-- `∀ z : bool. (v == v)` for the free variable `v`. The binder is annotated, since nothing
    else would fix its type. -/
private def forallEqGuard (v : String) : Core.Expression.Expr :=
  let fv : Core.Expression.Expr := .read Core.coreLoc ⟨v, ()⟩ none
  .quant Core.coreLoc .all "z" (some .bool) (.bvar Core.coreLoc 0) (.eq Core.coreLoc fv fv)

/--
info: error: Procedure 'P': [P] No free variables are allowed here!
Free Variables: [$__var0, $__var0]
-/
#guard_msgs in
#eval Std.format
  (Core.typeCheck .default (guardProgram (forallEqGuard "$__var0")))

/--
info: [Strata.Core] Type checking succeeded.

---
info: "ok"
-/
#guard_msgs in
#eval (match Core.typeCheck .default (guardProgram (forallEqGuard "x")) with
  | .ok _ => "ok"
  | .error e => s!"{Std.format e}")

/-! A loop invariant is resolved as a branch guard is: the same undeclared free variable in
the invariant of a loop header is rejected, and an invariant over a declared variable is
accepted. -/

/-- A CFG whose loop header `h` carries the loop invariant `inv`. -/
private def invariantProgram (inv : Core.Expression.Expr) : Core.Program :=
  let x : Core.Expression.Expr := .read Core.coreLoc ⟨"x", ()⟩ none
  guardBlocksProgram
    [("entry", { cmds := [], transfer := .jump "h" }),
     ("h", { cmds := [], transfer := .condGoto x "h" "done" .empty,
             md := #[{ fld := .label Imperative.MetaData.loopInvariantKey, value := .expr inv }] }),
     ("done", { cmds := [], transfer := .finish .empty })]

/--
info: error: Procedure 'P': [P]: in metadata `loopInvariant` of block "h": No free variables
  are allowed here!
Free Variables: [$__var0, $__var0]
-/
#guard_msgs (whitespace := lax) in
#eval Std.format
  (Core.typeCheck .default (invariantProgram (forallEqGuard "$__var0")))

/--
info: [Strata.Core] Type checking succeeded.

---
info: "ok"
-/
#guard_msgs in
#eval (match Core.typeCheck .default (invariantProgram (forallEqGuard "x")) with
  | .ok _ => "ok"
  | .error e => s!"{Std.format e}")

/-- `∀ z. true`: nothing fixes the type of the binder `z`. -/
private def unfixedBinderGuard : Core.Expression.Expr :=
  .quant Core.coreLoc .all "z" none (.bvar Core.coreLoc 0) (.const Core.coreLoc (.boolConst true))

-- A branch guard whose binder type nothing fixes is rejected, naming the block.
/--
info: error: Procedure 'P': the branch guard of block 'entry' leaves a type undetermined: it
mentions an unresolved type variable, which is not a type parameter of the procedure; fix the type,
for instance by writing a type ascription `(e : T)`, annotating a binder or through a local variable declared at it
-/
#guard_msgs (whitespace := lax) in
#eval Std.format (Core.typeCheck .default (guardProgram unfixedBinderGuard))

-- So is a loop invariant in a block's metadata.
/--
info: error: Procedure 'P': the metadata of block 'h' leaves a type undetermined: it mentions an
unresolved type variable, which is not a type parameter of the procedure; fix the type, for
instance by writing a type ascription `(e : T)`, annotating a binder or through a local variable declared at it
-/
#guard_msgs (whitespace := lax) in
#eval Std.format (Core.typeCheck .default (invariantProgram unfixedBinderGuard))

/-- A binder named `x` that shadows the declared input `x` in `∀ x : int. (x == x)`. The binder
    is annotated, since nothing else would fix its type. -/
private def shadowGuard : Core.Expression.Expr :=
  .quant Core.coreLoc .all "x" (some .int) (.bvar Core.coreLoc 0)
      (.eq Core.coreLoc (.bvar Core.coreLoc 0) (.bvar Core.coreLoc 0))

/--
info: [Strata.Core] Type checking succeeded.

---
info: "ok"
-/
#guard_msgs in
#eval (match Core.typeCheck .default (guardProgram shadowGuard) with
  | .ok _ => "ok"
  | .error e => s!"{Std.format e}")

/-- The block `b` declares `y` and then branches on `y == y`. -/
private def initGuardProgram : Core.Program :=
  guardBlocksProgram
    [("entry", { cmds := [], transfer := .jump "b" }),
     ("b", { cmds := [.cmd (.init "y" (.forAll [] (.tcons "bool" [])) (.det xVar) .empty)],
             transfer := .condGoto (.eq Core.coreLoc (.read Core.coreLoc "y" none)
                                    (.read Core.coreLoc "y" none)) "a" "a"
               .empty }),
     ("a", { cmds := [], transfer := .finish .empty })]

/--
info: [Strata.Core] Type checking succeeded.

---
info: "ok"
-/
#guard_msgs in
#eval (match Core.typeCheck .default initGuardProgram with
  | .ok _ => "ok"
  | .error e => s!"{Std.format e}")

/-! ## Type variables in locals must be solved or be type parameters -/

/-- `entry` declares `y` at the written type variable `b`, which is not a type parameter, and
    nothing solves it. -/
private def unboundLocalAst : Core.Program :=
  cfgProgram []
    [("entry", { cmds := [.cmd (.init "y" (.forAll [] (.ftvar "b")) .nondet .empty)],
                 transfer := .finish .empty })]

/--
info: "error: Procedure 'P': local 'y' is declared at type variable 'b',
which is not a type parameter of the procedure"
-/
#guard_msgs (whitespace := lax) in
#eval errorTail (Std.format (Core.typeCheck .default unboundLocalAst)).pretty

/-- `x` is declared at the written `b`, and a later block solves it to `int`. -/
private def solvedLocalAst : Core.Program :=
  cfgProgram [("y", .int)]
    [("entry", { cmds := [.cmd (.init "x" (.forAll [] (.ftvar "b")) .nondet .empty)],
                 transfer := .jump "n" }),
     ("n", { cmds := [.cmd (.set "y" (.det xVar) .empty)], transfer := .finish .empty })]

/-- info: "ok" -/
#guard_msgs in
#eval match Core.typeCheck .quiet solvedLocalAst with
  | .ok _ => "ok"
  | .error e => s!"{e.message}"

/-- The polymorphic `P<a>` declares a local at its own type parameter. -/
private def polymorphicLocalAst : Core.Program :=
  { decls := [.proc
      { header := { name := "P", typeArgs := ["a"], inputs := [], outputs := [] },
        spec := { preconditions := [], postconditions := [] },
        body := .cfg { entry := "entry", blocks :=
          [("entry", { cmds := [.cmd (.init "y" (.forAll [] (.ftvar "a")) .nondet .empty)],
                       transfer := .finish .empty })] } false } .empty] }

/-- info: "ok" -/
#guard_msgs in
#eval match Core.typeCheck .quiet polymorphicLocalAst with
  | .ok _ => "ok"
  | .error e => s!"{e.message}"

/-- `q<a>()` called with the written type argument `b`, which is neither a type parameter of `P`
    nor determined by the call's arguments. The checker recomputes a call's type arguments from
    its arguments, so the written `b` is not kept and the stored argument is a generated
    variable. -/
private def writtenCallTyArgAst : Core.Program :=
  withCallee "q" ["a"] [] []
    (cfgProgram []
      [("entry", { cmds := [.call "q" (some [.forAll [] (.ftvar "b")]) [] .empty],
                   transfer := .finish .empty })])

/--
info: "error: Procedure 'P': the call to 'q' does not determine one of its type
parameters"
-/
#guard_msgs (whitespace := lax) in
#eval errorTail (Std.format (Core.typeCheck .default writtenCallTyArgAst)).pretty

end Strata.CFGTypeCheck

end
