/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import StrataTest.Languages.Cortex.HandBuilt

/-!
# The `CopyAssignedInputs` pass, on hand-built programs

Each test builds a one-procedure Cortex program by hand, runs
`CopyAssignedInputs` on it, and prints the result as a Core program, which has
the blocks and the parameters of the Cortex program, with the result of
type-checking it.
-/

meta section

namespace Cortex.CopyAssignedInputsTest

open Imperative Lambda Cortex.HandBuilt

/-- `report` on `prog` after `Ordering` and `CopyAssignedInputs`, printing the
Core program. -/
def reportCopied (prog : UnorderedProgram) : IO Unit :=
  report (passes := [Ordering.pass, CopyAssignedInputs.pass]) (print := true) prog

/-! ## Where the copies go

The procedures assign their input `x`, so the body starts by copying it into
the local `$copy$x`, and every other occurrence of `x` in the body names the
copy. The input keeps its name. -/

/-! No block transfers to the entry `E`: the copy is prepended to `E`. -/

/--
info: program Core;

procedure prepend (x : int, out r : int)
cfg E {
  E: {
    var $copy$x : int := x;
    $copy$x := 1;
    r := $copy$x;
    return;
  }
};

type check ok
-/
#guard_msgs in
#eval reportCopied <| mkProg "prepend" [("x", .int)] [("r", .int)] "E"
  [("E", blk [setI "x" 1, setV "r" "x"] fin)]

/-! The entry `E` is a loop header: the copy runs in a new entry block, so that
the loop does not repeat it. -/

/--
info: program Core;

procedure entryInLoop (x : int, c : bool, out r : int)
cfg $inputCopy {
  $inputCopy: {
    var $copy$x : int := x;
    goto E;
  }
  E: {
    $copy$x := 1;
    r := $copy$x;
    branch (c) goto E else goto X;
  }
  X: {
    return;
  }
};

type check ok
-/
#guard_msgs in
#eval reportCopied <| mkProg "entryInLoop" [("x", .int), ("c", .bool)] [("r", .int)] "E"
  [("E", blk [setI "x" 1, setV "r" "x"] (br "c" "E" "X")), ("X", blk [] fin)]

/-! The label of the new entry block avoids the labels of the body. -/

/--
info: program Core;

procedure labelTaken (x : int, c : bool, out r : int)
cfg $inputCopy$ {
  $inputCopy$: {
    var $copy$x : int := x;
    goto $inputCopy;
  }
  $inputCopy: {
    $copy$x := 1;
    r := $copy$x;
    branch (c) goto $inputCopy else goto X;
  }
  X: {
    return;
  }
};

type check ok
-/
#guard_msgs in
#eval reportCopied <| mkProg "labelTaken" [("x", .int), ("c", .bool)] [("r", .int)] "$inputCopy"
  [("$inputCopy", blk [setI "x" 1, setV "r" "x"] (br "c" "$inputCopy" "X")), ("X", blk [] fin)]

/-! A loop invariant names the entry `E`, which no block transfers to: the invariant is
checked when control enters `E`, before its commands, and it reads the copy, so the copy runs in a
new entry block. -/

/--
info: program Core;

procedure invariantAtEntry (x : int, out r : int)
cfg $inputCopy {
  $inputCopy: {
    var $copy$x : int := x;
    goto E;
  }
  E: {
    assert [inv]: $copy$x == 0;
    $copy$x := 1;
    r := $copy$x;
    return;
  }
};

type check ok
-/
#guard_msgs in
#eval reportCopied <| mkProgOfBody "invariantAtEntry" [("x", .int)] [("r", .int)]
  { cfg := { entry := "E", blocks := [("E", blk [setI "x" 1, setV "r" "x"] fin)] },
    handlers := [],
    invariants := [{ header := "E",
                     invariants := [("inv", .eq Core.coreLoc (mkFvar "x") (intLit 0))] }] }

/-! ## Which inputs are copied

Only an input that the body assigns and that is not an output is copied: `y` is
only read, and `z` is also an output, which a Core body may assign. -/

/--
info: program Core;

procedure selective (x : int, y : int, inout z : int)
cfg E {
  E: {
    var $copy$x : int := x;
    $copy$x := y;
    z := $copy$x;
    return;
  }
};

type check ok
-/
#guard_msgs in
#eval reportCopied <| mkProg "selective" [("x", .int), ("y", .int), ("z", .int)] [("z", .int)] "E"
  [("E", blk [setV "x" "y", setV "z" "x"] fin)]

/-! ## Names of the copies

A copy's name has the reserved prefix `$copy$`, so it is none of the names in
use. -/

/-! Both inputs are assigned, and the second one is named `x$in`: the copies are
`$copy$x` and `$copy$x$in`. -/

/--
info: program Core;

procedure inputTaken (x : int, x$in : int, out r : int)
cfg E {
  E: {
    var $copy$x : int := x;
    var $copy$x$in : int := x$in;
    $copy$x := 1;
    $copy$x$in := 2;
    r := $copy$x;
    return;
  }
};

type check ok
-/
#guard_msgs in
#eval reportCopied <| mkProg "inputTaken" [("x", .int), ("x$in", .int)] [("r", .int)] "E"
  [("E", blk [setI "x" 1, setI "x$in" 2, setV "r" "x"] fin)]

/-! The body declares a local named `x$in`, which keeps its name. -/

/--
info: program Core;

procedure localTaken (x : int, out r : int)
cfg E {
  E: {
    var $copy$x : int := x;
    var x$in : int := 0;
    $copy$x := x$in;
    r := $copy$x;
    return;
  }
};

type check ok
-/
#guard_msgs in
#eval reportCopied <| mkProg "localTaken" [("x", .int)] [("r", .int)] "E"
  [("E", blk [initI "x$in" 0, setV "x" "x$in", setV "r" "x"] fin)]

/-! An output is named `x$in`, which keeps its name. -/

/--
info: program Core;

procedure outputTaken (x : int, out x$in : int)
cfg E {
  E: {
    var $copy$x : int := x;
    $copy$x := 1;
    x$in := $copy$x;
    return;
  }
};

type check ok
-/
#guard_msgs in
#eval reportCopied <| mkProg "outputTaken" [("x", .int)] [("x$in", .int)] "E"
  [("E", blk [setI "x" 1, setV "x$in" "x"] fin)]

/-! ## Reads at a snapshot label

The body records the snapshot `L` after it assigns its input `x`, so the snapshot records the
copy, and the read `x@L` becomes `$copy$x@L`. The ghost variable `@L$$copy$x` that
`LowerOld.snapshotsPass` gives it shows the renamed read, guarded by the flag `@L$` of the
snapshot. -/

/-- The read of `x` at the snapshot label `l`. -/
def xAt (l : String) : Expr := .read Core.coreLoc (.stateAt (mkFvar "x") (.custom l)) none

/-- A procedure that assigns its input `x`, records the snapshot `l`, assigns `x` again and
asserts that `x` at `l` is `1`. -/
def snapProg (l : String) : UnorderedProgram :=
  mkProg "snap" [("x", .int)] [("r", .int)] "E"
    [("E", blk [setI "x" 1, .snapshot l .empty, setI "x" 2,
      .cmd (.assert "a" (.eq Core.coreLoc (xAt l) (intLit 1)) .empty), setV "r" "x"] fin)]

/--
info: program Core;

procedure snap (x : int, out r : int)
cfg $snapshotsEntry {
  $snapshotsEntry: {
    var |@L$| : bool := false;
    goto E;
  }
  E: {
    var $copy$x : int := x;
    var |@L$$copy$x| : int := $copy$x;
    $copy$x := 1;
    |@L$$copy$x| := $copy$x;
    |@L$| := true;
    $copy$x := 2;
    assert [a]: (if |@L$| then |@L$$copy$x| else $copy$x) == 1;
    r := $copy$x;
    return;
  }
};

type check ok
-/
#guard_msgs in
#eval report (print := true) (snapProg "L") (passes :=
  [CopyAssignedInputs.pass, LowerOld.pass, LowerOld.snapshotsPass, Ordering.pass])

/-! The pass refuses a snapshot label with `$`: the name of the state of `x` at `L$1` would be
`old @L$1$x`, which decodes at its first `$`. -/

/--
info: CopyAssignedInputs: 'snap' has a snapshot label with '$', which the names of the states at snapshot labels do not decode
-/
#guard_msgs in
#eval reportCopied (snapProg "L$1")

/-! ## Handlers

The pass refuses a body whose handlers are not lowered: the handler enters the
entry `E` without a transfer. -/

/--
info: CopyAssignedInputs: exception handlers must be lowered before CopyAssignedInputs
-/
#guard_msgs in
#eval reportCopied <| mkProgOfBody "handled" [("x", .int)] []
  { cfg := { entry := "E", blocks := [("E", blk [setI "x" 1] fin)] },
    handlers := [{ covered := ["E"], catchType := none, binder := "e",
                   target := "E", md := .empty }] }

/-! ## Without the pass

The translation to Core refuses a procedure that assigns an input. -/

/--
info: translation error: procedure 'skipped' assigns its input 'x': the CopyAssignedInputs pass must run before Core
-/
#guard_msgs in
#eval report <| mkProg "skipped" [("x", .int)] [("r", .int)] "E"
  [("E", blk [setI "x" 1, setV "r" "x"] fin)]

/-! A postcondition reads the assigned input `x` at entry: it is unchanged, since
the body no longer assigns `x`. -/

/--
info: program Core;

procedure post (x : int, out r : int)
spec {
  ensures [rx]: r == x;
  } cfg E {
  E: {
    var $copy$x : int := x;
    $copy$x := 1;
    r := $copy$x;
    return;
  }
};

type check ok
-/
#guard_msgs in
#eval reportCopied
  { composites := [], procedures := [
      { name := "post", inputs := [(idn "x", mono .int)], outputs := [(idn "r", mono .int)],
        throws := none, ensures := [{ label := "rx", cond := .eq Core.coreLoc (mkFvar "r") (mkFvar "x") }],
        body := some { handlers := [], cfg := { entry := "E", blocks :=
          [("E", blk [setI "x" 1, setV "r" "x"] fin)] } } }] }

end Cortex.CopyAssignedInputsTest

end
