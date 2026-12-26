/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import StrataTest.Languages.Cortex.HandBuilt

/-!
# Cortex to Core, on hand-built programs

Each test builds a one-procedure Cortex program by hand and prints what
`ToCore.programToCore` makes of it. Hand-built programs reach control flow and
declaration placements that Laurel does not produce.
-/

meta section

namespace Cortex.ToCoreCFGTest

open Imperative Lambda Cortex.HandBuilt

/-! ## Irreducible control flow

The entry branches into either block of the cycle `A ⇄ B`, so the cycle has two
entries. The translation keeps the cycle, block for block. -/

/--
info: program Core;

procedure irreducible (c : bool, out r : int)
cfg E {
  E: {
    branch (c) goto A else goto B;
  }
  A: {
    r := 1;
    goto B;
  }
  B: {
    r := 2;
    branch (c) goto A else goto X;
  }
  X: {
    return;
  }
};

type check ok
-/
#guard_msgs in
#eval report (print := true) <| mkProg "irreducible" [("c", .bool)] [("r", .int)] "E"
  [("E", blk [] (br "c" "A" "B")), ("A", blk [setI "r" 1] (.jump "B")),
   ("B", blk [setI "r" 2] (br "c" "A" "X")), ("X", blk [] fin)]

/-! ## A declaration in a loop body

Block `B` is on the cycle `H ⇄ B` and declares `t`. Core's CFG type checker
rejects a declaration on a cycle. -/

/--
info: type check: Procedure 'loopInit': [loopInit]: a CFG-local is declared in a block that lies on a cycle; a loop-carried declaration would be re-initialized on re-entry.
-/
#guard_msgs in
#eval report <| mkProg "loopInit" [("c", .bool)] [("r", .int)] "E"
  [("E", blk [] (.jump "H")), ("H", blk [] (br "c" "B" "X")),
   ("B", blk [initI "t" 0, setV "r" "t"] (.jump "H")), ("X", blk [] fin)]

/-! ## A dead block

No transfer reaches block `D`, which reads the local `t` of the entry block. The
translation maps `D` like any other block, and Core's CFG type checker rejects it,
since an unreachable block sees no other block's locals; a note names `D`.
`PruneUnreachable` drops `D`. -/

def deadBlock : UnorderedProgram := mkProg "dead" [] [("r", .int)] "E"
  [("E", blk [initI "t" 0, setV "r" "t"] fin), ("D", blk [setV "r" "t"] (.jump "E"))]

/--
info: program Core;

procedure dead (out r : int)
cfg E {
  E: {
    var t : int := 0;
    r := t;
    return;
  }
  D: {
    r := t;
    goto E;
  }
};

type check: Procedure 'dead': [r := t] No free variables are allowed here!
Free Variables: [t]
note: block "D" is not reachable from the entry block "E", so it cannot use "t", a local declared in block "E".
-/
#guard_msgs in
#eval report (print := true) deadBlock

/--
info: program Core;

procedure dead (out r : int)
cfg E {
  E: {
    var t : int := 0;
    r := t;
    return;
  }
};

type check ok
-/
#guard_msgs in
#eval report (passes := [PruneUnreachable.pass, Ordering.pass]) (print := true) deadBlock

/-! `PruneUnreachable` refuses a body whose handlers are not lowered: block `H`
is entered through the handler table only. -/

/--
info: PruneUnreachable: exception handlers must be lowered before PruneUnreachable
-/
#guard_msgs in
#eval report (passes := [PruneUnreachable.pass, Ordering.pass]) <| mkProgOfBody "handled" [] []
  { cfg := { entry := "E", blocks := [("E", blk [] fin), ("H", blk [] fin)] },
    handlers := [{ covered := ["E"], catchType := none, binder := "e",
                   target := "H", md := .empty }] }

/-! ## Constrained types in a procedure's contract

`LowerCTE` replaces each constrained type by its base type everywhere a program mentions
it, a precondition's and a postcondition's condition included, so no annotation of a
constrained type reaches Core, which declares no such type. -/

/-- A program with the constrained type `int32` and a procedure whose precondition and
postcondition annotate a parameter with `int32`. -/
def constrainedContract : UnorderedProgram :=
  { composites := [],
    constrained := [{ name := "int32", base := mono .int, binder := idn "$v",
                      constraint := mkCall "Int.Le" [intLit 0, mkFvar "$v"] }],
    procedures := [
      { name := "keep", inputs := [(idn "x", mono (.tcons "int32" []))],
        outputs := [(idn "r", mono (.tcons "int32" []))], throws := none,
        requires := [{ cond := mkCall "Int.Le"
                         [intLit 0, .read Core.coreLoc (.var (idn "x")) (some (.tcons "int32" []))] }],
        ensures := [{ label := "kept",
                      cond := .eq Core.coreLoc (.read Core.coreLoc (.var (idn "r")) (some (.tcons "int32" [])))
                        (.read Core.coreLoc (.var (idn "x")) (some (.tcons "int32" []))) }],
        body := some { handlers := [],
                       cfg := { entry := "E", blocks := [("E", blk [setV "r" "x"] fin)] } } }] }

/--
info: type check ok
-/
#guard_msgs in
#eval report (passes := [LowerCTE.pass, Ordering.pass]) constrainedContract

/-! ## Axioms of functions without a body

The axioms come after the program's last function, so an axiom may mention a function declared
after the function it belongs to. -/

/-- Two constants `f` and `g` without a body, in that order, where `f` has the axiom `f == g`. -/
def forwardAxiom : UnorderedProgram :=
  { composites := [],
    functions := [LowerCompositesRef.opaqueFunc "f" [] .int
        (axioms := [.eq Core.coreLoc (mkOp "f") (mkOp "g")]),
      LowerCompositesRef.opaqueFunc "g" [] .int],
    procedures := [] }

/--
info: type check ok
-/
#guard_msgs in
#eval report forwardAxiom

end Cortex.ToCoreCFGTest

end
