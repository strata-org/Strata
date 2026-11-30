/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import Strata.Languages.Core.Monadic
import StrataTest.Languages.Core.Monadic.ExecTest

/-! # Tests of the compositional monadic semantics against the machine

Each test runs a configuration over the executable runtime with the compositional semantics
(`cdenote`) and with the machine (`denote`), from a start store binding named variables to `0`,
and checks that the two runs have the same outcome, the same trace labels and the same values of
named variables, and that these are the expected ones. The `example`s state the agreement of the
two semantics on the same programs as instances of `cdenote_eq_denote`.
-/

namespace Core.Monadic.Compositional.Test

open Core Core.Monadic.Exec Core.Monadic.Exec.Test
open Imperative hiding CallMode
open Imperative.Monadic
  Strata.Semantics.Monadic

/-- The compositional run of the configuration `c` of `main` in body mode. -/
def crun (p : Program) (c : MAnyConfig Expression ExecRuntime Command)
    (ω : Oracle Expression ExecRuntime := ω0) : Res :=
  cdenote ExecRuntime p.findProcByString? .body chk "main" c (MState.init ω)

/-- The machine run of the configuration `c` of `main` in body mode. -/
def drun (p : Program) (c : MAnyConfig Expression ExecRuntime Command)
    (ω : Oracle Expression ExecRuntime := ω0) : Res :=
  denote ExecRuntime p.findProcByString? .body chk "main" c (MState.init ω)

/-- The configuration running the statement `s` from a store binding `ns`. -/
def sc (s : Statement) (ns : List String) : MAnyConfig Expression ExecRuntime Command :=
  .stmt (.stmt s (ρWith ns))

/-- The configuration running the CFG `g` from its entry, from a store binding `ns`. -/
def cc (g : Imperative.DetCFG Expression Command) (ns : List String) :
    MAnyConfig Expression ExecRuntime Command :=
  .cfg (.atBlock g g.entry (ρWith ns))

/-- The two runs agree on the outcome, the trace labels and the values of `ns`, and the
    compositional run has the outcome `t` and the values `vs`. -/
def agree (p : Program) (c : MAnyConfig Expression ExecRuntime Command) (ns : List String)
    (t : String) (vs : List (Option Int)) : Bool :=
  let r := crun p c
  let r' := drun p c
  tag r == tag r' && labels r == labels r' && ns.map (intOf r) == ns.map (intOf r') &&
    tag r == t && ns.map (intOf r) == vs

/-- `i < j` on integers. -/
def lt (a b : Expression.Expr) : Expression.Expr := bin intLtOp a b

/-! ## Loops -/

/-- `while (x < 3) { x := x + 1 }`. -/
def wLoop : Statement := .loop (.det (lt (fv "x") (iC 3))) none [] [setS "x" (bin intAddOp (fv "x")
    (iC 1))] #[]

-- L1: the loop runs three times.
#guard agree p0 (sc wLoop ["x"]) ["x"] "normal" [some 3]

/-- `while (x < 3) { assert [inv] x < 2; x := x + 1 }`: the assertion fails at `x = 2`. -/
def wFail : Statement := .loop (.det (lt (fv "x") (iC 3)))
  none [] [Statement.assert "inv" (lt (fv "x") (iC 2)) #[], setS "x" (bin intAddOp (fv "x") (iC 1))]
  #[]

-- L2: the run fails at the third assertion, with the same trace.
#guard agree p0 (sc wFail ["x"]) ["x"] "failed" [none] &&
  labels (crun p0 (sc wFail ["x"])) == ["inv", "inv", "inv"]

/-- A nondeterministic loop whose oracle branch is `false` everywhere. -/
def wNondet : Statement := .loop .nondet none [] [setS "x" (iC 7)] #[]

-- L3: the loop does not iterate.
#guard agree p0 (sc wNondet ["x"]) ["x"] "normal" [some 0]

/-- `while (true) {}`. -/
def wSpin : Statement := .loop (.det (bC true)) none [] [] #[]

-- L4: both semantics diverge.
example : crun p0 (sc wSpin []) = drun p0 (sc wSpin []) :=
  congrFun (cdenote_eq_denote ExecRuntime p0.findProcByString? .body chk "main" _) _

/-! ## Nested blocks with exits -/

/-- `o: { i: { x := 1; exit o; x := 2 }; x := 3 }`. -/
def bOuter : Statement := .block "o" [.block "i" [setS "x" (iC 1), .exit "o" #[], setS "x" (iC 2)]
  #[], setS "x" (iC 3)] #[]

-- B1: the exit leaves both blocks.
#guard agree p0 (sc bOuter ["x"]) ["x"] "normal" [some 1]

/-- `o: { i: { x := 1; exit i; x := 2 }; x := x + 10 }`. -/
def bInner : Statement := .block "o" [.block "i" [setS "x" (iC 1), .exit "i" #[], setS "x" (iC 2)]
  #[], setS "x" (bin intAddOp (fv "x") (iC 10))] #[]

-- B2: the exit leaves the inner block only.
#guard agree p0 (sc bInner ["x"]) ["x"] "normal" [some 11]

/-- `o: { while (true) { exit o } }`: an exit ends a loop. -/
def bLoopExit : Statement := .block "o" [.loop (.det (bC true)) none [] [.exit "o" #[]] #[]] #[]

-- B3: the loop ends through the exit.
#guard agree p0 (sc bLoopExit ["x"]) ["x"] "normal" [some 0]

-- B4: an exit to no enclosing block exits the run.
#guard agree p0 (sc (.block "o" [.exit "l" #[]] #[]) []) [] "exiting l" []

/-! ## A recursive procedure -/

/-- `sum(x) returns (y)`: `y := 0` if `x < 1`, and `y := sum(x - 1) + x` otherwise. -/
def pSum : Program := { decls := [mkProc "sum" (.structured [
  .ite (.det (lt (fv "x") (iC 1))) [setS "y" (iC 0)]
    [initI "t" (iC 0),
     Statement.call "sum" none [.inArg (bin intSubOp (fv "x") (iC 1)), .outArg (v "t")] #[],
     setS "y" (bin intAddOp (fv "t") (fv "x"))] #[]] false)] }

-- R1: `sum(4) = 10`, through five nested calls.
#guard agree pSum (sc (caller "sum" 4) ["r"]) ["r"] "normal" [some 10]

/-- `spin(x) returns (y)`: `y := spin(x)`, which never returns. -/
def pSpin : Program := { decls := [mkProc "spin" (.structured [
  Statement.call "spin" none [.inArg (fv "x"), .outArg (v "y")] #[]] false)] }

-- R2: both semantics diverge on unbounded recursion.
example : crun pSpin (sc (caller "spin" 0) ["r"]) = drun pSpin (sc (caller "spin" 0) ["r"]) :=
  congrFun (cdenote_eq_denote ExecRuntime pSpin.findProcByString? .body chk "main" _) _

/-! ## CFG bodies -/

/-- A goto loop: `h` tests `x < 3`, `b` increments `x` and jumps back to `h`, `e` finishes. -/
def gLoop : Imperative.DetCFG Expression Command := { entry := "h", blocks := [
  ("h", { cmds := [], transfer := .condGoto (lt (fv "x") (iC 3)) "b" "e" #[] }),
  ("b", { cmds := [.cmd (.set (v "x") (.det (bin intAddOp (fv "x") (iC 1))) #[])],
          transfer := .goto "h" }),
  ("e", { cmds := [], transfer := .finish #[] })] }

-- G1: the goto loop runs three times at top level.
#guard agree p0 (cc gLoop ["x"]) ["x"] "normal" [some 3]

/-- `f(x) returns (y)`, a CFG that calls the structured `inc` from `pInc`. -/
def pMixed : Program := { decls := [
  mkProc "inc" (.structured [setS "y" (bin intAddOp (fv "x") (iC 1))] false),
  mkProc "f" (.cfg { entry := "a", blocks := [
    ("a", { cmds := [.call "inc" none [.inArg (bin intAddOp (fv "x") (iC 1)), .outArg (v "y")] #[]],
            transfer := .finish #[] })] } false)] }

-- M1: a structured caller calls the CFG `f`, which calls the structured `inc`: `f(5) = 7`.
#guard agree pMixed (sc (caller "f" 5) ["r"]) ["r"] "normal" [some 7]

/-- A top-level CFG that calls the structured `inc`, then the CFG `f`. -/
def gCalls : Imperative.DetCFG Expression Command := { entry := "a", blocks := [
  ("a", { cmds := [.call "inc" none [.inArg (iC 1), .outArg (v "r")] #[]], transfer := .goto "b" }),
  ("b", { transfer := .finish #[],
          cmds := [.call "f" none [.inArg (fv "r"), .outArg (v "s")] #[]] })] }

-- M2: a CFG caller calls a structured and a CFG callee: `inc(1) = 2`, `f(2) = 4`.
#guard agree pMixed (cc gCalls ["r", "s"]) ["r", "s"] "normal" [some 2, some 4]

-- M3: a CFG callee from the reference program `pCfg` agrees.
#guard agree pCfg (sc (caller "inc" 5) ["r"]) ["r"] "normal" [some 6]

end Core.Monadic.Compositional.Test
