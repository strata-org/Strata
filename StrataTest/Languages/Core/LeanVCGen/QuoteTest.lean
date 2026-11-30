/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import Strata.Languages.Core.Monadic.LeanVCGen.Quote
import Strata.Languages.Core
import Strata.Languages.Core.DDMTransform.Translate
import Strata.Examples.EmbeddedData
import StrataDDM.Elab
import StrataDDM.BuiltinDialects.Init
import StrataTest.Languages.Core.Monadic.ExecTest

/-! # Round trip of the quotation of Core programs

`quoteChecked` quotes a program and evaluates the quotation back; the tests require the result to
equal the program. They cover every shipped `Examples/*.core.st` program after translation and
type checking (`Strata.Core.typeCheck`), and the programs of the monadic verification and
execution tests (`ExecTest`) and three small programs (`pIncr`, `countUp`, `twin`), whose loops
and CFG bodies the examples do not all have. The two examples that are type errors by design are rejected by the type checker and not
quoted.
-/

namespace Core.Monadic.Verif.Test

open Core Core.Monadic.Exec.Test Imperative

/-- The body of `incr`: `y := x + 1`. -/
def incrBody : List Statement := [setS "y" (bin intAddOp (fv "x") (iC 1))]

/-- `incr(x) returns (y) requires x >= 0 ensures y > 0 { y := x + 1 }`. -/
def pIncr : Program := { decls := [mkProc "incr" (.structured incrBody false)
  (pre := [("nonneg", chkE (bin intGeOp (fv "x") (iC 0)))])
  (post := [("pos", chkE (bin intGtOp (fv "y") (iC 0)))])] }

/-- The body of the loop of `countUp`: `i := i + 1`. -/
def countBody : List Statement := [setS "i" (bin intAddOp (fv "i") (iC 1))]

/-- `while (i < n) { i := i + 1 }; assert [done] i == n`. -/
def countUp : List Statement :=
  [.loop (.det (bin intLtOp (fv "i") (fv "n"))) none [] countBody #[],
   Statement.assert "done" (.eq default (fv "i") (fv "n")) #[]]

/-- The guard of `twin`: `x < 10`. -/
def twinGuard : ExprOrNondet Expression := .det (bin intLtOp (fv "x") (iC 10))

/-- The body of `twin`: `x := x + 1; y := y + 1`. -/
def twinBody : List Statement :=
  [setS "x" (bin intAddOp (fv "x") (iC 1)), setS "y" (bin intAddOp (fv "y") (iC 1))]

/-- `while (x < 10) { x := x + 1; y := y + 1 }`. -/
def twin : Statement := .loop twinGuard none [] twinBody #[]

end Core.Monadic.Verif.Test

namespace Core.Monadic.LeanVCGen.QuoteTest

open Lean Core.Monadic.LeanVCGen

/-- The shipped example `name`, parsed, translated and type-checked. -/
def loadExample (name : String) : IO (Except String Core.Program) := do
  let some (_, src) := embeddedExampleFiles.find? (·.1 == name)
    | throw (IO.userError s!"no embedded example {name}")
  let dialects :=
    StrataDDM.Elab.LoadedDialects.ofDialects! #[StrataDDM.initDialect, _root_.Strata.Core]
  let header := "program Core;"
  let body := if src.startsWith header then (src.drop header.length).toString else src
  let ddm ← StrataDDM.Elab.parseStrataProgramFromDialect dialects "Core"
    (StrataDDM.Parser.stringInputContext ⟨name⟩ body)
  let (p, errs) := Strata.TransM.run Inhabited.default (Strata.translateProgram ddm)
  unless errs.isEmpty do return .error s!"translation errors: {errs.size}"
  return match Strata.Core.typeCheck .quiet p with
    | .ok q => .ok q
    | .error _ => .error "type error"

/-- The `.core.st` files among the embedded examples. -/
def coreExamples : List String :=
  (embeddedExampleFiles.toList.map (·.1)).filter fun n =>
    n.endsWith ".core.st" && !n.contains '/'

/-- The number of `Expr` nodes of `e`, counted as a tree (shared subterms counted at every
occurrence). -/
partial def treeSize : Expr → Nat
  | .app f a => treeSize f + treeSize a + 1
  | .lam _ t b _ | .forallE _ t b _ => treeSize t + treeSize b + 1
  | .letE _ t v b _ => treeSize t + treeSize v + treeSize b + 1
  | .mdata _ e | .proj _ _ e => treeSize e + 1
  | _ => 1

/-- Run the round trip on `p` over the current environment: `ok`, or the error. -/
def roundTripReport (p : Core.Program) : MetaM String := do
  match ← quoteChecked (← getEnv) p with
  | .ok _ => return "ok"
  | .error m => return m

/-- A procedure `name` whose body is the statement list `ss`. -/
def procOf (name : String) (ss : List Core.Statement) : Core.Program :=
  { decls := [Core.Monadic.Exec.Test.mkProc name (.structured ss false)] }

/--
info: AxiomRelevancePaths.core.st: ok
CFGLoopFree.core.st: ok
CFGNondet.core.st: ok
CFGSimple.core.st: ok
CSEPathSplits.core.st: ok
DoubleTwice.core.st: ok
HeapReasoning.core.st: ok
IrrelevantAxioms.core.st: ok
LoopSimple.core.st: ok
ProcedureTypeError.core.st: type error
SafeBvOps.core.st: ok
SarifTest.core.st: ok
SimpleProc.core.st: ok
TwoLoops.core.st: ok
TypeError.core.st: type error
-/
#guard_msgs in
#eval show MetaM Unit from do
  for n in coreExamples do
    match ← loadExample n with
    | .ok p => IO.println s!"{n}: {← roundTripReport p}"
    | .error m => IO.println s!"{n}: {m}"

open Core.Monadic.Verif.Test Core.Monadic.Exec.Test in
/--
info: pIncr: ok
countUp: ok
twin: ok
p0: ok
pInc: ok
pBad: ok
pLoop: ok
pPost: ok
pCfg: ok
pNeg: ok
pDown: ok
-/
#guard_msgs in
#eval show MetaM Unit from do
  let ps : List (String × Core.Program) :=
    [("pIncr", pIncr), ("countUp", procOf "countUp" countUp), ("twin", procOf "twin" [twin]),
     ("p0", p0), ("pInc", pInc), ("pBad", pBad), ("pLoop", pLoop), ("pPost", pPost),
     ("pCfg", pCfg), ("pNeg", pNeg), ("pDown", pDown)]
  for (n, p) in ps do
    IO.println s!"{n}: {← roundTripReport p}"

open Core.Monadic.Exec.Test in
/-- `pIncr` with the label of its precondition changed. -/
def pIncrRelabelled : Core.Program :=
  { decls := [mkProc "incr" (.structured Core.Monadic.Verif.Test.incrBody false)
    (pre := [("nonneg'", chkE (bin Core.intGeOp (fv "x") (iC 0)))])
    (post := [("pos", chkE (bin Core.intGtOp (fv "y") (iC 0)))])] }

-- The comparison of the round trip distinguishes programs that differ in one label.
#guard pIncrRelabelled != Core.Monadic.Verif.Test.pIncr

/-- info: quote: round trip mismatch -/
#guard_msgs in
#eval show MetaM Unit from do
  match ← roundTrip (← getEnv) pIncrRelabelled (toExpr Core.Monadic.Verif.Test.pIncr) with
  | .ok () => IO.println "ok"
  | .error m => IO.println m

open Core.Monadic.Exec.Test in
/-- `pIncr` with `n` preconditions: its quotation nests the precondition list `n` levels deep. -/
def pIncrManyPre (n : Nat) : Core.Program :=
  { decls := [mkProc "incr" (.structured Core.Monadic.Verif.Test.incrBody false)
    (pre := (List.range n).map fun i => (s!"p{i}", chkE (bin Core.intGeOp (fv "x") (iC 0))))
    (post := [("pos", chkE (bin Core.intGtOp (fv "y") (iC 0)))])] }

-- A quotation nested deeper than the default recursion depth limit round-trips.
/-- info: pIncrManyPre 3000: ok -/
#guard_msgs in
#eval show MetaM Unit from do
  IO.println s!"pIncrManyPre 3000: {← roundTripReport (pIncrManyPre 3000)}"

-- The quotation of `pIncr` is headed by the constructor `Core.Program.mk`.
#guard (toExpr Core.Monadic.Verif.Test.pIncr).isAppOfArity ``Core.Program.mk 2

end Core.Monadic.LeanVCGen.QuoteTest
