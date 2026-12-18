/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core.InterpreterReplay
meta import Strata.Languages.Core.InterpreterEval

/-! # A call's requires and ensures clauses act as an assertion followed by an assumption

A call that runs its callee's body emits each precondition as an assertion, the caller's
obligation, then as an assumption, which the body relies on; and each postcondition as an
assertion, the callee's obligation, then as an assumption, which the caller relies on.

`G(y : int)` requires `gpre: y > 0` and its body asserts `inner: y > 0`.  On the call `G(-1)`,
the enforcing replay finds the precondition failing at the call, but the body's assertion is
not refuted: it comes after the assumption of `gpre`, which is false.  Symmetrically, `H(out r)`
ensures `hpost: r > 0` but sets `r := -1`; the caller's assertion `after: r > 0` is not
refuted, while `hpost` is.  An abstract callee `Q(x)` with a free precondition `x > 0` makes
the call assume it, so an assertion after `call Q(-1)` that needs `x > 0` is not refuted.  The
tests also show the events each call emits, in order, clause by clause, for free clauses and an
abstract callee, and the metadata each event carries. -/

meta section

namespace CallContractTraceTest

open Core Lambda Imperative

private def id (name : String) : CoreIdent := ⟨name, ()⟩
private def int (n : Int) : Expression.Expr := .intConst default n
private def md : MetaData Expression := #[]
private def gt (a b : Expression.Expr) : Expression.Expr :=
  .app default (.app default intGtOp a) b
private def yVar : Expression.Expr := .read default (id "y") (some .int)
private def rVar : Expression.Expr := .read default (id "r") (some .int)

/-- `G(y : int) requires [gpre]: y > 0 { assert [inner]: y > 0; }`. -/
private def gProc : Procedure := {
  header := { name := id "G", typeArgs := [], inputs := [(id "y", (.int : LMonoTy))],
              outputs := [] }
  spec := { preconditions := [("gpre", { expr := gt yVar (int 0) })], postconditions := [] }
  body := .structured [.cmd (.cmd (.check "inner" (gt yVar (int 0)) md))] false }

/-- `H(out r : int) ensures [hpost]: r > 0 { r := -1; }`. -/
private def hProc : Procedure := {
  header := { name := id "H", typeArgs := [], inputs := [],
              outputs := [(id "r", (.int : LMonoTy))] }
  spec := { preconditions := [], postconditions := [("hpost", { expr := gt rVar (int 0) })] }
  body := .structured [.cmd (.cmd (.set (id "r") (.det (int (-1))) md))] false }

private def xVar : Expression.Expr := .read default (id "x") (some .int)

/-- The abstract `Q(x : int) free requires [qpre]: x > 0;`. -/
private def qProc : Procedure := {
  header := { name := id "Q", typeArgs := [], inputs := [(id "x", (.int : LMonoTy))],
              outputs := [] }
  spec := { preconditions := [("qpre", { expr := gt xVar (int 0), attr := .Free })],
            postconditions := [] }
  body := .abstract }

/-- `T(y : int) requires [ta]: y > 0; requires [tb]: y > 1; { }`: two preconditions, the second
    one stronger. -/
private def tProc : Procedure := {
  header := { name := id "T", typeArgs := [], inputs := [(id "y", (.int : LMonoTy))],
              outputs := [] }
  spec := { preconditions :=
              [("ta", { expr := gt yVar (int 0) }), ("tb", { expr := gt yVar (int 1) })],
            postconditions := [] }
  body := .structured [] false }

/-- `FR(y : int) free requires [frpre]: y > 0 { assert [frinner]: y > 0; }`. -/
private def frProc : Procedure := {
  header := { name := id "FR", typeArgs := [], inputs := [(id "y", (.int : LMonoTy))],
              outputs := [] }
  spec := { preconditions := [("frpre", { expr := gt yVar (int 0), attr := .Free })],
            postconditions := [] }
  body := .structured [.cmd (.cmd (.check "frinner" (gt yVar (int 0)) md))] false }

/-- `FE(out r : int) free ensures [fepost]: r > 0 { r := -1; }`. -/
private def feProc : Procedure := {
  header := { name := id "FE", typeArgs := [], inputs := [],
              outputs := [(id "r", (.int : LMonoTy))] }
  spec := { preconditions := [],
            postconditions := [("fepost", { expr := gt rVar (int 0), attr := .Free })] }
  body := .structured [.cmd (.cmd (.set (id "r") (.det (int (-1))) md))] false }

/-- The abstract `A(y : int) requires [apre]: y > 0; ensures [apost]: y > 1;`. -/
private def aProc : Procedure := {
  header := { name := id "A", typeArgs := [], inputs := [(id "y", (.int : LMonoTy))],
              outputs := [] }
  spec := { preconditions := [("apre", { expr := gt yVar (int 0) })],
            postconditions := [("apost", { expr := gt yVar (int 1) })] }
  body := .abstract }

/-- Provenance of the clauses of `M` and of a call of it. -/
private def clauseProv : Strata.Provenance :=
  .loc (Strata.Uri.file "clause.core.st") Strata.SourceRange.none
private def callProv : Strata.Provenance :=
  .loc (Strata.Uri.file "call.core.st") Strata.SourceRange.none
private def clauseMd : MetaData Expression := MetaData.ofProvenance clauseProv
private def callMd : MetaData Expression := MetaData.ofProvenance callProv

/-- `M(y : int) requires [mpre]: y > 0; ensures [mpost]: y > 0; { }`, each clause at
    `clauseProv`, and the abstract `MA` with the same contract. -/
private def mProc : Procedure := {
  header := { name := id "M", typeArgs := [], inputs := [(id "y", (.int : LMonoTy))],
              outputs := [] }
  spec := { preconditions := [("mpre", { expr := gt yVar (int 0), md := clauseMd })],
            postconditions := [("mpost", { expr := gt yVar (int 0), md := clauseMd })] }
  body := .structured [] false }
private def maProc : Procedure :=
  { mProc with header := { mProc.header with name := id "MA" }, body := .abstract }

/-- Procedure environment resolving `G`, `H`, `Q`, `T`, `FR`, `FE`, `A`, `M` and `MA`. -/
private def piEnv : String → Option Procedure :=
  fun n => if n == "G" then some gProc else if n == "H" then some hProc
    else if n == "Q" then some qProc else if n == "T" then some tProc
    else if n == "FR" then some frProc else if n == "FE" then some feProc
    else if n == "A" then some aProc else if n == "M" then some mProc
    else if n == "MA" then some maProc else none

/-- `call n(v)`, with call metadata `cmd`. -/
private def callIn (n : String) (v : Int) (cmd : MetaData Expression := #[]) : Statement :=
  .cmd (CmdExt.call n none [.inArg (int v)] cmd)

/-- `call G(v)`. -/
private def callG (v : Int) : Statement := .cmd (CmdExt.call "G" none [.inArg (int v)] md)

/-- `call H(out r); assert [after]: r > 0`. -/
private def callHThenAssert : List Statement :=
  [.cmd (CmdExt.call "H" none [.outArg (id "r")] md),
   .cmd (.cmd (.check "after" (gt rVar (int 0)) md))]

/-- `call Q(-1); assert [afterQ]: -1 > 0`. -/
private def callQThenAssert : List Statement :=
  [.cmd (CmdExt.call "Q" none [.inArg (int (-1))] md),
   .cmd (.cmd (.check "afterQ" (gt (int (-1)) (int 0)) md))]

/-- Caller environment: `r` is defined before the call. -/
private def callerEnv : IEnv Expression :=
  .ofStore (fun n => if n == id "r" then some (int 0) else none) Core.Factory

private def target (label : String) : AssertId Expression := { label := label, md := md }

/-- The enforcing replay of the statements `ss` at fuel 100, targeting `label`: assumptions are
    checked, so an assertion after a false assumption is not reached. -/
private def enforcedRun (ss : List Statement) (label : String) :=
  runReplayRun (runCoreInterp (m := ReplayM Expression) piEnv 100 (.stmts ss callerEnv))
    { oracleConfig := .strict, interruptOn := enforceInterrupt (target label) 100 } []

/-- Whether the enforcing replay of `ss` reports the assertion `label` as failing. -/
private def refutes (ss : List Statement) (label : String) : Bool :=
  (runReplay (runCoreInterp (m := ReplayM Expression) piEnv 100 (.stmts ss callerEnv))
      { oracleConfig := .strict, interruptOn := enforceInterrupt (target label) 100 }
      (assertFailureHalt (target label) 100) []).1 == .genuine

/-- The kind and label of each event of a run, in order. -/
private def eventsOf (ss : List Statement) (label : String) : List (String × String) :=
  (enforcedRun ss label).2.traceRev.reverse.map fun
    | .assert a => ("assert", a.label)
    | .check a => ("check", a.label)
    | .assume a => ("assume", a.label)
    | .cover a => ("cover", a.label)

/-! ## Preconditions -/

-- `G(-1)` fails its precondition at the call.
#guard refutes [callG (-1)] "gpre"

-- The body's assertion relies on the precondition, assumed after it is checked.
#guard !refutes [callG (-1)] "inner"

-- The precondition is checked, then assumed; the replay stops at the false assumption.
#guard eventsOf [callG (-1)] "inner" == [("check", "gpre"), ("assume", "gpre")]

-- When the precondition holds, the body runs after its assumption.
#guard eventsOf [callG 1] "inner" ==
  [("check", "gpre"), ("assume", "gpre"), ("check", "inner")]

/-! ## Postconditions -/

-- `H` fails its postcondition.
#guard refutes callHThenAssert "hpost"

-- The caller's assertion relies on the postcondition, assumed after it is checked.
#guard !refutes callHThenAssert "after"

-- The postcondition is checked, then assumed; the replay stops at the false assumption.
#guard eventsOf callHThenAssert "after" == [("check", "hpost"), ("assume", "hpost")]

/-! ## Clause by clause

Each precondition is checked, then assumed, before the next one: a later precondition is
checked under the earlier ones. -/

-- `T(0)` breaks `ta`: the run stops at its assumption, so `tb` is not refuted.
#guard eventsOf [callIn "T" 0] "tb" == [("check", "ta"), ("assume", "ta")]
#guard !refutes [callIn "T" 0] "tb"

-- `T(1)` keeps `ta` and breaks `tb`, which is refuted after `ta`'s assumption.
#guard refutes [callIn "T" 1] "tb"
#guard eventsOf [callIn "T" 1] "tb" == [("check", "ta"), ("assume", "ta"), ("check", "tb")]

/-! ## Free clauses and an abstract callee -/

-- A free precondition of a callee whose body runs is only assumed: the body relies on it.
#guard eventsOf [callIn "FR" (-1)] "frinner" == [("assume", "frpre")]
#guard !refutes [callIn "FR" (-1)] "frinner"

-- A free postcondition of a callee whose body runs is only assumed: the caller relies on it.
#guard eventsOf [.cmd (CmdExt.call "FE" none [.outArg (id "r")] md),
    .cmd (.cmd (.check "afterFE" (gt rVar (int 0)) md))] "afterFE" == [("assume", "fepost")]

-- An abstract callee's precondition is checked, then assumed, then its postcondition assumed.
#guard eventsOf [callIn "A" 1] "apre" ==
  [("check", "apre"), ("assume", "apre"), ("assume", "apost")]

/-! ## Metadata

A precondition's assertion has the call site as its primary provenance and its assumption the
clause's own; a postcondition's assertion has the clause's, and its assumption the call site's,
as has a postcondition assumption of an abstract callee. -/

/-- The kind, label and primary provenance of each event of a run. -/
private def eventsMdOf (ss : List Statement) :
    List (String × String × Option Strata.Provenance) :=
  (enforcedRun ss "none").2.traceRev.reverse.map fun
    | .assert a => ("assert", a.label, getProvenance a.metadata)
    | .check a => ("check", a.label, getProvenance a.metadata)
    | .assume a => ("assume", a.label, getProvenance a.metadata)
    | .cover a => ("cover", a.label, getProvenance a.metadata)

#guard eventsMdOf [callIn "M" 1 callMd] ==
  [("check", "mpre", some callProv), ("assume", "mpre", some clauseProv),
   ("check", "mpost", some clauseProv), ("assume", "mpost", some callProv)]

#guard eventsMdOf [callIn "MA" 1 callMd] ==
  [("check", "mpre", some callProv), ("assume", "mpre", some clauseProv),
   ("assume", "mpost", some callProv)]

/-! ## Concrete evaluation that collects failures

Collecting failed assertions while enforcing assumptions stops at the first precondition a call
breaks: the call assumes it after checking it, so the run's later events, inside the callee and
after the call, are on no run of the program and are not collected. -/

/-- The labels of the assertion failures a collect/enforce `EvalM` run of `ss` collects, oldest
    first, and whether the run ended normally. -/
private def collected (ss : List Statement) : List String × Bool :=
  let (res, st) := runCoreEvalWith piEnv
    { fuel := 100, assertPolicy := .collect, assumePolicy := .enforce } 100 (.stmts ss callerEnv)
  (st.assertFailures.reverse.map (·.1), res matches .ok _)

-- `G(-1)` breaks `gpre`, which is collected; the run stops at its assumption, so `G`'s `inner`
-- and the caller's false `later` are not collected.
#guard collected [callG (-1), .cmd (.cmd (.check "later" (gt (int 0) (int 1)) md))] ==
  (["gpre"], false)

-- When the call keeps its precondition, the run goes on and collects `later`.
#guard collected [callG 1, .cmd (.cmd (.check "later" (gt (int 0) (int 1)) md))] ==
  (["later"], true)

/-! ## A free precondition of an abstract callee -/

-- The call assumes `Q`'s free precondition, which is never checked: a run on which it is false
-- stops at the call, so the assertion after it, false on that run, is not refuted.
#guard !refutes callQThenAssert "afterQ"

-- The free precondition is only assumed.
#guard eventsOf callQThenAssert "afterQ" == [("assume", "qpre")]

end CallContractTraceTest

end -- meta section
