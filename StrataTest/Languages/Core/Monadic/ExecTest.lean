/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import Strata.Languages.Core.Monadic.ExecAgree
import Strata.Languages.Core.Monadic.ExecTransfer
import Strata.Languages.Core.Monadic.ProcedureCorrectness
import Strata.Languages.Core.InterpreterDomainProps
import Strata.Languages.Core.InterpreterEvalSound
import Strata.Languages.Core.FactoryOpsEvalProps.IntEvalProps

/-! # Tests of the executable runtime of Core's monadic semantics

Each test runs a statement with `Core.Monadic.Exec.run` from the empty store over `Core.Factory`
and checks a summary of the result: the outcome, the label of the last trace event, and the
values of named variables. The last tests transfer runs that end with a rejected check to the
reference runtime (`run_transfer_reject`), with the assertion id (label and metadata) of
the rejected check.
-/

namespace Core.Monadic.Exec.Test

open Core Core.Monadic.Exec
open Imperative hiding CallMode
open Imperative.Monadic Strata.Semantics.Monadic

/-- The identifier named `n`. -/
def v (n : String) : CoreIdent := ⟨n, ()⟩

/-- The integer literal `i`. -/
def iC (i : Int) : Expression.Expr := .intConst default i

/-- The Boolean literal `b`. -/
def bC (b : Bool) : Expression.Expr := .boolConst default b

/-- The variable named `n`. -/
def fv (n : String) : Expression.Expr := .read default (v n) none

/-- The binary operator `op` applied to `a` and `b`. -/
def bin (op a b : Expression.Expr) : Expression.Expr := .app default (.app default op a) b

/-- `init n : int := e`. -/
def initI (n : String) (e : Expression.Expr) : Statement := Statement.init (v n) intTy (.det e) #[]

/-- `n := e`. -/
def setS (n : String) (e : Expression.Expr) : Statement := Statement.set (v n) e #[]

/-- The empty start environment over `Core.Factory`. -/
def ρ0 : REnv Expression ExecRuntime := ⟨fun _ => none, Core.Factory⟩

/-- The start environment over `Core.Factory` binding each named variable to `0`. A run reads
    these variables at its end: variables declared inside a block are dropped when it ends. -/
def ρWith (ns : List String) : REnv Expression ExecRuntime :=
  ⟨fun x => if ns.any (fun n => v n == x) then some (iC 0) else none, Core.Factory⟩

/-- The oracle with value `w` and branch `b` everywhere. -/
def orc (w : Expression.Expr) (b : Bool) : Oracle Expression ExecRuntime := ⟨fun _ _ => w, fun _ _
    => b⟩

/-- The default oracle. -/
def ω0 : Oracle Expression ExecRuntime := orc (iC 0) false

/-- The result of a run. -/
abbrev Res :=
  Option (Except (Exit PEmpty ExecEvent) (Outcome Expression ExecRuntime) × MState Expression
      ExecRuntime)

/-- The outcome of a run, as a tag. -/
def tag : Res → String
  | none => "none"
  | some (.ok (.normal _), _) => "normal"
  | some (.ok (.exiting l _), _) => s!"exiting {l}"
  | some (.error (.failed _), _) => "failed"
  | some (.error (.blocked _), _) => "blocked"
  | some (.error .stuck, _) => "stuck"
  | some (.error (.lang e), _) => nomatch e

/-- The integer value of variable `n` at the end of a finished run. -/
def intOf (r : Res) (n : String) : Option Int :=
  match r with
  | some (.ok o, _) => match o.env.store (v n) with
    | some (.const _ (.intConst i)) => some i
    | _ => none
  | _ => none

/-- Variable `n` is unbound at the end of a finished run. -/
def unbound (r : Res) (n : String) : Bool :=
  match r with
  | some (.ok o, _) => (o.env.store (v n)).isNone
  | _ => false

/-- The labels of the trace of a run that ended. -/
def labels (r : Res) : List String :=
  match r with
  | some (_, s) => s.trace.map (·.label)
  | none => []

/-- The body-mode run of `s` in program `p` with fuel 1000, from a store binding `ns`. -/
def runB (p : Program) (s : Statement) (ω : Oracle Expression ExecRuntime := ω0)
    (fuel : Nat := 1000) (ns : List String := []) : Res :=
  run p .body "main" fuel s (ρWith ns) ω

/-- The empty program. -/
def p0 : Program := { decls := [] }

-- T1: `init x : int := 1 + 2` ends normally with `x = 3`.
#guard let r := runB p0 (initI "x" (bin intAddOp (iC 1) (iC 2))); tag r == "normal" && intOf r "x"
    == some 3

-- T2: the then-branch's write.
#guard let r := runB (ns := ["x", "y"]) p0 (.block "o" [setS "x" (iC 1),
  .ite (.det (bin intLtOp (fv "x") (iC 5))) [setS "y" (iC 10)] [setS "y" (iC 20)] #[]] #[])
  tag r == "normal" && intOf r "y" == some 10

/-- A loop counting `x` down from 5. -/
def t3 : Statement := .block "o" [setS "x" (iC 5),
  .loop (.det (bin intLtOp (iC 0) (fv "x"))) none [] [setS "x" (bin intSubOp (fv "x") (iC 1))] #[]]
      #[]

-- T3a: the countdown ends with `x = 0`.
#guard let r := runB p0 t3 (ns := ["x"]); tag r == "normal" && intOf r "x" == some 0

-- T3b: with fuel 3 the countdown does not finish.
#guard tag (runB p0 t3 (fuel := 3) (ns := ["x"])) == "none"

-- T4: `assert [a] x == 4` with `x = 3` fails; the last trace event is `a`.
#guard let r := runB p0 (.block "o" [initI "x" (iC 3),
  Statement.assert "a" (.eq default (fv "x") (iC 4)) #[]] #[])
  tag r == "failed" && (labels r).getLast? == some "a"

-- T5: `assume [b] false` blocks.
#guard tag (runB p0 (Statement.assume "b" (bC false) #[])) == "blocked"

-- T6: `block l { exit l; x := 9 }` ends normally with `x` unchanged.
#guard let r := runB (ns := ["x"]) p0 (.block "o" [setS "x" (iC 1),
  .block "l" [.exit "l" #[], setS "x" (iC 9)] #[]] #[])
  tag r == "normal" && intOf r "x" == some 1

/-- A nondeterministic `init y : int`. -/
def t7 : Statement := Statement.init (v "y") intTy .nondet #[]

-- T7a: the oracle value `7` is taken.
#guard let r := runB p0 t7 (orc (iC 7) false); tag r == "normal" && intOf r "y" == some 7

-- T7b: the ill-typed oracle value `true` is replaced by the typed fallback `0`.
#guard let r := runB p0 t7 (orc (bC true) false); tag r == "normal" && intOf r "y" == some 0

-- T8: a nondeterministic `ite` with oracle branch `false` takes the else-branch.
#guard let r := runB (ns := ["y"]) p0 (.ite .nondet [setS "y" (iC 10)] [setS "y" (iC 20)] #[]);
  tag r == "normal" && intOf r "y" == some 20

/-- A procedure `name(x) returns (y)` with the given body and contract. -/
def mkProc (name : String) (body : Procedure.Body)
    (pre post : ListMap String (Check Expression) := []) : Decl :=
  let hdr : Procedure.Header :=
    { name := v name, typeArgs := [], inputs := [(v "x", .int)], outputs := [(v "y", .int)] }
  .proc { header := hdr, spec := { preconditions := pre, postconditions := post }, body := body }
    .empty

/-- A caller that calls `name` with `x = a` and reads the output into `r`, which the start
    store binds. -/
def caller (name : String) (a : Int) : Statement :=
  Statement.call name none [.inArg (iC a), .outArg (v "r")] #[]

/-- A non-free check of `e`. -/
def chkE (e : Expression.Expr) : Check Expression := { expr := e, attr := .Default, md := #[] }

/-- `inc(x) returns (y) { y := x + 1 }`. -/
def pInc : Program := { decls := [mkProc "inc" (.structured [setS "y" (bin intAddOp (fv "x") (iC
    1))] false)] }

-- T9a: the caller's output holds `x + 1`.
#guard let r := runB pInc (caller "inc" 5) (ns := ["r"]); tag r == "normal" && intOf r "r" == some 6

/-- A callee with a false assertion followed by a write, and one precondition. -/
def pBad : Program := { decls := [mkProc "bad" (.structured [Statement.assert "bad" (bC false) #[],
  setS "y" (iC 1)] false) [("pre", chkE (bC true))]] }

-- T9b: the run fails; the trace holds the precondition's assertion and assumption, then the
-- callee's assertion.
#guard let r := runB pBad (caller "bad" 5) (ns := ["r"]); tag r == "failed" && labels r == ["pre",
    "pre", "bad"]

/-- A callee that loops forever. -/
def pLoop : Program := { decls := [mkProc "spin" (.structured [.loop (.det (bC true)) none [] []
    #[]] false)] }

-- T9c: the run does not finish at any tested fuel.
#guard [10, 100, 1000].all fun n => tag (runB pLoop (caller "spin" 5) (fuel := n) (ns := ["r"])) ==
    "none"

/-- A contract-only procedure with postcondition `y > x`. -/
def pPost : Program := { decls := [mkProc "c" (.structured [] false)
  [] [("post", chkE (bin intGtOp (fv "y") (fv "x")))]] }

-- T10a: in contract mode the havoc value `10` meets the postcondition.
#guard let r := run pPost .contract "main" 1000 (caller "c" 5) (ρWith ["r"]) (orc (iC 10) false)
  tag r == "normal" && intOf r "r" == some 10

-- T10b: the havoc value `0` violates the assumed postcondition.
#guard tag (run pPost .contract "main" 1000 (caller "c" 5) (ρWith ["r"]) (orc (iC 0) false)) ==
    "blocked"

-- T11: a top-level `exit l` exits with `l`.
#guard tag (runB p0 (.exit "l" #[])) == "exiting l"

/-- A CFG callee: block `a` runs `init t : int := x + 1; y := t`, then goes to `b`, which
    finishes. -/
def pCfg : Program := { decls := [mkProc "inc" (.cfg { entry := "a", blocks := [
  ("a", { cmds := [.cmd (.init (v "t") intTy (.det (bin intAddOp (fv "x") (iC 1))) #[]),
      .cmd (.set (v "y") (.det (fv "t")) #[])], transfer := .jump "b" }),
  ("b", { cmds := [], transfer := .finish #[] })] } false)] }

-- T12a: the caller's output holds `x + 1`, and the caller's store has no `t`.
#guard let r := runB pCfg (caller "inc" 5) (ns := ["r"]); tag r == "normal" && intOf r "r" == some
    6 && unbound r "t"

/-- A CFG callee that asserts `false` when `x < 0`. -/
def pNeg : Program := { decls := [mkProc "neg" (.cfg { entry := "s", blocks := [
  ("s", { cmds := [], transfer := .condGoto (bin intLtOp (fv "x") (iC 0)) "n" "p" #[] }),
  ("n", { cmds := [.cmd (.assert "neg" (bC false) #[])], transfer := .finish #[] }),
  ("p", { cmds := [], transfer := .finish #[] })] } false)] }

-- T12b: called with `x = -1`, the run fails at `neg`.
#guard let r := runB pNeg (caller "neg" (-1)) (ns := ["r"]); tag r == "failed" && (labels
    r).getLast? == some "neg"

/-- A CFG that counts `x` down to `0` by a loop through `goto`: block `h` goes to `b` while
    `0 < x` and to `e` otherwise, `b` decrements `x` and goes back to `h`, and `e` finishes. -/
def gDown : Imperative.DetCFG Expression Command := { entry := "h", blocks := [
  ("h", { cmds := [], transfer := .condGoto (bin intLtOp (iC 0) (fv "x")) "b" "e" #[] }),
  ("b", { transfer := .jump "h",
          cmds := [.cmd (.set (v "x") (.det (bin intSubOp (fv "x") (iC 1))) #[])] }),
  ("e", { cmds := [], transfer := .finish #[] })] }

/-- The body-mode run of the CFG `g` from its entry block in program `p`, from the store binding
    each of `ns` to `0` and `x` to `x0`. -/
def runCFG (p : Program) (g : Imperative.DetCFG Expression Command) (x0 : Int)
    (fuel : Nat := 1000) (ns : List String := []) : Res :=
  Imperative.Monadic.run ExecRuntime p.findProcByString? .body chk "main" fuel
    (.cfg (.atBlock g g.entry ⟨fun y => if y == v "x" then some (iC x0) else (ρWith ns).store y,
      Core.Factory⟩)) (MState.init ω0)

-- T13a: the CFG loop from `x = 5` ends normally with `x = 0`.
#guard let r := runCFG p0 gDown 5; tag r == "normal" && intOf r "x" == some 0

-- T13b: with fuel 3 the CFG loop does not finish.
#guard tag (runCFG p0 gDown 5 (fuel := 3)) == "none"

/-- A CFG callee `down(x) returns (y)`: block `s` copies `x` to `y`, then the loop of `gDown` on
    `y`. -/
def pDown : Program := { decls := [mkProc "down" (.cfg { entry := "s", blocks := [
  ("s", { cmds := [.cmd (.set (v "y") (.det (fv "x")) #[])], transfer := .jump "h" }),
  ("h", { cmds := [], transfer := .condGoto (bin intLtOp (iC 0) (fv "y")) "b" "e" #[] }),
  ("b", { transfer := .jump "h",
          cmds := [.cmd (.set (v "y") (.det (bin intSubOp (fv "y") (iC 1))) #[])] }),
  ("e", { cmds := [], transfer := .finish #[] })] } false)] }

-- T13c: a structured caller of the CFG loop `down` with `x = 3` reads `0` into `r`.
#guard let r := runB pDown (caller "down" 3) (ns := ["r"]); tag r == "normal" && intOf r "r" ==
    some 0

/-- The reference semantics of the CFG loop: some oracle's monadic run of `gDown` ends normally in
    `ρ` with trace `tr` exactly when a `StepCFGE` run of `gDown` does and its checks pass. -/
example (chk : Imperative.Event Expression → Bool) (ρ₀ ρ : Imperative.Env Expression)
    (tr : Imperative.Trace Expression)
    (hwf : Imperative.WellFormedSemanticEvalVar (P := Expression) ρ₀.factory) :
    (∃ ω, Obs.ofRun (Core.Monadic.denoteCFG p0 .body chk "main" gDown ρ₀ (MState.init ω)) =
        .normal ρ tr) ↔
      ReflTransTrace (StepCFGE Expression (EvalCommandE p0.findProcByString?))
          (.atBlock gDown "h" ρ₀) tr (.terminal ρ) ∧ ChecksPass chk tr :=
  Core.Monadic.denoteCFG_terminal_iff p0 chk "main" gDown ρ₀ ρ tr hwf

/-! An equality of an Int and a Boolean literal: neither the executable evaluator nor the
reference evaluator has a value, since the equality is not well typed. -/

/-- The executable evaluation of `e` in the empty store over `Core.Factory`. -/
def evalEmpty (e : Expression.Expr) : Option Expression.Expr :=
  ExecRuntime.eval Core.Factory (fun _ => none) e

#guard evalEmpty (.eq default (iC 1) (bC true)) == none

/-- The Boolean value of variable `n` at the end of a finished run. -/
def boolOf (r : Res) (n : String) : Option Bool :=
  match r with
  | some (.ok o, _) => match o.env.store (v n) with
    | some (.const _ (.boolConst b)) => some b
    | _ => none
  | _ => none

-- The executable run of `init b : bool := (1 == true)` is stuck.
#guard tag (runB p0 (Statement.init (v "b") boolTy (.det (.eq default (iC 1) (bC true))) #[])) ==
  "stuck"

/-- A lambda value whose body `z == true` compares an `int` with a `bool`, so it does not type
    check. -/
def badAbs (k : Int) : Expression.Expr :=
  .abs default "z" (some .int) (.eq default (iC k) (bC true))

-- Two values that do not type check do not have the same stored type.
#guard !ExecRuntime.storedTy Core.Factory (badAbs 1) (badAbs 2)

-- `havoc x` from a store binding `x` to a value that does not type check, with the oracle value
-- `badAbs 2`, is stuck, as the reference runtime is: neither the oracle value nor the current
-- value has the stored type of the current value.
#guard tag (run p0 .body "main" 1000 (Statement.havoc (v "x") #[])
  ⟨fun x => if x == v "x" then some (badAbs 1) else none, Core.Factory⟩
  (orc (badAbs 2) false)) == "stuck"

/-- The reference evaluator has no value for an equality of an Int and a Boolean literal. -/
example (F : Expression.Factory) (σ : CoreStore) :
    Expression.eval F σ (.eq default (iC 1) (bC true)) = none := by
  cases h : Expression.eval F σ (.eq default (iC 1) (bC true)) with
  | none => rfl
  | some w =>
    obtain ⟨-, τ, ht, -⟩ := (Lambda.LExpr.denoteEval_eq_some_iff (T := CoreLParams)).1 h
    simp only [Lambda.LExpr.annotateFvars, iC, bC, Lambda.LExpr.intConst, Lambda.LExpr.boolConst] at ht
    cases ht with
    | eq h1 h2 =>
      cases h1
      have h3 := Lambda.LExpr.HasTypeA_to_typeCheck h2
      simp only [Lambda.LExpr.typeCheck, Lambda.LConst.ty] at h3
      exact absurd h3 (by decide)


/-! Well-typed equalities: an equality of two Int literals, and an equality of an Int variable
and an Int literal. The executable evaluator returns a Boolean
literal and the reference evaluator the agreeing Boolean value. -/

-- `1 == 1` and `1 == 2` evaluate to `true` and `false`.
#guard evalEmpty (.eq default (iC 1) (iC 1)) == some (bC true)
#guard evalEmpty (.eq default (iC 1) (iC 2)) == some (bC false)

/-- The executable store binding `x` to `3`. -/
def σx : RStore Expression ExecRuntime := fun y => if y == v "x" then some (iC 3) else none

/-- The executable evaluation of `e` in `σx` over `Core.Factory`. -/
def evalX (e : Expression.Expr) : Option Expression.Expr := ExecRuntime.eval Core.Factory σx e

-- With `x = 3`, `x == 3` and `x == 4` evaluate to `true` and `false`.
#guard evalX (.eq default (fv "x") (iC 3)) == some (bC true)
#guard evalX (.eq default (fv "x") (iC 4)) == some (bC false)

-- The run of `init x : int := 3; assert [a] x == 3` ends normally.
#guard tag (runB p0 (.block "o" [initI "x" (iC 3),
  Statement.assert "a" (.eq default (fv "x") (iC 3)) #[]] #[])) == "normal"

/-- The reference evaluator evaluates `1 == 1` to `true`. -/
example (F : Expression.Factory) (σ : CoreStore) : Expression.eval F σ (.eq default (iC 1) (iC 1)) =
    some (Lambda.SemValue.ofBool F.model.tcInterp true) :=
  Core.eval_eq_true F (Core.eval_intConst F σ 1) (Core.eval_intConst F σ 1)

/-- The reference evaluator evaluates `1 == 2` to `false`. -/
example (F : Expression.Factory) (σ : CoreStore) : Expression.eval F σ (.eq default (iC 1) (iC 2)) =
    some (Lambda.SemValue.ofBool F.model.tcInterp false) :=
  Core.eval_eq_false F (Core.eval_intConst F σ 1) (Core.eval_intConst F σ 2) rfl
    fun h => by injection h with _ _ h; cases h

/-- With `x` bound to `3`, the reference evaluator evaluates `x == 3` to `true`. -/
example (F : Expression.Factory) (σ : CoreStore)
    (hx : σ (v "x") = some (Lambda.SemValue.ofInt F.model.tcInterp 3)) :
    Expression.eval F σ (.eq default (fv "x") (iC 3)) =
      some (Lambda.SemValue.ofBool F.model.tcInterp true) :=
  Core.eval_eq_true F (Core.eval_fvar_int F hx) (Core.eval_intConst F σ 3)

/-- The executable result `true` denotes the reference result `true`. -/
example (F : Expression.Factory) : InterpLang.Denotes F (bC true)
    (Lambda.SemValue.ofBool F.model.tcInterp true) :=
  denotes_literal Lambda.LExpr.denoteEval_boolConst rfl

/-! Rejected checks transfer: an executable run that fails at an assertion, or blocks at an
assumption, whose condition is `false` is matched by a reference run that fails, or blocks, at an
event of the same assertion id (label and metadata), the last event of its trace
(`run_transfer_reject`). The checks carry a source-location metadata entry, so that the
metadata equality is not that of empty metadata. -/

/-- The executable run of `s` in the empty program from the empty environment, with fuel 10. -/
def run10 (s : Statement) : Res := run p0 .body "main" 10 s ρ0 ω0

/-- The metadata of the checks below: a source-location entry. -/
def mdL : MetaData Expression := #[{ fld := .label "loc", value := .msg "test.core.st:3:5" }]

/-- `assert [a] false`, with metadata `mdL`. -/
def assertA : Statement := Statement.assert "a" (bC false) mdL

/-- `assume [b] false`, with metadata `mdL`. -/
def assumeB : Statement := Statement.assume "b" (bC false) mdL

/-- The rejected event of a run that ends with `failed` or `blocked`. -/
def rejected : Res → Option ExecEvent
  | some (.error (.failed e), _) | some (.error (.blocked e), _) => some e
  | _ => none

-- The executable run of `assert [a] false` fails at the assertion `a` with metadata `mdL`, whose
-- truth is `false`.
#guard tag (run10 assertA) == "failed" &&
  rejected (run10 assertA) == some ⟨.assert, "a", mdL, some false⟩

-- The executable run of `assume [b] false` blocks at the assumption `b` with metadata `mdL`, whose
-- truth is `false`.
#guard tag (run10 assumeB) == "blocked" &&
  rejected (run10 assumeB) == some ⟨.assume, "b", mdL, some false⟩

/-- A reference environment agreeing with the empty executable environment `ρ0`: the empty store,
    over a factory whose functions are `Core.Factory`. -/
def ρRef (F : Expression.Factory) : Imperative.Env Expression := ⟨fun _ => none, F⟩

/-- The reference environment `ρRef F` agrees with `ρ0` when `F`'s functions are
    `Core.Factory`. -/
theorem envAgrees_ρRef (F : Expression.Factory) (hF : F.factory = Core.Factory) :
    EnvAgrees F ρ0 (ρRef F) :=
  ⟨hF.symm, rfl, fun _ => ⟨fun _ => rfl, fun _ => rfl⟩, fun _ _ _ h => nomatch h⟩

/-- A run of `assert [a] false` that fails at `a`, whose truth is `false`, is matched by a
    reference run that fails at an assertion with the assertion id of `a` (label `a`, metadata
    `mdL`), the last event of its trace. -/
example (F : Expression.Factory) (hF : F.factory = Core.Factory)
    (se : MState Expression ExecRuntime)
    (hrun : run10 assertA = some (.error (.failed ⟨.assert, "a", mdL, some false⟩), se)) :
    ∃ (ω : Oracle Expression Ref) (a : EventArg Expression) (s' : MState Expression Ref),
      Imperative.Monadic.run Ref p0.findProcByString? .body chkEval "main" 10
          (MAnyConfig.ofConfig (.stmt (.stmt assertA (ρRef F)))) (MState.init ω) =
        some (.error (.failed (.assert a)), s') ∧
      (⟨a.label, a.metadata⟩ : AssertId Expression) = ⟨"a", mdL⟩ ∧
        s'.trace.getLast? = some (.assert a) := by
  obtain ⟨ω, x', s', hr, hx⟩ := run_transfer_reject p0 .body "main" 10 F
    (boundedEvalSoundAt_coreFactory F hF) assertA ρ0 (ρRef F) (envAgrees_ρRef F hF) ω0 _ se hrun rfl
  rcases x' with _ | (a | a | a) | _ | _ <;> simp only [RejectAgrees] at hx <;>
    obtain ⟨hk, hl, hm, ht⟩ := hx <;> cases hk
  exact ⟨ω, a, s', hr, by rw [hl, hm]; rfl, ht⟩

/-- A run of `assume [b] false` that blocks at `b`, whose truth is `false`, is matched by a
    reference run that blocks at an assumption with the assertion id of `b` (label `b`, metadata
    `mdL`), the last event of its trace. -/
example (F : Expression.Factory) (hF : F.factory = Core.Factory)
    (se : MState Expression ExecRuntime)
    (hrun : run10 assumeB = some (.error (.blocked ⟨.assume, "b", mdL, some false⟩), se)) :
    ∃ (ω : Oracle Expression Ref) (a : EventArg Expression) (s' : MState Expression Ref),
      Imperative.Monadic.run Ref p0.findProcByString? .body chkEval "main" 10
          (MAnyConfig.ofConfig (.stmt (.stmt assumeB (ρRef F)))) (MState.init ω) =
        some (.error (.blocked (.assume a)), s') ∧
      (⟨a.label, a.metadata⟩ : AssertId Expression) = ⟨"b", mdL⟩ ∧
        s'.trace.getLast? = some (.assume a) := by
  obtain ⟨ω, x', s', hr, hx⟩ := run_transfer_reject p0 .body "main" 10 F
    (boundedEvalSoundAt_coreFactory F hF) assumeB ρ0 (ρRef F) (envAgrees_ρRef F hF) ω0 _ se hrun rfl
  rcases x' with _ | _ | (a | a | a) | _ <;> simp only [RejectAgrees] at hx <;>
    obtain ⟨hk, hl, hm, ht⟩ := hx <;> cases hk
  exact ⟨ω, a, s', hr, by rw [hl, hm]; rfl, ht⟩

end Core.Monadic.Exec.Test
