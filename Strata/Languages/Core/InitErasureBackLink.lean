/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.InterpreterEval
public import Strata.Languages.Core.Statement

/-! # The counterexample of the input of a phase that erases `init`s

The rewrite loop of `--vcgen wp` (`wpRewriteLoopPipelinePhase`) and each of its passes rewrite
the expressions of an obligation program and erase some of its `init`s (an unread one, or a
definition the loop inlines at its single use), and keep every other statement in order: the
assumptions, assertions and covers, and each nondeterministic `ite` with its two branches.  A
counterexample of the phase's output is carried to its input `ss`, where the erased `init`s
are back.  Its oracle resolves the nondeterministic choices of the output; the input makes one
more choice at each erased `init x : T := *`.

* `keptOracle F kept σ ss o` is the input's oracle, given the names `kept` that the `init`s of
  the output define: at a nondeterministic `init x` it takes the next choice of `o` when `x` is
  in `kept`, and otherwise a guessed value (`erasedGuess`: the value of `x` in the store `σ`, the
  value of an assumption of `ss` that defines `x`, or the value of another SSA version of the
  same source variable), else the default value of `T` in the factory `F` (`defaultValueIn`);
  it walks the body of a block and the
  branch of each nondeterministic `ite` that the next choice of `o` selects.  An erased
  deterministic `init` makes no choice: a replay evaluates its right-hand side.
* `fillDefaults ss env` binds each free variable of `ss` that the store of `env` leaves unbound
  and no `init` of `ss` defines to the default value of its annotated type: an input of the
  obligation program that the output no longer reads has no value in a counterexample of the
  output.

A counterexample of the `--vcgen wp` tail is confirmed by the tail's one replay
(`vcTailBuild`), so a wrong choice here makes that replay fail and confirms nothing; the maps
need no property beyond keeping the configuration well formed.

Key definitions: `keptOracleWalk`, `erasedGuess`, `keptOracle`, `fillDefaults`. -/

namespace Core
namespace InitErasure

open Imperative

public section

mutual
/-- The walk of `keptOracle` over a statement list: the input choices produced, the output
    choices left, and whether the walk stopped (at a statement whose choices it does not
    follow, or at an exhausted oracle). -/
@[expose] def keptOracleWalk (F : @Lambda.Factory CoreLParams) (kept : Std.HashSet CoreIdent)
    (guess : CoreIdent → Option Expression.Expr) :
    Statements → List Expression.Expr → List Expression.Expr × List Expression.Expr × Bool
  | [], o => ([], o, false)
  | s :: rest, o =>
    let r1 := keptOracleWalkS F kept guess s o
    if r1.2.2 then r1
    else
      let r2 := keptOracleWalk F kept guess rest r1.2.1
      (r1.1 ++ r2.1, r2.2.1, r2.2.2)
/-- The walk of `keptOracle` over a statement: a nondeterministic `init` of a kept name copies
    one choice and one of an erased name gets its value by `guess` or its type's default, a
    nondeterministic `ite` copies its choice and walks the branch it selects (read up to
    metadata, `InterpLang.boolLit?`), a block is walked as its body, any other command makes no
    choice; the walk stops at any other statement. -/
@[expose] def keptOracleWalkS (F : @Lambda.Factory CoreLParams) (kept : Std.HashSet CoreIdent)
    (guess : CoreIdent → Option Expression.Expr) :
    Statement → List Expression.Expr → List Expression.Expr × List Expression.Expr × Bool
  | .cmd (.cmd (.init x ty .nondet _)), o =>
    if kept.contains x then
      match o with
      | v :: o => ([v], o, false)
      | [] => ([], [], true)
    else (((guess x).orElse fun _ => (Lambda.LTy.toMonoType? ty).bind (defaultValueIn F)).toList,
      o, false)
  | .cmd _, o => ([], o, false)
  | .ite .nondet tss ess _, o =>
    match o with
    | b :: o =>
      let r := if InterpLang.boolLit? b == some true then keptOracleWalk F kept guess tss o
        else if InterpLang.boolLit? b == some false then keptOracleWalk F kept guess ess o
        else ([], o, true)
      (b :: r.1, r.2.1, r.2.2)
    | [] => ([], [], true)
  | .block _ ss _, o => keptOracleWalk F kept guess ss o
  | _, o => ([], o, true)
end

mutual
/-- The choices the output's oracle `o` gives the kept nondeterministic `init`s of a statement
    list, by name, in the order of `keptOracleWalk` (which these walks follow), with the output
    choices left and whether the walk stopped. -/
@[expose] def keptChoicesWalk (kept : Std.HashSet CoreIdent) :
    Statements → List Expression.Expr →
      List (CoreIdent × Expression.Expr) × List Expression.Expr × Bool
  | [], o => ([], o, false)
  | s :: rest, o =>
    let r1 := keptChoicesWalkS kept s o
    if r1.2.2 then r1
    else
      let r2 := keptChoicesWalk kept rest r1.2.1
      (r1.1 ++ r2.1, r2.2.1, r2.2.2)
/-- `keptChoicesWalk` over a statement. -/
@[expose] def keptChoicesWalkS (kept : Std.HashSet CoreIdent) :
    Statement → List Expression.Expr →
      List (CoreIdent × Expression.Expr) × List Expression.Expr × Bool
  | .cmd (.cmd (.init x _ .nondet _)), o =>
    if kept.contains x then
      match o with
      | v :: o => ([(x, v)], o, false)
      | [] => ([], [], true)
    else ([], o, false)
  | .cmd _, o => ([], o, false)
  | .ite .nondet tss ess _, o =>
    match o with
    | b :: o =>
      if InterpLang.boolLit? b == some true then keptChoicesWalk kept tss o
      else if InterpLang.boolLit? b == some false then keptChoicesWalk kept ess o
      else ([], o, true)
    | [] => ([], [], true)
  | .block _ ss _, o => keptChoicesWalk kept ss o
  | _, o => ([], o, true)
end

mutual
/-- The right-hand sides `e` of the assumptions `assume x == e` and `assume e == x` of a statement
    list, at any depth, by the name `x`. -/
@[expose] def assumedDefs : Statements → List (CoreIdent × Expression.Expr)
  | [] => []
  | s :: rest => assumedDefsS s ++ assumedDefs rest
/-- `assumedDefs` of a statement. -/
@[expose] def assumedDefsS : Statement → List (CoreIdent × Expression.Expr)
  | .cmd (.cmd (.assume _ (.eq _ (.fvar _ x _) e) _)) => [(x, e)]
  | .cmd (.cmd (.assume _ (.eq _ e (.fvar _ x _)) _)) => [(x, e)]
  | .block _ ss _ => assumedDefs ss
  | .ite _ tss ess _ => assumedDefs tss ++ assumedDefs ess
  | _ => []
end

/-- The name of the source variable an SSA name `x@k` versions: `x`, or the whole name when it
    has no `@k` suffix. -/
@[expose] def ssaBase (x : CoreIdent) : String :=
  ((CoreIdent.splitVersion? x).map (·.1)).getD x.name

/-- The fuel of `erasedGuess`'s evaluation (`evalBounded`) of the right-hand side assumed for
    an erased name: an evaluation that runs out of it gives no value, and the guess moves on to
    the name's SSA siblings. -/
@[expose] def erasedGuessFuel : Nat := 10000

/-- **The value guessed for an erased nondeterministic `init x`** of the input `ss`, for a
    counterexample of the output with store `σ` and oracle `o`, the output's `init`s defining the
    names `kept`: in order, the value of `x` in `σ`; the value under `σ` of the right-hand side of
    an assumption of `ss` that defines `x` (`assumedDefs`); the value, in the output's choices
    (`keptChoicesWalk`) or in `σ`, of another SSA version of the same source variable
    (`ssaBase`), of which an erasure keeps one when the versions are joined by a call that returns
    its input or by a merge. A wrong guess makes the tail's one replay fail, so a guess needs no
    property. -/
@[expose] def erasedGuess (F : @Lambda.Factory CoreLParams) (kept : Std.HashSet CoreIdent)
    (σ : RStore Expression) (ss : Statements) (o : List Expression.Expr) :
    CoreIdent → Option Expression.Expr :=
  let defs : Std.HashMap CoreIdent Expression.Expr := Std.HashMap.ofList (assumedDefs ss).reverse
  let keptVals : Std.HashMap CoreIdent Expression.Expr :=
    Std.HashMap.ofList (keptChoicesWalk kept ss o).1
  let sibs : Std.HashMap String (List CoreIdent) :=
    (Imperative.Block.definedVars ss false).foldl (init := {}) fun m y =>
      m.insert (ssaBase y) (y :: m.getD (ssaBase y) [])
  fun x => (σ x).orElse fun _ =>
    (defs[x]?.bind (evalBounded erasedGuessFuel F σ)).orElse fun _ =>
      (sibs.getD (ssaBase x) []).findSome? fun y =>
        if y == x then none else (keptVals[y]?).orElse fun _ => σ y

/-- **The oracle of the input** `ss` of a phase that erases `init`s, for a counterexample of
    its output with oracle `o`, store `σ` and factory `F`, the output's `init`s defining the
    names `kept`: the choices `keptOracleWalk` produces, with each erased choice guessed by
    `erasedGuess`, followed by the output choices it leaves. -/
@[expose] def keptOracle (F : @Lambda.Factory CoreLParams) (kept : Std.HashSet CoreIdent)
    (σ : RStore Expression) (ss : Statements) (o : List Expression.Expr) :
    List Expression.Expr :=
  let r := keptOracleWalk F kept (erasedGuess F kept σ ss o) ss o
  r.1 ++ r.2.1

/-- **The environment of the input** `ss` of a phase that erases `init`s: `env` with each
    annotated free variable of an expression of `ss` that its store leaves unbound and no
    `init` of `ss` defines bound to the default value of its annotated type in `env`'s factory
    (`defaultValueIn`).  Each binding is decided as the fold runs, so the store is a chain of
    `RStore.update`s of computed values. -/
@[expose] def fillDefaults (ss : Statements) (env : IEnv Expression) : IEnv Expression :=
  let defs := Std.HashSet.ofList (Imperative.Block.definedVars ss false)
  (ss.allExprs.flatMap Lambda.LExpr.freeVars).foldl (fun e (y, ty?) =>
    if (e.store.get y).isNone && !defs.contains y then
      match ty?.bind (defaultValueIn env.factory) with
      | some v => { e with store := .ofStore (RStore.update e.store.get y v) }
      | none => e
    else e) env

end -- public section

end InitErasure
end Core
