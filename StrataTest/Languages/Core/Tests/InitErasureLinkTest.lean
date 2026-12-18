/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Languages.Core.Verifier
meta import Strata.Languages.Core.InterpreterReplay
meta import StrataTest.Util.TimeBound
meta import StrataTest.Languages.Core.Tests.LiftWorkBudgetTestUtils

open Imperative.StmtLift hiding CexValidity

/-! # The back-link of a phase that erases `init`s

On an obligation body with unread `init`s and an obligation `x > 0`, the dead-definition
phase's output is the obligation alone.  The back-link of a phase that erases `init`s
(`initErasureCexLink`, the link of the rewrite loop of `--vcgen wp`) carries a counterexample
of the output (`x = -1`) up to the top of the input without replaying it, with the store
gap-filled (`InitErasure.fillDefaults`) and the oracle `InitErasure.keptOracleW` (a value at each
erased nondeterministic `init`); the counterexample is then replayed once in the input, as the
replay of the VC-generation tail replays it (`directAssertionBackLink`):

* erased `y : int := x + 1` and `z : bool := *`: the replay confirms the counterexample,
  with the default `false` for `z`;
* an erased `w : int := dbl(x)`, `dbl` a non-recursive function of the factory with a body:
  the replay confirms it;
* an erased `d : int := x div 0`: the right-hand side does not evaluate, the replay gets
  stuck and the counterexample is not confirmed (no claim, the input's top as an unconfirmed
  slice);
* an erased `m : Map int int := *`: a map type has no default value, the replay has no value
  for `m` and the counterexample is not confirmed;
* an erased choice defined by an assumption gets that assumption's value, and one with a kept SSA
  version gets that version's value (`GuessTables.guessW`);
* the rewrite loop's output on `y : int := x + 1; assert y > 0` (the definition inlined at its
  single use): the replay confirms the counterexample of the output.

When the store binds `x` to a Boolean, the erased `x + 1` does not evaluate and nothing is
confirmed.

Each input is type checked as the verifier type checks a program (`Core.typeCheck`), which
annotates its operators with their types (`typeChecked`). -/

meta section

namespace InitErasureLinkTest

local instance : Core.LiftWorkBudget := Core.testLiftWorkBudget

open Core Core.InitErasure Lambda Imperative Imperative.DeadDefElim

/-- Whether the counterexample `(env, oracle)` replays `ss` genuinely to the failure of
    `t` at fuel `n` (the production verdict at that fuel). -/
def genuineAt (ss : Statements) (t : AssertId Expression) (env : IEnv Expression)
    (oracle : List Expression.Expr) (n : Nat) : Bool :=
  let c : CexA Expression Command := { cfg := .stmts ss env, oracle }
  match (runReplay (runCoreInterp (m := ReplayM Expression) (fun _ => none) n c.cfg)
      { oracleConfig := .strict, interruptOn := enforceInterrupt t n }
      (assertFailureHalt t n) c.oracle).1 with
  | .genuine => true
  | _ => false

/-- The annotated variable `x : int`. -/
def xv : Expression.Expr := .read default ⟨"x", ()⟩ (some .int)

/-- The obligation `x > 0`. -/
def obl : Expression.Expr :=
  .app default (.app default (.op default ⟨"Int.Gt", ()⟩ none) xv) (.intConst default 0)

/-- The binary integer operator `o` applied to `a` and `b`. -/
def bin (o : String) (a b : Expression.Expr) : Expression.Expr :=
  .app default (.app default (.op default ⟨o, ()⟩ none) a) b

/-- The expressions of the `init`s and `assert`s of `ss`. -/
private def stmtExprs (ss : Statements) : List Expression.Expr :=
  ss.flatMap fun
    | Statement.init _ _ (.det e) _ | Statement.assert _ e _ | Statement.check _ e _ => [e]
    | _ => []

/-- The program of one procedure `body` with inputs `inputs` and body `ss`. -/
def progOf (ss : Statements) (inputs : ListMap Expression.Ident LMonoTy := []) : Program :=
  let header : Procedure.Header :=
    { name := ⟨"body", ()⟩, typeArgs := [], inputs := inputs, outputs := [] }
  { decls := [.proc { header, spec := default, body := .structured ss false } #[]] }

/-- `ss` type checked by `Core.typeCheck` against `F`, the verifier's type check of a
    program: `ss` is the body of a procedure whose inputs are the free variables of `ss` that
    no `init` of `ss` declares, at their annotated types. -/
def typeChecked (ss : Statements) (F : @Lambda.Factory CoreLParams := Core.Factory) :
    Statements :=
  let declared := ss.filterMap fun | Statement.init n _ _ _ => some n | _ => none
  let inputs := ((stmtExprs ss).flatMap LExpr.freeVars).eraseDups.filterMap fun
    | (x, some ty) => if declared.contains x then none else some (x, ty)
    | (_, none) => none
  match Core.typeCheck .quiet (progOf ss inputs) F with
  | .ok { decls := [.proc { body := .structured ss' _, .. } _], .. } => ss'
  | .ok _ => panic! "unexpected type-checked program"
  | .error e => panic! s!"type error: {e.message}"

/-- The phase's input: two unread `init`s and the obligation. -/
def st : Statements := typeChecked
  [Statement.init ⟨"y", ()⟩ (.forAll [] .int) (.det (bin "Int.Add" xv (.intConst default 1))) #[],
   Statement.init ⟨"z", ()⟩ (.forAll [] .bool) .nondet #[],
   Statement.check "a" obl #[]]

/-- The input with one unread `init w : ty := e` before the obligation, type checked against
    `F`. -/
def stWith (ty : LMonoTy) (e : ExprOrNondet Expression)
    (F : @Lambda.Factory CoreLParams := Core.Factory) : Statements :=
  typeChecked [Statement.init ⟨"w", ()⟩ (.forAll [] ty) e #[], Statement.check "a" obl #[]] F

/-- The phase's output: the obligation alone. -/
def out : Statements := deadDefElim [] st

/-- The target. -/
def tgt : AssertId Expression := { label := "a", md := #[] }

/-- The non-recursive function `dbl(n) = n + n`, inlined by the evaluator. -/
def dbl : LFunc CoreLParams :=
  LFuncG.mk ⟨"dbl", ()⟩ [] false false [(⟨"n", ()⟩, .int)] .int
    (some (bin "Int.Add" (.read default ⟨"n", ()⟩ (some .int))
      (.read default ⟨"n", ()⟩ (some .int))))
    #[.inline]

/-- The environment binding `x` to `v`, over the factory `F`. -/
def envOf (v : Expression.Expr) (F : @Lambda.Factory CoreLParams := Core.Factory) :
    IEnv Expression :=
  .ofStore (fun y => if y = ⟨"x", ()⟩ then some v else none) F

/-- The lone claim of the output from `envOf v F` at fuel `5`. -/
def claimOf (v : Expression.Expr) (F : @Lambda.Factory CoreLParams := Core.Factory) :
    BackLinkOutcome Expression Command :=
  ⟨[], .confirmed { cfg := .stmts out (envOf v F), oracle := [] } 5⟩

/-- The link of the `init`-erasure wiring of a phase whose input is the body `ss` and whose output
    is the body `ss'` (by default `deadDefElim [] ss`), at the target `tgt`. -/
def link (ss : Statements) (ss' : Statements := deadDefElim [] ss) :
    BackLink Expression Command Command :=
  let units := initErasureSeedUnits (progOf ss) (progOf ss')
  vcTailBuild "wpLoop" false (fun _ s o => initErasureSeedHead units s o) (.assert tgt)
    (fun _ => none)

/-- The outcome of the phase's back-link at the input `ss` (output `ss'`) for the claim
    `claimOf v F`, replayed once at `ss` by the direct link. -/
def lifted (ss : Statements) (v : Expression.Expr)
    (F : @Lambda.Factory CoreLParams := Core.Factory) (ss' : Statements := deadDefElim [] ss) :
    BackLinkOutcome Expression Command :=
  (directAssertionBackLink (fun _ => none) tgt "wpLoop").lift ss
    ((link ss ss').lift ss (claimOf v F))

/-- The phase's back-link replays nothing: it returns no claim, the input's top as the lone
    unconfirmed slice. -/
def carried (ss : Statements) (v : Expression.Expr) : Bool × Nat :=
  let o := (link ss).lift ss (claimOf v)
  (o.claim.isSome, o.slices.length)

/-- The lifted claim is genuine in the input at its fuel. -/
def liftedGenuine (o : BackLinkOutcome Expression Command) : Bool :=
  match o.claim.get? with
  | some (c, f) =>
    match c.cfg with
    | .stmts ss env => genuineAt ss tgt env c.oracle f
    | _ => false
  | none => false

/-- info: 1 -/
#guard_msgs in
#eval out.length

/-- info: true -/
#guard_msgs in
#eval genuineAt out tgt (envOf (.intConst default (-1))) [] 5

/-- info: (false, 1) -/
#guard_msgs in
#eval carried st (.intConst default (-1))

/-- info: true -/
#guard_msgs in
#eval liftedGenuine (lifted st (.intConst default (-1)))

/-- info: [true] -/
#guard_msgs in
#eval (lifted st (.intConst default (-1))).claim.get?.toList.flatMap
  fun (c, _) => c.oracle.map fun v => v == .boolConst default false

-- A erased call of a non-recursive factory function: confirmed.
/-- info: true -/
#guard_msgs in
#eval liftedGenuine (lifted (stWith .int (.det (.app default (.op default ⟨"dbl", ()⟩ none) xv))
  (Core.Factory.pushIfNew dbl)) (.intConst default (-1)) (Core.Factory.pushIfNew dbl))

-- A erased division by zero: not confirmed, the input's top kept as an unconfirmed slice.
/-- info: (false, 1) -/
#guard_msgs in
#eval
  let o := lifted (stWith .int (.det (bin "Int.Div" xv (.intConst default 0))))
    (.intConst default (-1))
  (o.claim.isSome, o.slices.length)

-- A erased nondeterministic `init` at a map type: confirmed with the default map value.
/-- info: (true, 0) -/
#guard_msgs in
#eval let o := lifted (stWith (mapTy .int .int) .nondet) (.intConst default (-1))
  (o.claim.isSome, o.slices.length)

-- A Boolean `x`: the erased `x + 1` does not evaluate, nothing is confirmed.
/-- info: false -/
#guard_msgs in
#eval (lifted st (.boolConst default true)).claim.isSome

/-- An input with a erased `z : bool := *` inside a block, then a kept `k : int := *` and
    the obligation `k > 0`. -/
def stBlock : Statements :=
  let kv : Expression.Expr := .read default ⟨"k", ()⟩ (some .int)
  typeChecked
    [Imperative.Stmt.block "b" [Statement.init ⟨"z", ()⟩ (.forAll [] .bool) .nondet #[]] #[],
     Statement.init ⟨"k", ()⟩ (.forAll [] .int) .nondet #[],
     Statement.check "a"
       (.app default (.app default (.op default ⟨"Int.Gt", ()⟩ none) kv) (.intConst default 0))
       #[]]

-- An erased nondeterministic `init` inside a block: `keptOracleW` inserts its default before the
-- output's choice for the kept `k`, and the input replays genuinely with it; without the
-- default the output's choice resolves `z` and the replay is not genuine.
/-- info: (2, true, false) -/
#guard_msgs in
#eval
  let kept : Std.HashSet CoreIdent := Std.HashSet.ofList [⟨"k", ()⟩]
  let o := (keptOracleW Core.Factory kept (fun _ => none) stBlock [.intConst default (-1)]
    Core.defaultLiftWorkBudget).1
  (o.length, genuineAt stBlock tgt (envOf (.intConst default 0)) o 50,
    genuineAt stBlock tgt (envOf (.intConst default 0)) [.intConst default (-1)] 50)

/-- An assertion reading `x`, an erased `z : int := *` that an assumption `z == x + 1` defines,
    then a kept `k : int := *` and the obligation `k > 0`. -/
def stDef : Statements := typeChecked <|
  let zv : Expression.Expr := .read default ⟨"z", ()⟩ (some .int)
  let kv : Expression.Expr := .read default ⟨"k", ()⟩ (some .int)
  [Statement.check "xin" (bin "Int.Gt" xv (.intConst default 0)) #[],
   Statement.init ⟨"z", ()⟩ (.forAll [] .int) .nondet #[],
   Statement.assume "zdef" (.eq default zv (bin "Int.Add" xv (.intConst default 1))) #[],
   Statement.init ⟨"k", ()⟩ (.forAll [] .int) .nondet #[],
   Statement.check "a" (bin "Int.Gt" kv (.intConst default 0)) #[]]

-- The erased `z` gets the value of its defining assumption under the store (`x = 4`: `5`),
-- before the output's choice for the kept `k`.
/-- info: ["5", "-1"] -/
#guard_msgs in
#eval
  let kept : Std.HashSet CoreIdent := Std.HashSet.ofList [⟨"k", ()⟩]
  let σ : RStore Expression := fun y => if y = ⟨"x", ()⟩ then some (.intConst default 4) else none
  (keptOracleW Core.Factory kept σ stDef [.intConst default (-1)]
    Core.defaultLiftWorkBudget).1.map fun
    | .intConst _ n => toString n | _ => "?"

/-- Two SSA versions `c@1` and `c@2` of one source variable, the first erased, the second kept. -/
def stSib : Statements :=
  [Statement.init ⟨"c@1", ()⟩ (.forAll [] .int) .nondet #[],
   Statement.init ⟨"c@2", ()⟩ (.forAll [] .int) .nondet #[],
   Statement.check "a" (bin "Int.Gt" (.read default ⟨"c@2", ()⟩ (some .int))
     (.intConst default 0)) #[]]

-- The erased `c@1` gets the output's choice for its kept version `c@2` (`7`), not the default.
/-- info: ["7", "7"] -/
#guard_msgs in
#eval
  let kept : Std.HashSet CoreIdent := Std.HashSet.ofList [⟨"c@2", ()⟩]
  (keptOracleW Core.Factory kept (fun _ => none) stSib [.intConst default 7]
    Core.defaultLiftWorkBudget).1.map fun
    | .intConst _ n => toString n | _ => "?"

/-- The input `y : int := x + 1; assert y > 0`, whose definition the rewrite loop inlines. -/
def stInl : Statements := typeChecked
  [Statement.init ⟨"y", ()⟩ (.forAll [] .int) (.det (bin "Int.Add" xv (.intConst default 1))) #[],
   Statement.check "a" (bin "Int.Gt" (.read default ⟨"y", ()⟩ (some .int)) (.intConst default 0))
     #[]]

-- The rewrite loop erases the definition of `y`: its output is the obligation alone, which the
-- link carries to the input, where the replay confirms it.
/-- info: (1, true) -/
#guard_msgs in
#eval let out' := (WPRewriteLoop.loopBody Core.Factory stInl).1
  (out'.length, liftedGenuine (lifted stInl (.intConst default (-1)) Core.Factory out'))

/-- The input with `n` unread `init`s `d_i : int := x + y_i`, every `y_i` unbound, before
    the obligation. -/
def stMany (n : Nat) : Statements := typeChecked <|
  (List.range n).map (fun i => Statement.init ⟨s!"d{i}", ()⟩ (.forAll [] .int)
    (.det (bin "Int.Add" xv (.read default ⟨s!"y{i}", ()⟩ (some .int)))) #[]) ++
  [Statement.check "a" obl #[]]

-- 24 erased right-hand sides reading 24 unbound inputs: confirmed within 10 s.
/-- info: some true -/
#guard_msgs in
#eval StrataTest.TimeBound.withinMs 10000 fun _ =>
  liftedGenuine (lifted (stMany 24) (.intConst default (-1)))

end InitErasureLinkTest

end
