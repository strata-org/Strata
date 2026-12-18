/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Transform.WP.WPCoreProgram
public import Strata.Transform.SSA.SSACoreProgram
public import Strata.Languages.Core.Interpreter
public import Strata.Languages.Core.InterpreterEval
public import Strata.Languages.Core.ObligationIds

/-! # Candidate counterexamples of the WP and SSA phases' inputs

A counterexample of a phase's output (an entry store and an oracle answering its
nondeterministic choices in run order) gives a candidate counterexample of the phase's input,
which the back-link replays before claiming it; a wrong candidate is only not confirmed.

* **SSA** (guarded program → obligation program).  The guarded program reads its parameters
  (and `old x` of an in-out parameter `x`) under their own names; the obligation program reads
  them under the entry names of the SSA phase's entry renaming `ρ0` (`ssaEntryStore`).  The
  SSA phase records the value of each guarded name at its `init` (`SOut.defs`): an SSA name
  (a fresh one, or after copy elision the SSA name of the copied value) or a literal (after
  literal folding).  The guarded oracle (`ssaWalk`) gives each nondeterministic `init` of the
  guarded path that value, read off the obligation program's run (`initValsW`), and each
  `ite *` the arm holding the failing obligation: in guarded form an `ite *` is the last
  statement of its list, so the path to an obligation is fixed by where the obligation is.
* **WP** (loop-free program → guarded program).  The loop-free program reads its parameters
  under their own names, so the store is unchanged.  The WP phase's skeleton
  (`WOut.sk`) lists, in loop-free order, the guarded name of each kept havoc's `init`, the
  guard of each kept `ite`, each block and each obligation; every guarded name is declared by
  one `init`.  The loop-free oracle (`wpWalk`) follows the loop-free path, choosing each arm by
  the value of its guard at the guard's `init` in the guarded run (`initValsW`), and gives each
  havoc the value of its guarded `init`.  Statements the WP phase drops (no obligation follows
  them, or a statement before them always exits) have no entry and are not executed before
  the failing obligation.

The evaluations of a seed are metered from the work its back-link has left (`evalBoundedW`), so
the evaluations of one back-link share its work budget; an evaluation that runs out of work gives
no value, as one that does not evaluate.

Key definitions: `initValsW`, `wpWalk`, `ssaWalk`, `ssaVal`, `ssaEntryStore`, `wpSeedOracleOfW`,
`ssaSeedOfW`. -/

namespace Core
namespace WP

open Imperative Imperative.WP Imperative.BigStep

public section

/-- How a walk of the loop-free path ended. -/
inductive WalkEnd where
  | normal
  | exit (l : String)
  | stuck
  deriving Inhabited, BEq

mutual
/-- Does a statement list hold, at any depth, a command or an `exit`?  The WP phase emits
    something for an `ite` exactly when one of its arms does, and then records it. -/
@[expose] def emitsSome : Statements → Bool
  | [] => false
  | s :: rest => emitsSomeS s || emitsSome rest
/-- Does a statement hold, at any depth, a command or an `exit` (see `emitsSome`)? -/
@[expose] def emitsSomeS : Statement → Bool
  | .cmd _ | .exit _ _ => true
  | .block _ ss _ => emitsSome ss
  | .ite _ tss ess _ => emitsSome tss || emitsSome ess
  | .loop _ _ _ body _ => emitsSome body
end

mutual
/-- The havoc values along the loop-free path of a statement list, read from the values of
    the guarded program's `init`s (`vals`) through the WP phase's skeleton (`sk`), and how the
    path left the list. -/
@[expose] def wpWalk (vals : List (CoreIdent × Expression.Expr)) :
    Statements → List (SkEntry Expression) → List Expression.Expr × WalkEnd
  | [], _ => ([], .normal)
  | s :: rest, sk =>
    let (o1, e1, sk') := wpWalkS vals s sk
    match e1 with
    | .normal =>
      let (o2, e2) := wpWalk vals rest sk'
      (o1 ++ o2, e2)
    | e => (o1, e)
/-- The havoc values along the loop-free path of one statement (see `wpWalk`), how the path left it,
    and the rest of the skeleton. A havoc reads the value of its guarded `init`; an `ite` an arm of
    which holds a command or an `exit` (`emitsSome`) walks the arm its guard's value selects, read
    up to metadata (`InterpLang.boolLit?`) off its skeleton entry; an `ite` whose arms hold none,
    for which the WP phase records no entry, is passed over; a block absorbs the exits to its label;
    a havoc, `ite` or block without its entry stops the walk. -/
@[expose] def wpWalkS (vals : List (CoreIdent × Expression.Expr)) :
    Statement → List (SkEntry Expression) →
      List Expression.Expr × WalkEnd × List (SkEntry Expression)
  | .cmd (.cmd (.init _ _ .nondet _)), .havoc h :: sk
  | .cmd (.cmd (.set _ .nondet _)), .havoc h :: sk =>
    match vals.lookup h with
    | some v => ([v], .normal, sk)
    | none => ([], .stuck, sk)
  | .cmd (.cmd (.init _ _ .nondet _)), sk | .cmd (.cmd (.set _ .nondet _)), sk =>
    ([], .stuck, sk)
  | .ite (.det _) tss ess _, sk =>
    if emitsSome tss || emitsSome ess then
      match sk with
      | .ite g lt le :: sk =>
        match vals.lookup g with
        | some b =>
          match InterpLang.boolLit? b with
          | some true =>
            let (o, e) := wpWalk vals tss lt
            (o, e, sk)
          | some false =>
            let (o, e) := wpWalk vals ess le
            (o, e, sk)
          | none => ([], .stuck, sk)
        | none => ([], .stuck, sk)
      | sk => ([], .stuck, sk)
    else ([], .normal, sk)
  | .ite .nondet _ _ _, sk => ([], .stuck, sk)
  | .block l ss _, .block lb :: sk =>
    let (o, e) := wpWalk vals ss lb
    match e with
    | .exit l' => if l' == l then (o, .normal, sk) else (o, .exit l', sk)
    | e => (o, e, sk)
  | .block _ _ _, sk => ([], .stuck, sk)
  | .exit l _, sk => ([], .exit l, sk)
  | .cmd (.cmd (.assert _ _ _)), .obl _ :: sk | .cmd (.cmd (.check _ _ _)), .obl _ :: sk
  | .cmd (.cmd (.cover _ _ _)), .obl _ :: sk =>
    ([], .normal, sk)
  | _, sk => ([], .normal, sk)
end

/-- The entry store of a guarded unit from an obligation-program store `σ`, `locals` being the
    names the unit's `init`s declare: a name the SSA phase's entry renaming `ρ0` renames (a
    parameter, or `old x` of an in-out parameter `x`) reads the value `σ` binds to its entry
    name, else (the obligation program does not read it) the default value of its type in `tys`
    in the factory `F` (`defaultValueIn`); a local is unbound; any other name (a free variable
    the SSA phase keeps, such as a variable of a lemma's obligation) reads `σ`. -/
@[expose] def ssaEntryStore (F : @Lambda.Factory CoreLParams) (tys : Tys Expression)
    (ρ0 : Ren Expression)
    (locals : List CoreIdent) (σ : RStore Expression) : RStore Expression :=
  fun x => match ρ0.lookup x with
    | some y => (σ y).orElse fun _ =>
      (tys.get? x).bind fun ty => (Lambda.LTy.toMonoType? ty).bind (defaultValueIn F)
    | none => if locals.contains x then none else σ x

/-- The value of a guarded name at its `init`, from the SSA phase's record `defs`: an SSA name
    reads its value in the obligation program's run (`sv`, from `initValsW`), else in the store
    `σ` (an entry name); a literal is itself. -/
@[expose] def ssaVal (defs : List (CoreIdent × SVal Expression))
    (sv : List (CoreIdent × Expression.Expr)) (σ : RStore Expression) (x : CoreIdent) :
    Option Expression.Expr :=
  match defs.lookup x with
  | some (.name y _) => (sv.lookup y).orElse fun _ => σ y
  | some (.lit e _ _) => some e
  | none => none

/-- The guarded oracle along the path to the obligation `a` (label and metadata): each
    nondeterministic `init` gets `val` of its name, else the default value of its type in the
    factory `F` (`defaultValueIn`); each `ite *` gets `true` and its `then` arm when that arm
    holds the obligation `a`, `false` and its `else` arm otherwise.  The walk ends at the
    obligation, at an `init` with no value, or at the end of the list. -/
@[expose] def ssaWalk (a : Imperative.AssertId Expression)
    (val : CoreIdent → Option Expression.Expr)
    (F : @Lambda.Factory CoreLParams) : Statements → List Expression.Expr
  | [] => []
  | s :: rest =>
    match s with
    | .cmd (.cmd (.init h ty .nondet _)) =>
      match (val h).orElse fun _ => (Lambda.LTy.toMonoType? ty).bind (defaultValueIn F) with
      | some v => v :: ssaWalk a val F rest
      | none => []
    | .cmd (.cmd (.assert l _ md)) | .cmd (.cmd (.check l _ md)) | .cmd (.cmd (.cover l _ md)) =>
      if ObligationIds.sameId a { label := l, md := md } then [] else ssaWalk a val F rest
    | .ite .nondet tss ess _ =>
      if (ObligationIds.stmtsObls tss).any (ObligationIds.sameId a) then
        HasBool.tt (P := Expression) :: ssaWalk a val F tss
      else HasBool.ff (P := Expression) :: ssaWalk a val F ess
    | _ => ssaWalk a val F rest

/-- The value each `init` of a statement list binds along the path the oracle selects, from
    the store `σ`, at the factory `F`, each expression evaluated by `evalBoundedW fuel` from the
    steps left in the state: a deterministic `init x := e` binds the value of `e`, a
    nondeterministic `init` the next oracle value; a `set` updates the store; a nondeterministic
    `ite` consumes a Boolean and continues into the then arm when the Boolean is `true` up to
    metadata (`InterpLang.boolLit?`), else into the else arm (in guarded form nothing follows
    it).  A deterministic `init` or `set` whose expression has no value (or runs out of work)
    binds and records nothing; the list ends at the first choice without an oracle value. -/
@[expose] def initValsW (fuel : Nat) (F : @Lambda.Factory CoreLParams) :
    Statements → RStore Expression → List Expression.Expr →
      StateM Nat (List (CoreIdent × Expression.Expr))
  | [], _, _ => pure []
  | s :: rest, σ, o =>
    match s, o with
    | .cmd (.cmd (.init x _ (.det e) _)), o => do
      match ← evalBoundedW fuel F σ e with
      | some v => return (x, v) :: (← initValsW fuel F rest (RStore.update σ x v) o)
      | none => initValsW fuel F rest σ o
    | .cmd (.cmd (.init x _ .nondet _)), v :: o => do
      return (x, v) :: (← initValsW fuel F rest (RStore.update σ x v) o)
    | .cmd (.cmd (.set x (.det e) _)), o => do
      match ← evalBoundedW fuel F σ e with
      | some v => initValsW fuel F rest (RStore.update σ x v) o
      | none => initValsW fuel F rest σ o
    | .cmd (.cmd (.set x .nondet _)), v :: o =>
      initValsW fuel F rest (RStore.update σ x v) o
    | .ite .nondet t e _, b :: o =>
      if InterpLang.boolLit? b == some true then initValsW fuel F t σ o
      else initValsW fuel F e σ o
    | .cmd (.cmd (.init _ _ .nondet _)), [] | .cmd (.cmd (.set _ .nondet _)), []
    | .ite .nondet _ _ _, [] => pure []
    | _, o => initValsW fuel F rest σ o

/-- The loop-free oracle of the unit `st` for a counterexample of the guarded unit `lay` with
    environment `env` and oracle `oracle`, given the WP phase's result `r` on `st`: `r` must
    give `lay`; the oracle is then the havoc values along the loop-free path (`wpWalk`), the
    guarded values taken under `initValsW fuel` from `work` steps. Also returns the steps
    left. -/
@[expose] def wpSeedOracleOfW (fuel : Nat) (r : Except String (WOut Expression))
    (st lay : Statements) (env : IEnv Expression) (oracle : List Expression.Expr) (work : Nat) :
    Option (List Expression.Expr) × Nat :=
  match r with
  | .ok w =>
    if w.lay = lay then
      let (vals, left) := (initValsW fuel env.factory lay env.store.get oracle).run work
      (some (wpWalk vals st w.sk).1, left)
    else (none, work)
  | .error _ => (none, work)

/-- The entry renaming and the guarded oracle of the guarded unit `st` for a counterexample of
    the obligation unit `lay` with environment `env` and oracle `oracle`, for the obligation
    `a`, given the SSA phase's result `r` on `st`: `r` must give `lay`; the oracle is then the
    guarded oracle along the path to the obligation (`ssaWalk`), each guarded name valued
    through the SSA phase's record (`ssaVal`) and the obligation unit's run under
    `initValsW fuel` from `work` steps. Also returns the steps left. -/
@[expose] def ssaSeedOfW (fuel : Nat) (r : Except String (Ren Expression × SOut Expression))
    (a : Imperative.AssertId Expression) (st lay : Statements) (env : IEnv Expression)
    (oracle : List Expression.Expr) (work : Nat) :
    Option (Ren Expression × List Expression.Expr) × Nat :=
  match r with
  | .ok (ρ0, so) =>
    if so.out = lay then
      let (sv, left) := (initValsW fuel env.factory lay env.store.get oracle).run work
      (some (ρ0, ssaWalk a (ssaVal so.defs sv env.store.get) env.factory st), left)
    else (none, work)
  | .error _ => (none, work)

end -- public section

end WP
end Core
