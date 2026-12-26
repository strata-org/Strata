/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Logic.ContractToHoareTriple

/-! # A weakest precondition for Core statement lists

`wpBlock ss Q` is a condition on the entry environment of the statement list `ss`, built
statement by statement from the premises of the rules of `Core.Logic.Hoare`: under it, `ss`
meets the postcondition `Q` (`wpBlock_sound`, in `HoareWPProps`). It is what those rules ask,
which is sufficient and not always the weakest condition: the rules for an assignment and a
declaration with a value do not pass on that the value written has the type the semantics
requires of it.

The fragment (`blockOk`) is what those rules cover without a call, a loop or a
nondeterministic guard: assignments, declarations, `havoc`, `assume`, `assert`, `if` with a
deterministic guard, blocks, and an `exit` that nothing follows up to the block it leaves.
The verification pipeline's transforms remove calls, loops, nondeterministic guards and type
parameters, the constructs the fragment has no case for. A transformed body can still be
outside the fragment: it may hold an `exit` that statements follow, a `cover` or a type
declaration. A name declared in a block or a branch must not be mentioned after it: this is
what makes every intermediate condition survive the drop of the names a block scopes.

Two other things in Strata are named WP, and this is neither. `Strata/Transform/WP/`
(namespaces `Imperative.WP`, `Core.WP`) is the VC-generation phase of `--vcgen wp`, the
verifier's default: it rewrites a loop-free program into a guarded program, from which the
later phases make the obligations for the solver. `wpCmd` and `wp` in
`Strata/DL/Imperative/PassiveVCGen.lean` build the weakest precondition of passive commands as
an expression of the language. The weakest precondition here is semantic: a Lean proposition
over environments (`Pred`), used to prove a contract in Lean. The tactic `gen_hoare_vcs`
(`HoareWPTactic`) states it for a body the pipeline's transforms give, and does not run the
pipeline's WP phase.

Key definitions: `wpCmd`, `wpStmt`, `wpBlock`; the fragment `blockOk`, and `blockWhy`, which
names the first reason a list is outside it; `SupportedOn`; `checksHold`, the postcondition
the weakest precondition of a procedure's body is taken for; and `typedFacts` and `checkFacts`,
which with `List.impAll` state the contract's hypotheses one at a time.
-/

public section

namespace Core.Logic.HoareWP

open Core Core.Logic.Hoare Imperative Strata.Logic Imperative.Logic

/-- A condition on Core environments. -/
abbrev Pred := Imperative.Env Expression → Prop

/-! ## The weakest precondition -/

/-- Weakest precondition of a base command, given the condition `K` owed after it. -/
@[expose] def wpCmd (c : Command) (K : Pred) : Pred :=
  match c with
  | .cmd (.set x (.det e) _) => fun ρ =>
      ∀ (v : Expression.Val) (σ' : CoreStore),
        Expression.eval ρ.factory ρ.store e = some v →
        UpdateState Expression ρ.store x v σ' → K { ρ with store := σ' }
  | .cmd (.set x .nondet _) => fun ρ =>
      ∀ (v : Expression.Val) (σ' : CoreStore),
        UpdateState Expression ρ.store x v σ' →
        HasVal.valueOfStoredTy (P := Expression) ρ.factory ρ.store x v →
        K { ρ with store := σ' }
  | .cmd (.init x _ (.det e) _) => fun ρ =>
      ∀ (v : Expression.Val) (σ' : CoreStore),
        Expression.eval ρ.factory ρ.store e = some v →
        InitState Expression ρ.store x v σ' → K { ρ with store := σ' }
  | .cmd (.init x ty .nondet _) => fun ρ =>
      ∀ (v : Expression.Val) (σ' : CoreStore),
        InitState Expression ρ.store x v σ' →
        HasVal.valueOfTy (P := Expression) ρ.factory v ty →
        K { ρ with store := σ' }
  | .cmd (.assume _ e _) => fun ρ =>
      Expression.eval ρ.factory ρ.store e = some (HasBool.ttVal ρ.factory) → K ρ
  | .cmd (.assert _ e _) | .cmd (.check _ e _) => fun ρ =>
      Expression.eval ρ.factory ρ.store e = some (HasBool.ttVal ρ.factory) ∧ K ρ
  | .cmd (.cover ..) | .call .. => fun _ => False

mutual
/-- Weakest precondition of one statement: `K` is owed after it, `Q` at an `exit`. -/
@[expose] def wpStmt (s : Statement) (K Q : Pred) : Pred :=
  match s with
  | .cmd c => wpCmd c K
  | .exit _ _ => Q
  | .block _ b _ => wpBlock b K
  | .ite (.det c) t e _ => fun ρ =>
      (Expression.eval ρ.factory ρ.store c = some (HasBool.ttVal ρ.factory) → wpBlock t K ρ) ∧
      (Expression.eval ρ.factory ρ.store c = some (HasBool.ffVal ρ.factory) → wpBlock e K ρ)
  | _ => fun _ => False

/-- Weakest precondition of a statement list for the postcondition `Q`. -/
@[expose] def wpBlock (ss : Statements) (Q : Pred) : Pred :=
  match ss with
  | [] => Q
  | s :: r => wpStmt s (wpBlock r Q) Q
end

/-! ## The accepted fragment

The variables a statement list mentions are `Block.idents`: the names its statements read,
write or declare. -/

/-- The commands the weakest precondition covers. -/
@[expose] def cmdOk : Command → Bool
  | .cmd (.set _ _ _) => true
  | .cmd (.init _ _ _ _) => true
  | .cmd (.assume _ _ _) => true
  | .cmd (.assert _ _ _) => true
  | .cmd (.check _ _ _) => true
  | .cmd (.cover ..) | .call .. => false

mutual
/-- The statement is in the accepted fragment, where `S` lists the variables that what
    follows it may depend on. -/
@[expose] def stmtOk (S : List Expression.Ident) (s : Statement) : Bool :=
  match s with
  | .cmd c => cmdOk c
  | .exit _ _ => true
  | .block _ b _ =>
      List.disjointB (Block.definedVars (P := Expression) (C := Command) b true) S && blockOk S b
  | .ite (.det _) t e _ =>
      List.disjointB (Block.definedVars (P := Expression) (C := Command) t true) S &&
      List.disjointB (Block.definedVars (P := Expression) (C := Command) e true) S &&
      blockOk S t && blockOk S e
  | _ => false

/-- The statement list is in the accepted fragment. -/
@[expose] def blockOk (S : List Expression.Ident) (ss : Statements) : Bool :=
  match ss with
  | [] => true
  | s :: r =>
      stmtOk (Block.idents r ++ S) s &&
      (r.isEmpty || Block.checkExitsCoveredByBlocks (P := Expression) (CmdT := Command) [] [s]) &&
      blockOk S r
end

/-! ## Why a statement list is outside the fragment -/

mutual
/-- The first reason `stmtOk S s` is false, as a message, or `none` when the statement is
    in the fragment (`stmtWhy_eq_none_iff`). -/
@[expose] def stmtWhy (S : List Expression.Ident) (s : Statement) : Option String :=
  match s with
  | .cmd c =>
    if cmdOk c then none else
      match c with
      | .call .. => some "a call"
      | .cmd (.cover ..) => some "a `cover`"
      | _ => some "a command outside the fragment"
  | .exit _ _ => none
  | .block _ b _ =>
    if !List.disjointB (Block.definedVars (P := Expression) (C := Command) b true) S then
      some "a name that a block declares and a later statement mentions"
    else blockWhy S b
  | .ite (.det _) t e _ =>
    if !(List.disjointB (Block.definedVars (P := Expression) (C := Command) t true) S &&
        List.disjointB (Block.definedVars (P := Expression) (C := Command) e true) S) then
      some "a name that a branch declares and a later statement mentions"
    else match blockWhy S t with
      | some w => some w
      | none => blockWhy S e
  | .ite .nondet _ _ _ => some "a nondeterministic guard"
  | .loop .. => some "a loop"

/-- The first reason `blockOk S ss` is false, as a message, or `none` when the list is in
    the fragment (`blockWhy_eq_none_iff`). -/
@[expose] def blockWhy (S : List Expression.Ident) (ss : Statements) : Option String :=
  match ss with
  | [] => none
  | s :: r =>
    match stmtWhy (Block.idents r ++ S) s with
    | some w => some w
    | none =>
      if !(r.isEmpty ||
          Block.checkExitsCoveredByBlocks (P := Expression) (CmdT := Command) [] [s]) then
        some "an `exit` that statements follow"
      else blockWhy S r
end

/-! ## A condition depends only on some variables -/

/-- `K` reads the store only at the variables of `S`. -/
@[expose] def SupportedOn (S : List Expression.Ident) (K : Pred) : Prop :=
  ∀ ρ ρ' : Imperative.Env Expression, ρ.factory = ρ'.factory →
    (∀ x ∈ S, ρ.store x = ρ'.store x) → K ρ → K ρ'

/-- The condition `K`, at an environment whose runtime factory is over `F`. -/
@[expose] def At (F : Lambda.Factory CoreLParams) (K : Pred) : Pred :=
  fun ρ => ρ.factory.factory = F ∧ K ρ

/-! ## The parts of a procedure's contract -/

/-- Every expression of the list evaluates to `true`: their conjunction, with no trailing
    `True` after the last one. -/
@[expose] def checksHold (es : List Expression.Expr) : Pred :=
  match es with
  | [] => fun _ => True
  | [e] => fun ρ => Expression.eval ρ.factory ρ.store e = some (HasBool.ttVal ρ.factory)
  | e :: r => fun ρ =>
      Expression.eval ρ.factory ρ.store e = some (HasBool.ttVal ρ.factory) ∧ checksHold r ρ

/-- For each variable of the signature, that it holds a value of its declared type. -/
@[expose] def typedFacts (sig : List (Expression.Ident × Lambda.LMonoTy))
    (ρ : Imperative.Env Expression) : List Prop :=
  sig.map fun (x, ty) => ∃ v, ρ.store x = some v ∧ Procedure.valueHasType ty v

/-- For each expression of the list, that it evaluates to `true`. -/
@[expose] def checkFacts (es : List Expression.Expr) (ρ : Imperative.Env Expression) :
    List Prop :=
  es.map fun e => Expression.eval ρ.factory ρ.store e = some (HasBool.ttVal ρ.factory)

end Core.Logic.HoareWP

end -- public section
