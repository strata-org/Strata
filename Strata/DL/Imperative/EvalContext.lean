/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Imperative.Cmd
public import Strata.DL.Imperative.EvalError

namespace Imperative
open Std (ToFormat Format format)

public section

---------------------------------------------------------------------

/-- An entry in a path condition list. Restricts what can appear as a path
    condition to assumptions and variable declarations. -/
inductive PathConditionEntry (P : PureExpr) where
  /-- An assumption with a label, a boolean expression, and the metadata of the `assume` it
      comes from. An assumption that stands for a check (a loop invariant, a callee's
      postcondition) names that check in its metadata (`MetaData.assumedChecks`). -/
  | assumption (label : String) (expr : P.Expr) (md : MetaData P)
  /-- A variable declaration with a name, type, and optional initializer. -/
  | varDecl (name : P.Ident) (ty : P.Ty) (value : ExprOrNondet P)
  /-- A distinctness fact: the given expressions are pairwise distinct.
      Carries a label for parity with `assumption`. -/
  | distinct (label : String) (exprs : List P.Expr)

/-- The label or name identifying a path condition entry. -/
def PathConditionEntry.name {P : PureExpr} [ToFormat P.Ident] : PathConditionEntry P → String
  | .assumption label _ _ => label
  | .varDecl name _ _ => toString (f!"{name}")
  | .distinct label _ => label

@[grind] def PathConditionEntry.beq [DecidableEq P.Ident] [BEq P.Ty] [DecidableEq P.Expr]
    (a b : PathConditionEntry P) : Bool :=
  match a, b with
  | .assumption l1 e1 md1, .assumption l2 e2 md2 => l1 == l2 && e1 == e2 && md1 == md2
  | .varDecl n1 t1 v1, .varDecl n2 t2 v2 => n1 == n2 && t1 == t2 && v1 == v2
  | .distinct l1 es1, .distinct l2 es2 => l1 == l2 && es1 == es2
  | _, _ => false

instance [DecidableEq P.Ident] [BEq P.Ty] [DecidableEq P.Expr] : BEq (PathConditionEntry P) where
  beq := PathConditionEntry.beq

theorem PathConditionEntry.beq_eq {P : PureExpr}
    [DecidableEq P.Ident] [DecidableEq P.Ty] [DecidableEq P.Expr]
    (a b : PathConditionEntry P) : PathConditionEntry.beq a b = true ↔ a = b := by
  solve_beq a b

/-- Structural decidable equality on path-condition entries. Used by the
    incremental encoder's pointer-accelerated delta detection as the fallback
    when pointer identity is inconclusive. -/
instance [DecidableEq P.Ident] [DecidableEq P.Ty] [DecidableEq P.Expr] :
    DecidableEq (PathConditionEntry P) :=
  beq_eq_DecidableEq PathConditionEntry.beq PathConditionEntry.beq_eq

instance [DecidableEq P.Ident] [DecidableEq P.Ty] [DecidableEq P.Expr] :
    LawfulBEq (PathConditionEntry P) where
  eq_of_beq h := (PathConditionEntry.beq_eq _ _).mp h
  rfl := (PathConditionEntry.beq_eq _ _).mpr rfl

/-- Structural equality on path-condition entries, using `ptrFastEq` per field
    so shared fields settle by pointer identity. Per field rather than on the
    entry, since entries are usually fresh wrappers around shared fields. -/
def PathConditionEntry.fastEq {P : PureExpr}
    [DecidableEq P.Ident] [DecidableEq P.Ty] [DecidableEq P.Expr]
    (a b : PathConditionEntry P) : Bool :=
  match a, b with
  | .assumption l1 e1 md1, .assumption l2 e2 md2 =>
    ptrFastEq l1 l2 && ptrFastEq e1 e2 && ptrFastEq md1 md2
  | .varDecl n1 t1 v1, .varDecl n2 t2 v2 =>
    ptrFastEq n1 n2 && ptrFastEq t1 t2 && ptrFastEq v1 v2
  | .distinct l1 es1, .distinct l2 es2 =>
    ptrFastEq l1 l2 && ptrFastEq es1 es2
  | _, _ => false

abbrev PathCondition (P : PureExpr)  := List (PathConditionEntry P)
abbrev PathConditions (P : PureExpr) := List (PathCondition P)

def PathConditionEntry.format' {P} [ToFormat P.Ident] [ToFormat P.Ty] [ToFormat P.Expr] : PathConditionEntry P → Format
  | .assumption label expr _ => f!"({label}, {expr})"
  | .varDecl name ty (.det e) => f!"(init {name} : {ty} := {e})"
  | .varDecl name ty .nondet => f!"(init {name} : {ty})"
  | .distinct label exprs => f!"(distinct {label}: {exprs})"

instance [ToFormat P.Ident] [ToFormat P.Ty] [ToFormat P.Expr] : ToFormat (PathConditionEntry P) where
  format := PathConditionEntry.format'

def PathCondition.format' {P} [ToFormat P.Ident] [ToFormat P.Ty] [ToFormat P.Expr] (m : PathCondition P) : Format :=
  match m with
  | [] => ""
  | [e] => PathConditionEntry.format' e
  | e :: rest =>
    f!"{PathConditionEntry.format' e}\n" ++ PathCondition.format' rest

def PathConditions.format' {P} [ToFormat P.Ident] [ToFormat P.Ty] [ToFormat P.Expr] (ms : PathConditions P) : Format :=
  match ms with
  | [] => ""
  | [m] => f!"[{PathCondition.format' m}]"
  | m :: rest =>
    f!"[{PathCondition.format' m}]\n" ++
    PathConditions.format' rest

instance [ToFormat P.Ident] [ToFormat P.Ty] [ToFormat P.Expr] : ToFormat (PathCondition P) where
  format p := PathCondition.format' p

instance [ToFormat P.Ident] [ToFormat P.Ty] [ToFormat P.Expr] : ToFormat (PathConditions P) where
  format p := PathConditions.format' p

def PathConditions.newest (ps : PathConditions P) : PathCondition P :=
  match ps with
  | [] => []
  | p :: _ => p

def PathConditions.pop (ps : PathConditions P) : PathConditions P :=
  match ps with
  | [] => []
  | _ :: rest => rest

def PathConditions.push (ps : PathConditions P) (p : PathCondition P): PathConditions P :=
  p :: ps

def PathConditions.addEntry (ps : PathConditions P) (e : PathConditionEntry P) : PathConditions P :=
  match ps with
  | [] => [[e]]
  | p :: ps => (p ++ [e]) :: ps

def PathConditions.addInNewest (ps : PathConditions P) (m : PathCondition P) : PathConditions P :=
  let new := ps.newest ++ m
  let ps := ps.pop
  ps.push new

/-- Remove path condition entries with specified names -/
def PathConditions.removeByNames [ToFormat P.Ident] (ps : PathConditions P) (names : List String) : PathConditions P :=
  let names : Std.HashSet String := Std.HashSet.ofList names
  ps.map (fun pc => pc.filter (fun e => !names.contains e.name))

/-- A path-condition accumulator whose scopes are each stored reversed
    (most-recent-first), so that growing the newest scope is O(1).

    Invariant: every scope in `scopes` is stored most-recent-first.
    The methods (`push`, `prepend`, `addInNewest`) maintain this.
    Constructing this struct directly, bypasses these operations, so
    the caller is responsible for supplying scopes already in
    most-recent-first order. -/
structure RevPathConditions (P : PureExpr) where
  scopes : PathConditions P

def RevPathConditions.newest (r : RevPathConditions P) : PathCondition P :=
  match r.scopes with
  | [] => []
  /- Since we're emitting a PathCondition, we need to output the insertion order. -/
  | p :: _ => p.reverse

def RevPathConditions.pop (r : RevPathConditions P) : RevPathConditions P :=
  match r.scopes with
  | [] => ⟨[]⟩
  | _ :: rest => ⟨rest⟩

def RevPathConditions.push (r : RevPathConditions P) (p : PathCondition P) : RevPathConditions P :=
  /- RevPathConditions store an individual PathCondition in reversed order. -/
  ⟨p.reverse :: r.scopes⟩

def RevPathConditions.prepend (r : RevPathConditions P) (e : PathConditionEntry P) : RevPathConditions P :=
  match r.scopes with
  /- Add a scope if it does not already exist. -/
  | [] => ⟨[[e]]⟩
  | p :: rest => ⟨(e :: p) :: rest⟩

def RevPathConditions.addInNewest (r : RevPathConditions P) (m : PathCondition P) : RevPathConditions P :=
  match r.scopes with
  /- Add a scope if it does not already exist. -/
  | [] => ⟨[m.reverse]⟩
  | _  => m.foldl (·.prepend ·) r

def RevPathConditions.consume (r : RevPathConditions P) : PathConditions P :=
  /- Since we're emitting PathConditions, we need to reverse each scope to be in insertion order. -/
  r.scopes.map (·.reverse)

inductive PropertyType where
  | cover
  | assert
  | divisionByZero
  | arithmeticOverflow
  | outOfBoundsAccess
  deriving Repr, DecidableEq

/-- Whether an unreachable path counts as pass for this property type.
    Assertions pass vacuously when unreachable; covers fail. -/
def PropertyType.passWhenUnreachable : PropertyType → Bool
  | .assert | .divisionByZero | .arithmeticOverflow | .outOfBoundsAccess => true
  | .cover => false

instance : ToFormat PropertyType where
  format p := match p with
    | .cover => "cover"
    | .assert => "assert"
    | .divisionByZero => "division by zero check"
    | .arithmeticOverflow => "arithmetic overflow check"
    | .outOfBoundsAccess => "out-of-bounds access check"

/-- Convert a `MetaData` entry's property-type classification string to the
    `PropertyType` enum. Falls back to `.assert` when the metadata carries
    no classification or an unrecognized string; callers that emit
    propertyType classifications should add a matching arm here. -/
def convertMetaDataPropertyType {P : PureExpr} [BEq P.Ident]
    (md : MetaData P) : PropertyType :=
  match md.getPropertyType with
  | some s =>
    if s == MetaData.divisionByZero then .divisionByZero
    else if s == MetaData.arithmeticOverflow then .arithmeticOverflow
    else if s == MetaData.outOfBoundsAccess then .outOfBoundsAccess
    else .assert
  | none => .assert

/--
A proof obligation can be discharged by some backend solver or a dedicated
decision procedure or via denotation into Lean.
-/
structure ProofObligation (P : PureExpr) where
  label : String
  property : PropertyType
  assumptions : PathConditions P
  obligation : P.Expr
  metadata : MetaData P

instance [DecidableEq P.Ident] [BEq P.Ty] [DecidableEq P.Expr] : BEq (ProofObligation P) where
  beq a b :=
    a.label == b.label &&
    a.assumptions == b.assumptions &&
    a.obligation == b.obligation &&
    a.metadata == b.metadata

instance [ToFormat P.Ident] [ToFormat P.Ty] [ToFormat P.Expr] : ToFormat (ProofObligation P) where
  format ob := f!"Label: {ob.label}\n\
                  Property : {ob.property}\n\
                  Assumptions: {PathConditions.format' ob.assumptions}\n\
                  Obligation: {ob.obligation}\n\
                  Metadata: {ob.metadata}\n"

abbrev ProofObligations (P : PureExpr) := Array (ProofObligation P)

/-- The check command of a proof obligation: a `cover` of the obligation when its property is
    a cover, a check-only assertion (`check`) of it otherwise, with the obligation's label and
    metadata. -/
@[expose] def ProofObligation.toCheckCmd {P : PureExpr} (ob : ProofObligation P) : Cmd P :=
  if ob.property == PropertyType.cover
  then Cmd.cover ob.label ob.obligation ob.metadata
  else Cmd.check ob.label ob.obligation ob.metadata

---------------------------------------------------------------------

class EvalContext (P : PureExpr) (State : Type) where
  /- Evaluation utilities -/
  eval              : State → P.Expr → P.Expr
  updateError       : State → EvalError P → State
  lookupError       : State → Option (EvalError P)
  update            : State → P.Ident → P.Ty → P.Expr → State
  lookup            : State → P.Ident → Option P.TypedExpr
  preprocess        : State → Cmd P → P.Expr → (P.Expr × State)
  genFreeVar        : State → P.Ident → P.Ty → (P.Expr × State)
  denoteBool        : P.Expr → Option Bool

  addWarning        : State → EvalWarning P → State

  /- Path conditions and proof obligations collected during evaluation -/
  getPathConditions : State → (PathConditions P)
  addPathCondition  : State → (PathCondition P) → State
  deferObligation   : State → (ProofObligation P) → State

  /-- Whether concrete execution (`Cmd.run`) should continue past a failed
      assertion, recording it rather than halting on the first failure.
      Defaults to `false`, preserving the halt-on-first-failure behavior. An
      instance opts into multi-failure collection by overriding this together
      with `recordAssertFailure`. If you override this to return `true` without
      also overriding `recordAssertFailure`, failed assertions are silently
      dropped. -/
  continuePastAssert : State → Bool := fun _ => false
  /-- Record a failed assertion (by label, evaluated condition, and the
      statement's metadata) *without* halting execution. Only consulted by
      `Cmd.run` when `continuePastAssert` returns `true`; the default is a no-op
      since the default `continuePastAssert` never triggers it. The metadata lets
      a consumer resolve the failure's source location without going through the
      label. -/
  recordAssertFailure : State → String → P.Expr → MetaData P → State := fun s _ _ _ => s
  /-- An explanation, for a diagnostic, of why the condition `e` of an `assert` or `assume` did
      not reduce to a Boolean in concrete execution (`Cmd.run`), when the context can give one.
      The default gives none. -/
  explainUnreduced : State → P.Expr → Option String := fun _ _ => none

  /-- Whether concrete execution (`Cmd.run`) should treat `assume` statements as
      no-ops instead of enforcing them. Defaults to `false` (assumes are
      enforced: a false or non-boolean assume is a runtime error). When `true`,
      assumes are skipped entirely — useful for driving a contract-lowered
      program concretely, where verification-scaffolding assumes (e.g. an
      `assume false` in the body of a `requires false` procedure) would
      otherwise derail execution even though the property under test is an
      assertion, not the assume. -/
  ignoreAssume : State → Bool := fun _ => false

  /-- Whether symbolic evaluation (`Cmd.eval`) keeps an assumption with this label in the path
      condition when its condition evaluates to `true`, where it otherwise drops it. Defaults
      to `false`. An instance returns `true` for the labels a later check reads in an
      obligation's path condition, so that the check sees every path the assumption is on. -/
  keepsTrueAssume : String → Bool := fun _ => false

  -- /-- If two states give the same result to all `lookup` calls, they also
  -- give the same result to all `eval` calls. -/
  -- lookupEval : (s1 : State) → (s2 : State) → (∀ x, lookup s1 x = lookup s2 x) →
  --              (∀ e, eval s1 e = eval s2 e)

---------------------------------------------------------------------

end -- public section
end Imperative
