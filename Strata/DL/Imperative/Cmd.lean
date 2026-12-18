/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Imperative.EventKind
public import Strata.DL.Imperative.MetaData
public import Strata.DL.Imperative.HasVars
public import Strata.Util.ListMap
public import Strata.DL.Imperative.ExprOrNondet

---------------------------------------------------------------------

namespace Imperative

public section


/-! # Imperative Dialect

This dialect defines basic constructs for capturing the semantics of imperative
programs. These constructs are parameterized by `PureExpr`, which can be
instantiated with any language construct that does not have side-effects.
-/


/-! ## Assertion and cover identity -/

/-- An assertion identifier: the label and metadata attached to an `assert`
    command. Metadata carries the source location, so assertions at different
    source positions have different identifiers even when labels are reused. The
    identifier does not depend on the asserted expression, so a phase that
    rewrites the expression but keeps the metadata keeps the identifier. Cover
    identifiers (`CoverId`) are the same type. -/
structure AssertId (P : PureExpr) where
  label : String
  md    : MetaData P

/-- A cover identifier: the label and metadata attached to a `cover` command,
    the same type as `AssertId`, with the same meaning for covers. -/
abbrev CoverId (P : PureExpr) := AssertId P

/-- The identifier without its message-only metadata: the fields that shape how a check's
    results are reported but do not tell checks apart. There is one, `MetaData.onlyCheck`. -/
def AssertId.eraseMessageOnly [BEq P.Ident] (a : AssertId P) : AssertId P :=
  { a with md := a.md.eraseAllElems MetaData.onlyCheck }

/-- **Whether two identifiers name the same check**: same label, and the same metadata once
    the message-only fields are erased (`AssertId.eraseMessageOnly`). The verifier adds
    `MetaData.onlyCheck` only to a check whose label and metadata no other check of the program
    has, so erasing it maps each marked check back to its own identifier. Program text can
    also write that field (`@[symExecOnlyCheck]`); two parsed checks still differ by their
    source locations, so erasing it merges none of them. A program built through the API that
    writes the field on only one of two checks otherwise equal (same label and metadata) is
    outside this: erasing it makes them one check. -/
def AssertId.sameCheck [DecidableEq P.Ident] [DecidableEq P.Expr] (a b : AssertId P) : Bool :=
  a.label == b.label && a.eraseMessageOnly.md == b.eraseMessageOnly.md

/-! ## Commands

Commands form the core of the Imperative dialect. They include constructs for
variable declaration and assignment, and assertions and assumptions.
-/

/--
A an atomic command in the `Imperative` dialect.

Commands don't create local control flow, and are typically used as a parameter
to `Imperative.Stmt` or other similar types.
-/
inductive Cmd (P : PureExpr) : Type where
  /-- Define a variable called `name` with type `ty` and value `e`.
      When `e` is `.nondet`, the variable is initialized with an arbitrary value. -/
  | init     (name : P.Ident) (ty : P.Ty) (e : ExprOrNondet P) (md : (MetaData P))
  /-- Assign `e` to a pre-existing variable `name`.
      When `e` is `.nondet`, assigns an arbitrary value (havoc semantics). -/
  | set      (loc : P.Location) (e : ExprOrNondet P) (md : (MetaData P))
  /-- Observe condition `b` at this point, as an event of kind `kind`. The state
    is unchanged whatever `b` evaluates to; the kind tells analyses how to read
    the observation (see `EventKind`). -/
  | event    (kind : EventKind) (label : String) (b : P.Expr) (md : (MetaData P))

/-- Checks if condition `b` is true on _all_ paths on which this command is
  encountered. Reports an error if `b` does not hold on _any_ of these paths. -/
@[match_pattern] abbrev Cmd.assert {P : PureExpr} (label : String) (b : P.Expr)
    (md : MetaData P) : Cmd P :=
  .event .assert label b md

/-- Checks if condition `b` is true on _all_ paths on which this command is
  encountered, exactly as `assert` does. Phases use it for the checks they insert that the
  source program does not state. -/
@[match_pattern] abbrev Cmd.check {P : PureExpr} (label : String) (b : P.Expr)
    (md : MetaData P) : Cmd P :=
  .event .check label b md

/-- Checks after this command ignore any execution state in which `b` is not
  true. -/
@[match_pattern] abbrev Cmd.assume {P : PureExpr} (label : String) (b : P.Expr)
    (md : MetaData P) : Cmd P :=
  .event .assume label b md

/-- Checks if there _exists_ a path that reaches this command and condition `b` is
  true. Reports an error otherwise. This is the dual of `assert`, and can be
  used for coverage analysis. -/
@[match_pattern] abbrev Cmd.cover {P : PureExpr} (label : String) (b : P.Expr)
    (md : MetaData P) : Cmd P :=
  .event .cover label b md

/-- Case analysis on a command with one case per event kind, the default for `cases`:
    `cases c` gives the goals `init`, `set`, `assert`, `check`, `assume` and `cover`. Use
    `cases c using Cmd.casesOn` for a single `event` case. -/
@[elab_as_elim, cases_eliminator] def Cmd.casesKind {P : PureExpr} {motive : Cmd P → Sort u}
    (c : Cmd P)
    (init : ∀ name ty e md, motive (.init name ty e md))
    (set : ∀ name e md, motive (.set name e md))
    (assert : ∀ label b md, motive (.assert label b md))
    (check : ∀ label b md, motive (.check label b md))
    (assume : ∀ label b md, motive (.assume label b md))
    (cover : ∀ label b md, motive (.cover label b md)) :
    motive c :=
  match c with
  | .init name ty e md => init name ty e md
  | .set name e md => set name e md
  | .assert label b md => assert label b md
  | .check label b md => check label b md
  | .assume label b md => assume label b md
  | .cover label b md => cover label b md

/-- Two assertions are equal exactly when their labels, conditions and metadata are. -/
theorem Cmd.assert.injEq {P : PureExpr} (l : String) (b : P.Expr) (md : MetaData P)
    (l' : String) (b' : P.Expr) (md' : MetaData P) :
    (Cmd.assert l b md = Cmd.assert l' b' md') = (l = l' ∧ b = b' ∧ md = md') := by
  simp [Cmd.event.injEq]

/-- Two check-only assertions are equal exactly when their labels, conditions and metadata
    are. -/
theorem Cmd.check.injEq {P : PureExpr} (l : String) (b : P.Expr) (md : MetaData P)
    (l' : String) (b' : P.Expr) (md' : MetaData P) :
    (Cmd.check l b md = Cmd.check l' b' md') = (l = l' ∧ b = b' ∧ md = md') := by
  simp [Cmd.event.injEq]

/-- Two assumptions are equal exactly when their labels, conditions and metadata are. -/
theorem Cmd.assume.injEq {P : PureExpr} (l : String) (b : P.Expr) (md : MetaData P)
    (l' : String) (b' : P.Expr) (md' : MetaData P) :
    (Cmd.assume l b md = Cmd.assume l' b' md') = (l = l' ∧ b = b' ∧ md = md') := by
  simp [Cmd.event.injEq]

/-- Two covers are equal exactly when their labels, conditions and metadata are. -/
theorem Cmd.cover.injEq {P : PureExpr} (l : String) (b : P.Expr) (md : MetaData P)
    (l' : String) (b' : P.Expr) (md' : MetaData P) :
    (Cmd.cover l b md = Cmd.cover l' b' md') = (l = l' ∧ b = b' ∧ md = md') := by
  simp [Cmd.event.injEq]

abbrev Cmds (P : PureExpr) := List (Cmd P)

instance [Inhabited P.Ident]: Inhabited (Cmd P) where
  default := .set (P.ofIdent default) .nondet default

@[grind] def Cmd.beq [BEq P.Ident] [BEq P.Location] [BEq P.Ty] [BEq P.Expr] [BEq (MetaData P)]
    (a b : Cmd P) : Bool :=
  match a, b with
  | .init n1 t1 e1 md1, .init n2 t2 e2 md2 =>
    n1 == n2 && t1 == t2 && e1 == e2 && md1 == md2
  | .set n1 e1 md1, .set n2 e2 md2 => n1 == n2 && e1 == e2 && md1 == md2
  | .event k1 l1 b1 md1, .event k2 l2 b2 md2 =>
    k1 == k2 && l1 == l2 && b1 == b2 && md1 == md2
  | _, _ => false

instance [BEq P.Ident] [BEq P.Location] [BEq P.Ty] [BEq P.Expr] [BEq (MetaData P)] : BEq (Cmd P) where
  beq := Cmd.beq

theorem Cmd.beq_eq {P : PureExpr} [DecidableEq P.Ident] [DecidableEq P.Ty] [DecidableEq P.Expr]
    (a b : Cmd P) : Cmd.beq a b = true ↔ a = b := by
  solve_beq a b

instance [DecidableEq P.Ident] [DecidableEq P.Ty] [DecidableEq P.Expr] : DecidableEq (Cmd P) :=
  beq_eq_DecidableEq Cmd.beq Cmd.beq_eq

instance [DecidableEq P.Ident] [DecidableEq P.Ty] [DecidableEq P.Expr] : LawfulBEq (Cmd P) where
  eq_of_beq h := (Cmd.beq_eq _ _).mp h
  rfl := (Cmd.beq_eq _ _).mpr rfl

---------------------------------------------------------------------

def Cmd.getMetaData (c : Cmd P) : MetaData P :=
  match c with
  | .init _ _ _ md | .set _ _ md
  | .event _ _ _ md =>
   md

/-- The declared types of the `init` commands in `c`: a singleton for `init`,
    empty otherwise. -/
@[expose] def Cmd.initTypes (c : Cmd P) : List P.Ty :=
  match c with
  | .init _ ty _ _ => [ty]
  | _ => []

instance (P : PureExpr) : HasInitTypesImp P (Cmd P) where
  initTypes := Cmd.initTypes

/-- The expressions `c` reads: the initializer or right-hand side of `init` and `set` when
    deterministic, and the condition of `assert`, `assume` and `cover`. -/
def Cmd.readExprs (c : Cmd P) : List P.Expr :=
  match c with
  | .init _ _ e _ | .set _ e _ => e.toList
  | .event _ _ e _ => [e]

---------------------------------------------------------------------

/-! ## Identifier renaming

Representation-agnostic machinery for renaming identifiers in expressions and
commands. Everything is generic over the substitution/free-variable interfaces
(`HasSubstFvar`, `HasFvar`), so a rename pass over any program representation can
instantiate these definitions rather than re-deriving them. -/

/-- Resolve an identifier through the rename list: `a ↦ b` for the FIRST
`(a, b) ∈ subst`, else `x ↦ x`. -/
@[expose] def renameLookup {P : PureExpr}
    (subst : List (P.Ident × P.Ident)) (x : P.Ident) : P.Ident :=
  (Map.find? subst x).getD x

/-- The substitution map for a simultaneous rename: each source ident maps to its
target as a free variable. -/
@[expose] def substMapOf {P : PureExpr} [HasFvar P]
    (subst : List (P.Ident × P.Ident)) : Map P.Ident P.Expr :=
  Map.fmap HasFvar.mkFvar subst

/-- Rename references in an expression through the rename list, **simultaneously**
(first match per variable, no cascading): each free variable `a` is replaced by
`b` for the FIRST `(a, b) ∈ subst`, in a single pass. Uses the name-level
`renameFvars` rather than a left fold of single substitutions so the syntactic
rename matches the first-match `renameLookup` used on the store side, and
preserves each occurrence's type annotation. -/
@[expose] def substFvarManyExpr {P : PureExpr} [HasSubstFvar P]
    (subst : List (P.Ident × P.Ident)) (e : P.Expr) : P.Expr :=
  HasSubstFvar.renameFvars e subst

/-- Simultaneously rename references in an `ExprOrNondet` through the rename list. -/
@[expose] def ExprOrNondet.substIdentMany {P : PureExpr} [HasSubstFvar P]
    (subst : List (P.Ident × P.Ident)) (e : ExprOrNondet P) : ExprOrNondet P :=
  match e with
  | .det e => .det (substFvarManyExpr subst e)
  | .nondet => .nondet

/-- Simultaneously rename references in a command through the rename list. Value
positions are rewritten through `substFvarManyExpr`; the `set` binder target
follows the rename via `renameLookup` (so a `set x` after an `init x` generated as
`x'` becomes `set x'`). The `init` binder name is left unchanged — renaming the
declaring occurrence is the caller's responsibility, so the init binder must not
appear as a rename *source* here (otherwise later references would be renamed
while the declaration is not, leaving them dangling). -/
@[expose] def Cmd.substIdentMany {P : PureExpr} [HasSubstFvar P]
    (subst : List (P.Ident × P.Ident)) (c : Cmd P) : Cmd P :=
  match c with
  | .init name ty e md => .init name ty (ExprOrNondet.substIdentMany subst e) md
  | .set name e md => .set (P.mapLocIdent (renameLookup subst) name) (ExprOrNondet.substIdentMany subst e) md
  | .assert label b md => .assert label (substFvarManyExpr subst b) md
  | .check label b md => .check label (substFvarManyExpr subst b) md
  | .assume label b md => .assume label (substFvarManyExpr subst b) md
  | .cover label b md => .cover label (substFvarManyExpr subst b) md

---------------------------------------------------------------------

class HasPassiveCmds (P : PureExpr) (CmdT : Type) where
  assume : String → P.Expr → MetaData P → CmdT
  assert : String → P.Expr → MetaData P → CmdT
  /-- A check-only assertion: checked exactly like `assert`. -/
  check : String → P.Expr → MetaData P → CmdT

instance : HasPassiveCmds P (Cmd P) where
  assume l e md := .assume l e md
  assert l e md := .assert l e md
  check l e md := .check l e md

class HasHavoc (P : PureExpr) (CmdT : Type) where
  havoc : P.Ident → MetaData P → CmdT

instance : HasHavoc P (Cmd P) where
  havoc x md := .set (P.ofIdent x) .nondet md

/-- Declare a variable with a given type and value (deterministic or non-deterministic). -/
class HasInit (P : PureExpr) (CmdT : Type) where
  init : P.Ident → P.Ty → ExprOrNondet P → MetaData P → CmdT

instance : HasInit P (Cmd P) where
  init x ty e md := .init x ty e md

---------------------------------------------------------------------

/--
A call argument is either an input expression, an in-out variable, or an
output variable.
-/
inductive CallArg (P : PureExpr) where
  /-- An input argument: a by-value expression. -/
  | inArg (e : P.Expr)
  /-- An input-output argument: a mutable variable passed by reference. -/
  | inoutArg (id : P.Ident)
  /-- An output-only argument: a variable whose final value is returned to the caller. -/
  | outArg (id : P.Ident)

@[grind] def CallArg.beq [BEq P.Expr] [BEq P.Ident] (a b : CallArg P) : Bool :=
  match a, b with
  | .inArg e1, .inArg e2 => e1 == e2
  | .inoutArg id1, .inoutArg id2 => id1 == id2
  | .outArg id1, .outArg id2 => id1 == id2
  | _, _ => false

instance [BEq P.Expr] [BEq P.Ident] : BEq (CallArg P) where
  beq := CallArg.beq

theorem CallArg.beq_eq {P : PureExpr} [DecidableEq P.Expr] [DecidableEq P.Ident]
    (a b : CallArg P) : CallArg.beq a b = true ↔ a = b := by
  solve_beq a b

instance [DecidableEq P.Expr] [DecidableEq P.Ident] : DecidableEq (CallArg P) :=
  beq_eq_DecidableEq CallArg.beq CallArg.beq_eq

instance [DecidableEq P.Expr] [DecidableEq P.Ident] : LawfulBEq (CallArg P) where
  eq_of_beq h := (CallArg.beq_eq _ _).mp h
  rfl := (CallArg.beq_eq _ _).mpr rfl

namespace CallArg

/-- A call argument with `f` applied to its input expression. -/
@[expose] def mapInput (f : P.Expr → P.Expr) : CallArg P → CallArg P
  | .inArg e => .inArg (f e)
  | .inoutArg id => .inoutArg id
  | .outArg id => .outArg id

def getInArgs (args : List (CallArg P)) : List P.Expr :=
  args.filterMap fun | .inArg e => some e | _ => none

@[expose] def getInoutArgs (args : List (CallArg P)) : List P.Ident :=
  args.filterMap fun | .inoutArg id => some id | _ => none

@[expose] def getOutArgs (args : List (CallArg P)) : List P.Ident :=
  args.filterMap fun | .outArg id => some id | _ => none

@[expose] def getLhs (args : List (CallArg P)) : List P.Ident :=
  args.filterMap fun | .inoutArg id | .outArg id => some id | _ => none

/-- The arguments a call passes for its callee's input formals, in order: its `in`
    and `inout` arguments. -/
@[expose] def inputArgs (args : List (CallArg P)) : List (CallArg P) :=
  args.filter fun | .outArg _ => false | _ => true

/-- The arguments a call passes for its callee's output formals, in order: its
    `inout` and `out` arguments. -/
@[expose] def resultArgs (args : List (CallArg P)) : List (CallArg P) :=
  args.filter fun | .inArg _ => false | _ => true

def replaceInArgs (args : List (CallArg P)) (newExprs : List P.Expr) : List (CallArg P) :=
  go args newExprs
where
  go : List (CallArg P) → List P.Expr → List (CallArg P)
  | [], _ => []
  | .inArg _ :: rest, e :: es => .inArg e :: go rest es
  | .inArg e :: rest, [] => .inArg e :: go rest []
  -- `getInputExprs` emits a slot for each `inoutArg` too; consume it (keeping
  -- the id) so the cursor stays aligned with the `inArg` positions.
  | .inoutArg id :: rest, _ :: es => .inoutArg id :: go rest es
  | a :: rest, es => a :: go rest es

theorem replaceInArgs_length (args : List (CallArg P)) (newExprs : List P.Expr) :
    (replaceInArgs args newExprs).length = args.length := by
  simp only [replaceInArgs]
  suffices h : ∀ es, (replaceInArgs.go args es).length = args.length from h newExprs
  induction args with
  | nil => simp [replaceInArgs.go]
  | cons a rest ih =>
    intro es
    match a, es with
    | .inArg _, e :: es => simp [replaceInArgs.go, ih]
    | .inArg _, [] => simp [replaceInArgs.go, ih]
    | .inoutArg _, e :: es => simp [replaceInArgs.go, ih]
    | .inoutArg _, [] => simp [replaceInArgs.go, ih]
    | .outArg _, es => simp [replaceInArgs.go, ih]

end CallArg

/--
Extend Imperative's commands by adding a procedure call.
-/
inductive CmdExt (P : PureExpr) where
  /-- A standard imperative command. -/
  | cmd (c : Cmd P)
  /-- A procedure call with the given name and arguments.  `tyArgs` is the
      instantiation of the callee's type parameters, positionally, when the call
      is type-annotated (`some []` for a monomorphic callee), and `none` when it
      is not.  Each type argument is a monotype (for Core, `.forAll [] _`), which
      may mention the caller's own type variables.  Only the type checker
      annotates a call: front ends and transforms that build a call pass `none`,
      and the checker overwrites any `tyArgs` it is given with one monotype per
      callee type parameter, in order.  Printing and parsing ignore `tyArgs`, as
      they do the other annotations the type checker infers, so a printed checked
      program reads back with `none`. -/
  | call (procName : String) (tyArgs : Option (List P.Ty)) (args : List (CallArg P))
         (md : MetaData P)

@[grind] def CmdExt.beq [BEq P.Ident] [BEq P.Ty] [BEq P.Expr] [BEq (MetaData P)]
    (a b : CmdExt P) : Bool :=
  match a, b with
  | .cmd c1, .cmd c2 => c1 == c2
  | .call n1 tys1 args1 md1, .call n2 tys2 args2 md2 =>
    n1 == n2 && tys1 == tys2 && args1 == args2 && md1 == md2
  | _, _ => false

instance [BEq P.Ident] [BEq P.Ty] [BEq P.Expr] [BEq (MetaData P)] : BEq (CmdExt P) where
  beq := CmdExt.beq

theorem CmdExt.beq_eq {P : PureExpr} [DecidableEq P.Ident] [DecidableEq P.Ty] [DecidableEq P.Expr]
    (a b : CmdExt P) : CmdExt.beq a b = true ↔ a = b := by
  solve_beq a b

instance [DecidableEq P.Ident] [DecidableEq P.Ty] [DecidableEq P.Expr] : DecidableEq (CmdExt P) :=
  beq_eq_DecidableEq CmdExt.beq CmdExt.beq_eq

instance : HasPassiveCmds P (CmdExt P) where
  assert l e md := .cmd (.assert l e md)
  assume l e md := .cmd (.assume l e md)
  check l e md := .cmd (.check l e md)

instance : HasHavoc P (CmdExt P) where
  havoc x md := .cmd (.set (P.ofIdent x) .nondet md)

instance : HasInit P (CmdExt P) where
  init x ty e md := .cmd (.init x ty e md)

/-- The declared init-types of a `CmdExt`: those of the wrapped command; a
    procedure `call` initializes nothing. -/
@[expose] def CmdExt.initTypes (c : CmdExt P) : List P.Ty :=
  match c with
  | .cmd c => Cmd.initTypes c
  | .call _ _ _ _ => []

instance (P : PureExpr) : HasInitTypesImp P (CmdExt P) where
  initTypes := CmdExt.initTypes

---------------------------------------------------------------------

mutual
/-- Get all variables accessed by `c`. -/
@[expose] def Cmd.getVars [HasFvars P] (c : Cmd P) : List P.Ident :=
  match c with
  | .init _ _ e _ => e.getVars
  | .set loc e _ => P.locFvars loc ++ e.getVars
  | .assert _ e _ => HasFvars.getFvars e
  | .check _ e _ => HasFvars.getFvars e
  | .assume _ e _ => HasFvars.getFvars e
  | .cover _ e _ => HasFvars.getFvars e

def Cmds.getVars [HasFvars P] (cs : Cmds P) : List P.Ident :=
  match cs with
  | [] => []
  | c :: crest => Cmd.getVars c ++ Cmds.getVars crest
  termination_by (sizeOf cs)
end


/-- Get all variables defined by the command `c`. -/
@[expose] def Cmd.definedVars (c : Cmd P) : List P.Ident :=
  match c with
  | .init name _ _ _ => [name]
  | _ => []

/-- Get all variables defined by commands `cs`. -/
@[expose] def Cmds.definedVars (cs : Cmds P) : List P.Ident :=
  match cs with
  | [] => []
  | c :: crest => Cmd.definedVars c ++ Cmds.definedVars crest
  termination_by (sizeOf cs)

/-- Get all variables modified by the command `c`. -/
@[expose] def Cmd.modifiedVars (c : Cmd P) : List P.Ident :=
  match c with
  | .init _ _ _ _ => []
  | .set name _ _ => P.locVars name
  | .assert _ _ _ => []
  | .check _ _ _ => []
  | .assume _ _ _ => []
  | .cover _ _ _ => []

/-- Get all variables modified by commands `cs`. -/
def Cmds.modifiedVars (cs : Cmds P) : List P.Ident :=
  match cs with
  | [] => []
  | c :: crest => Cmd.modifiedVars c ++ Cmds.modifiedVars crest
  termination_by (sizeOf cs)

/-- The variables the command `c` reads, writes or declares. -/
@[expose] def Cmd.vars [HasFvars P] (c : Cmd P) : List P.Ident :=
  Cmd.definedVars c ++ Cmd.modifiedVars c ++ Cmd.getVars c

/-- The annotated free-variable reads of an `ExprOrNondet`. -/
@[expose] def ExprOrNondet.getTypedVars [HasFvars P] (e : ExprOrNondet P) :
    List (P.Ident × P.Ty) :=
  match e with
  | .det e => HasFvars.getTypedFvars e
  | .nondet => []

/-- The annotated free-variable reads of the command `c`. -/
@[expose] def Cmd.getTypedVars [HasFvars P] (c : Cmd P) : List (P.Ident × P.Ty) :=
  match c with
  | .init _ _ e _ => e.getTypedVars
  | .set _ e _ => e.getTypedVars
  | .assert _ e _ => HasFvars.getTypedFvars e
  | .check _ e _ => HasFvars.getTypedFvars e
  | .assume _ e _ => HasFvars.getTypedFvars e
  | .cover _ e _ => HasFvars.getTypedFvars e

/-- The variable the command `c` defines, with its declared type. -/
@[expose] def Cmd.typedDefinedVars (c : Cmd P) : List (P.Ident × P.Ty) :=
  match c with
  | .init name ty _ _ => [(name, ty)]
  | _ => []

instance (P : PureExpr) [HasFvars P] : HasVarsImp P (Cmd P) where
  definedVars c _ := Cmd.definedVars c
  modifiedVars := Cmd.modifiedVars
  readVars := Cmd.getVars

instance (P : PureExpr) [HasFvars P] : HasTypedVarsImp P (Cmd P) where
  typedReadVars := Cmd.getTypedVars
  typedDefinedVars := Cmd.typedDefinedVars

mutual
/-- Get all operator/function names referenced by `c`. -/
@[expose] def Cmd.getOps [HasOps P] (c : Cmd P) : List P.Ident :=
  match c with
  | .init _ _ (.det e) _ => HasOps.getOps e
  | .init _ _ .nondet _ => []
  | .set _ (.det e) _ => HasOps.getOps e
  | .set _ .nondet _ => []
  | .assert _ e _ => HasOps.getOps e
  | .check _ e _ => HasOps.getOps e
  | .assume _ e _ => HasOps.getOps e
  | .cover _ e _ => HasOps.getOps e

def Cmds.getOps [HasOps P] (cs : Cmds P) : List P.Ident :=
  match cs with
  | [] => []
  | c :: crest => Cmd.getOps c ++ Cmds.getOps crest
  termination_by (sizeOf cs)
end

instance (P : PureExpr) [HasOps P] : HasOpsImp P (Cmd P) where
  getOps := Cmd.getOps

instance (P : PureExpr) [HasOps P] : HasOpsImp P (Cmds P) where
  getOps := Cmds.getOps

---------------------------------------------------------------------

open Std (ToFormat Format format)

def formatExprOrNondet (P : PureExpr) (e : ExprOrNondet P)
    [ToFormat P.Expr] : Format :=
  match e with
  | .det e => format e
  | .nondet => f!"*"

instance [ToFormat P.Expr] : ToFormat (ExprOrNondet P) where
  format e := formatExprOrNondet P e

def formatCmd (P : PureExpr) (c : Cmd P)
    [ToFormat P.Ident] [ToFormat P.Expr] [ToFormat P.Ty] : Format :=
  match c with
  | .init name ty (.det e) _md => f!"init ({name} : {ty}) := {e}"
  | .init name ty .nondet _md => f!"init ({name} : {ty})"
  | .set name (.det e) _md => f!"{(P.toIdent? name).map (fun x => format x) |>.getD "<location>"} := {e}"
  | .set name .nondet _md => f!"havoc {(P.toIdent? name).map (fun x => format x) |>.getD "<location>"}"
  | .assert label b _md => f!"assert [{label}] {b}"
  | .check label b _md => f!"check [{label}] {b}"
  | .assume label b _md => f!"assume [{label}] {b}"
  | .cover label b _md => f!"cover [{label}] {b}"

instance [ToFormat P.Ident] [ToFormat P.Expr] [ToFormat P.Ty]
        : ToFormat (Cmd P) where
  format c := formatCmd P c

def formatCmds (P : PureExpr) (cs : Cmds P)
    [ToFormat P.Ident] [ToFormat P.Expr] [ToFormat P.Ty] : Format :=
  match cs with
  | [] => f!""
  | c :: crest => f!"{formatCmd P c}{Format.line}{formatCmds P crest}"

instance [ToFormat P.Ident] [ToFormat P.Expr] [ToFormat P.Ty]
        : ToFormat (Cmds P) where
  format cs := formatCmds P cs

---------------------------------------------------------------------

end -- public section
end Imperative
