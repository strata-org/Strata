/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import Strata.Pipeline.Messages

public import Strata.DL.Imperative.MetaData
public import Strata.Languages.Core.Expressions
import Strata.Util.Tactics
public import StrataDDM.Util.Decimal
public import Strata.Util.FileRange
open StrataDDM

/-
Documentation for Laurel can be found in docs/verso/LaurelDesignerGuide.lean
(language definition) and docs/verso/LaurelImplementorGuide.lean
(translation to Core).

This module contains the Laurel AST. The high-level Laurel API is in
`StrataLaurel.Implementation`.
-/
namespace Strata
namespace Laurel

public section

/-- A name-introduction site (variable declaration, procedure, field, type, etc.).
    Carries an optional unique ID, filled in by the resolution pass (`none` before it runs). -/
structure Identifier where
  /-- The declared name. -/
  text : String
  /-- Unique ID assigned by the resolution pass. -/
  uniqueId : Option Nat := none
  /-- Source location for this identifier. -/
  source : FileRange := .unknown
  deriving Repr

instance : Inhabited Identifier where
 default := { text := "defaultIdentifier" }

instance : ToString Identifier where
  toString id := id.text

instance : Coe String Identifier where
  coe s := { text := s }

@[expose] def mkId (name: String): Identifier := { text := name }

/-- `base` if unused in `taken`, else `base_1`, `base_2`, … -/
def freshNameAvoiding (base : String) (taken : Std.HashSet String) : String :=
  if !taken.contains base then base
  else
    let rec go (i : Nat) (fuel : Nat) : String :=
      match fuel with
      -- Unreachable: the `taken.size + 1` distinct candidates cannot all be in `taken`. The fuel
      -- only makes termination structural.
      | 0 => s!"{base}_{i}"
      | fuel + 1 =>
        let cand := s!"{base}_{i}"
        if taken.contains cand then go (i + 1) fuel else cand
    go 1 (taken.size + 1)

#guard freshNameAvoiding "$result" {} == "$result"
#guard freshNameAvoiding "$result" (Std.HashSet.ofList ["$result"]) == "$result_1"
#guard freshNameAvoiding "$result" (Std.HashSet.ofList ["$result", "$result_1"]) == "$result_2"
#guard freshNameAvoiding "$result" (Std.HashSet.ofList ["$result_1"]) == "$result"

/-- Extract the unique ID, or fail with a descriptive message when unresolved. -/
def Identifier.getUniqueId (id : Identifier) : Except String Nat :=
  match id.uniqueId with
  | some n => .ok n
  | none => .error s!"identifier '{id.text}' missing uniqueId (not resolved)"

/-- Compare two identifiers by uniqueId. Throws if either is unresolved. -/
def Identifier.sameId (a b : Identifier) : Except String Bool :=
  match a.uniqueId, b.uniqueId with
  | some x, some y => .ok (x == y)
  | none, _ => .error s!"identifier '{a.text}' missing uniqueId (not resolved)"
  | _, none => .error s!"identifier '{b.text}' missing uniqueId (not resolved)"

/--
Primitive operations available in Laurel expressions (each constructor is
documented individually below).

Equality on composite types uses reference equality for impure types and
structural equality for pure ones.
-/
inductive Operation : Type where
  /-- Equality test. Uses reference equality for impure composite types, structural equality for pure ones. -/
  | Eq
  /-- Inequality test. -/
  | Neq
  /-- Logical conjunction (eager). -/
  | And
  /-- Logical disjunction (eager). -/
  | Or
  /-- Logical negation. -/
  | Not
  /-- Logical implication (short-circuit). -/
  | Implies
  /-- Short-circuit logical conjunction. Only evaluates the second argument if the first is true. -/
  | AndThen
  /-- Short-circuit logical disjunction. Only evaluates the second argument if the first is false. -/
  | OrElse
  /-- Arithmetic negation. Works on `Int` and `Float64`. -/
  | Neg
  /-- Addition. Works on `Int` and `Float64`. -/
  | Add
  /-- Subtraction. Works on `Int` and `Float64`. -/
  | Sub
  /-- Multiplication. Works on `Int` and `Float64`. -/
  | Mul
  /-- Euclidean division. Works on `Int` and `Float64`. -/
  | Div
  /-- Euclidean modulus. Works on `Int` and `Float64`. -/
  | Mod
  /-- Truncation division. -/
  | DivT
  /-- Truncation modulus. -/
  | ModT
  /-- Less than. Works on `Int` and `Real`. -/
  | Lt
  /-- Less than or equal. Works on `Int` and `Real`. -/
  | Leq
  /-- Greater than. Works on `Int` and `Real`. -/
  | Gt
  /-- Greater than or equal. Works on `Int` and `Real`. -/
  | Geq
  /-- String concatenation. -/
  | StrConcat
  deriving Repr

instance : ToString Operation where
  toString
    | .Eq => "=="          | .Neq => "!="
    | .And => "&&"         | .Or => "||"
    | .Not => "!"          | .Implies => "==>"
    | .AndThen => "&&!"    | .OrElse => "||!"
    | .Neg => "-"          | .Add => "+"
    | .Sub => "-"          | .Mul => "*"
    | .Div => "/"          | .Mod => "%"
    | .DivT => "/t"        | .ModT => "%t"
    | .Lt => "<"           | .Leq => "<="
    | .Gt => ">"           | .Geq => ">="
    | .StrConcat => "++"

/--
Name of the built-in wrapper procedure implementing an `Operation`.

Operators are not a distinct kind of expression: `x + y` is a static `Call` to
the overloaded procedure `$add`, declared in `CoreDefinitionsForLaurel` and
prepended to every program. The `$` prefix puts these in Laurel's reserved
namespace so they cannot collide with a user-defined `add`.

Each wrapper is a thin transparent procedure delegating to a type-specific
external (`intAdd`, `realAdd`, …) that `LaurelToCoreSchemaPass` recognizes and
lowers to the corresponding Core operator. Overload resolution picks the
wrapper matching the argument types, which is why the wrappers must share one
name per operator while the externals they call do not.
-/
@[expose] def Operation.procName : Operation → String
  | .Eq => "$eq"                | .Neq => "$neq"
  | .And => "$and"              | .Or => "$or"
  | .Not => "$not"              | .Implies => "$implies"
  | .AndThen => "$andThen"      | .OrElse => "$orElse"
  | .Neg => "$neg"              | .Add => "$add"
  | .Sub => "$sub"              | .Mul => "$mul"
  | .Div => "$div"              | .Mod => "$mod"
  | .DivT => "$divT"            | .ModT => "$modT"
  | .Lt => "$lt"                | .Leq => "$le"
  | .Gt => "$gt"                | .Geq => "$ge"
  | .StrConcat => "$strConcat"

/-- Inverse of `Operation.procName`: recognize a built-in operator wrapper by
    name. Used by the pretty-printer to print `$add(x, y)` back as `x + y`, so
    that a parsed program round-trips. -/
@[expose] def Operation.ofProcName? : String → Option Operation
  | "$eq" => some .Eq                | "$neq" => some .Neq
  | "$and" => some .And              | "$or" => some .Or
  | "$not" => some .Not              | "$implies" => some .Implies
  | "$andThen" => some .AndThen      | "$orElse" => some .OrElse
  | "$neg" => some .Neg              | "$add" => some .Add
  | "$sub" => some .Sub              | "$mul" => some .Mul
  | "$div" => some .Div              | "$mod" => some .Mod
  | "$divT" => some .DivT            | "$modT" => some .ModT
  | "$lt" => some .Lt                | "$le" => some .Leq
  | "$gt" => some .Gt                | "$ge" => some .Geq
  | "$strConcat" => some .StrConcat
  | _ => none

/-- `Operation.ofProcName?` tolerating the `$ov<digits>$` prefix that
    `UniqueOverloadNames` puts on an overloaded wrapper: both `$le` and
    `$ov104$$le` give `.Leq`. Any other prefix is not stripped. -/
def Operation.ofWrapperName? (name : String) : Option Operation :=
  match Operation.ofProcName? name with
  | some op => some op
  | none =>
    if name.startsWith "$ov" then
      match (name.drop 3).toString.splitOn "$" with
      | digits :: rest =>
        if !digits.isEmpty && digits.toNat?.isSome
        then Operation.ofProcName? ("$".intercalate rest)
        else none
      | [] => none
    else none

/-- How many operands the operator's Laurel syntax takes: `Not` and `Neg` are
    prefix (one operand), every other operator is infix (two). -/
def Operation.arity : Operation → Nat
  | .Not | .Neg => 1
  | _ => 2

/--
A wrapper that pairs a value with source-level metadata such as source
locations and annotations. All Laurel AST nodes are wrapped in
`AstNode` so that error messages and verification conditions can
refer back to the original source.
-/
structure AstNode (t : Type) : Type where
  /-- The wrapped value. -/
  val : t
  /-- Source location for this AST node. -/
  source : FileRange
  deriving Repr

-- Placed beside `AstNode`, not with the other size lemmas further down: `ast_recursion_decreasing`
-- resolves it by name at the use site, so a structural recursion declared above it silently gets
-- no size hypothesis at all.
/-- Recursing into an `AstNode` child shrinks the `sizeOf` measure: a node is strictly larger than
    the value it wraps. -/
theorem AstNode.sizeOf_val_lt {t : Type} [SizeOf t] (e : AstNode t) : sizeOf e.val < sizeOf e := by
  cases e; grind

/--
The type system for Laurel programs (each constructor is documented
individually below). Two constructors are internal, not surface types:
`Unknown` (resolution-error recovery / gradual wildcard) and `MultiValuedExpr`
(multi-output-call results).
-/
inductive HighType : Type where
  /-- The void type, used for statements that produce no value. -/
  | TVoid
  /-- Boolean type. -/
  | TBool
  /-- Arbitrary-precision integer type. -/
  | TInt
  /-- 64-bit floating point type. Required for JavaScript (`number`), also used by Python (`float`) and Java (`double`). -/
  | TFloat64
  /-- Mathematical real type. Maps to Core's `real` type. -/
  | TReal
  /-- String type for text data. -/
  | TString
  /-- Set type, e.g. `Set int`. -/
  | TSet (elementType : AstNode HighType)
  /-- The TOTAL map type, `TotalMap K V` — Core's `Map` sort, i.e. an SMT array. Every key
  has a value and `select` is defined everywhere, so this cannot express key absence.

  This is the low-level map the heap, the type-hierarchy tables and the
  `select`/`update`/`mapConst` primitives are stated over. The user-facing PARTIAL map is
  `Map<K, V>`, an `opaque` prelude type represented as `TotalMap K ($MapEntry V)`; it is an
  `.Applied` head, not this node. -/
  | TMap (keyType : AstNode HighType) (valueType : AstNode HighType)
  /-- A Identifier to a user-defined composite or constrained type by name. -/
  | UserDefined (name : Identifier)
  /-- A bound type variable, e.g. `T` in `procedure f<T>(x: T)`. Introduced by
  resolution when a name in type position matches an in-scope type parameter
  (declared on a procedure, composite, or datatype). Distinct from `UserDefined`,
  which names a concrete type. -/
  | TVar (name : Identifier)
  /-- A generic type application, e.g. `List<Int>`. -/
  | Applied (base : AstNode HighType) (typeArguments : List (AstNode HighType))
  /-- An intersection of types. Used for implicit intersection types, e.g. `Scientist & Scandinavian`. -/
  | Intersection (types : List (AstNode HighType))
  /-- Bitvector type of a given width. -/
  | TBv (size : Nat)
  /-- The type of the arrays whose elements have type `elementType`. An array is a reference:
  its elements are mutable and its length is fixed when it is allocated. -/
  | TArray (elementType : AstNode HighType)
  /-- Type used internally by the Laurel compilation pipeline.
  This type is used when a resolution error occurs,
  to continue compilation without producing superfluous errors
  Any type can be assigned to unknown and unknown can be assigned to any type.
  The unknown type can not be represented in Core so its occurence will abort compilation before evaluating Core -/
  | Unknown
  /-- An internal-only type produced by `computeExprType` for multi-output procedure calls.
  Consumed by the resolution arity check and `highEq`. Should never appear in a serialized program. -/
  | MultiValuedExpr (types : List (AstNode HighType))
  deriving Repr

/-- Whether a quantifier is universal or existential. -/
inductive QuantifierMode where
  | Forall
  | Exists
  deriving Repr, BEq, Inhabited

/-- Which end of a labelled block a `Goto` transfers control to. -/
inductive GotoDestination where
  /-- The block's start: re-enter it, re-checking its invariants. A backward jump. -/
  | blockStart
  /-- Just past the block's end: leave it. A forward jump, the classic `exit`. -/
  | blockEnd
  deriving Repr, BEq, Inhabited

/-- Whether an increment/decrement operator is in prefix or postfix form.
    Prefix form yields the new value; postfix form yields the old value. -/
inductive IncrDecrMode where
  /-- Prefix form: `++x` or `--x`. Yields the new value. -/
  | Pre
  /-- Postfix form: `x++` or `x--`. Yields the old value. -/
  | Post
  deriving Repr, BEq, Inhabited

/-- Whether an increment/decrement operator increments by 1 or decrements by 1. -/
inductive IncrDecrOp where
  /-- `++` — adds 1 to the target. -/
  | Incr
  /-- `--` — subtracts 1 from the target. -/
  | Decr
  deriving Repr, BEq, Inhabited

/-- Whether a procedure is an ordinary procedure or a coroutine. -/
inductive ProcedureKind where
  | Regular
  | Coroutine
  deriving Repr, BEq, Inhabited

/-- How a pre/postcondition should be lowered.

    A condition has a "natural assert" site and a "natural assume" site that
    differ between pre- and postconditions:
    - precondition: asserted at call sites, assumed in the implementation body.
    - postcondition: asserted at the end of the body, assumed after calls.

    The mode selects which of those lowerings are emitted.

    Laurel authors only need to use `ConditionMode.Both`. The other options
    (`Assert` and `Assume`) are used by Laurel compilation steps. -/
inductive ConditionMode where
  | Assert | Assume | Both
  deriving BEq

/-- Whether the condition's "assert" lowering should be emitted. -/
def ConditionMode.doesAssert : ConditionMode → Bool
  | .Assert | .Both => true
  | .Assume => false

/-- Whether the condition's "assume" lowering should be emitted. -/
def ConditionMode.doesAssume : ConditionMode → Bool
  | .Assume | .Both => true
  | .Assert => false

mutual

/--
A typed parameter for a procedure.
-/
structure Parameter where
  /-- The parameter name. -/
  name : Identifier
  /-- The parameter type. -/
  type : AstNode HighType

/--
A parameter with an *optional* type annotation, used for local variable
declarations (`Variable.Declare`).

This mirrors `Parameter` but lets the annotation be omitted: `type` is `some T`
for an annotated declaration (`var x : T`, `var x : T := e`) and `none` for an
unannotated one (`var x`, `var x := e`). An unannotated declaration is a
transient form produced by the parser; the resolution pass recovers a concrete
type — synthesized from the initializer for `var x := e`, or `Unknown` (with a
diagnostic) for the annotation-less, initializer-less `var x` — and fills in
`some T`. Every declaration reaching the post-resolution passes therefore
carries `some`.
-/
structure Parameter? where
  /-- The parameter name. -/
  name : Identifier
  /-- The parameter's optional type annotation. -/
  type : Option (AstNode HighType)

/--
A condition with an optional human-readable summary.
Used for assertions, preconditions, and postconditions.
-/
structure Condition where
  /-- The boolean condition expression. -/
  condition : AstNode StmtExpr
  /-- Optional human-readable summary describing the property being checked. -/
  summary : Option String := none
  /-- How this condition is lowered (checked, assumed, or both). The default
      `Both` is the ordinary contract behavior. `Assume` corresponds to a *free*
      condition: a free precondition is assumed by the implementation but not
      asserted at call sites, and a free postcondition is assumed upon return
      from calls but not checked on exit from implementations. -/
  mode : ConditionMode := ConditionMode.Both

/--
A `catch` clause: a mandatory binding bound to the caught value (typed at
the least common ancestor of the exception types thrown in the `try` body, and in
the body at what a guard admits, see `catchClauseBindingType`), an optional
predicate guard, and a handler body. A `Try` holds an ordered list of
these; clauses are tried in order, first-match-wins, and an absent predicate is
a catch-all. Type dispatch is written as a guard, e.g. `catch e when e is T`.
See the Exceptions section of the Laurel User Guide.
-/
structure CatchClause where
  /-- The identifier bound to the caught value (typed at the least common
      ancestor of the exception types thrown in the `try` body). -/
  binding : Identifier
  /-- Optional guard predicate (checked at `TBool`); `none` is a catch-all. -/
  predicate : Option (AstNode StmtExpr) := none
  /-- The handler body, run when this clause matches. -/
  body : AstNode StmtExpr
  /-- The binding's resolved type: the least common ancestor of the exception
      types thrown in the `try` body (computed by `Check.tryCatch`). `Unknown`
      before resolution. Carried on the node so it survives Phase 1 into Phase 2
      (the `refToDef` builder) and the `EliminateExceptions` pass, which types
      the per-`try` `$exc_<i>` local at it. -/
  bindingType : AstNode HighType := { val := .Unknown, source := .unknown }

/--
An exceptional *behavior case*: `throwsOn C { ensures … modifies … }`.

`guard` is a pre-state condition that **forces** this throw. The case means

```
C ==> (Result..isBad($result) ∧ <the block's postconditions>)
```

with the block's frame applying on that path only. So a caller who establishes
`C` can conclude the call throws (and what then holds of the thrown value), and
one who refutes every guard can conclude it does not.

A procedure carries a list of these. Because the blocks are independent, a
per-thrown-type frame is expressible — one block per case — rather than every
exceptional frame being unioned into a single clause.

`ModifiesClauses` additionally emits a checked
`Result..isBad($result) ==> (C₁ ∨ … ∨ Cₙ)` for a procedure that has an
implementation, so a throwing path matching no guard is rejected rather than
silently left unframed. It is not emitted for a bodiless procedure, where there
is nothing to check it against and callers would be handed an unverified
promise. See the Exceptions section of the Laurel User Guide.
-/
structure ThrowsOnBlock where
  /-- The pre-state guard `C` (checked at `TBool`). The thrown value is *not* in
      scope here: the guard is evaluated on entry, before any throw. -/
  guard : AstNode StmtExpr
  /-- Exceptional postconditions scoped to this case. The thrown value is in
      scope under the name bound by the procedure's `throws (e: T)` clause. -/
  postconditions : List Condition
  /-- This case's exceptional frame: when it fires, only these locations may
      change. Empty means the case constrains no heap locations. -/
  modifies : List (AstNode StmtExpr)

/--
One frame of a procedure's `modifies` specification: when `guard` holds (or
unconditionally, when it is `none`), only `targets` may change.

Each group lowers to its own frame condition, so the grouping is semantic, not
cosmetic: targets in one group *union* (any of them may change), while separate
groups *conjoin* (each group's frame must hold whenever its guard does).

User syntax produces exactly one unguarded group — the plain `modifies` list.
Guards exist for the compilation passes: `EliminateExceptions` consumes a
`throwsOn` block by appending a group guarded on that case
(`Result..isBad(<carrier>) && C`), and re-guards the user's group on the normal
path (`Result..isGood(<carrier>)`). This is what lets the downstream frame
lowering (`ModifiesClauses`) stay agnostic to exceptions: it sees only
"guard implies frame", never a `throwsOn`. There is no *authored* syntax for a
guard — users never write one — but the pass-generated form round-trips: the
printer renders a guarded group as `modifies <targets> when <guard>`
(`modifiesWhenClause`), and the parser reads it back, so between-pass output
stays loadable as well as readable.

The `guard` field is a stand-in for set-valued modifies expressions. A modifies
clause is meant to accept an arbitrary expression; with set values, a
conditional frame would be written as the ordinary expression
`if guard then {x} else {}` and would need no dedicated field. Laurel has no
set type yet, so the guard rides in a field of its own. Once sets exist, this
structure is expected to simplify to a single set-valued target expression
plus `summary`:
`structure ModifiesClause where target : AstNode StmtExpr; summary : Option String`.
-/
structure ModifiesGroup where
  /-- The frame's targets: references (or `*`) that may change. -/
  targets : List (AstNode StmtExpr)
  /-- When the frame applies; `none` means always. -/
  guard : Option (AstNode StmtExpr) := none
  /-- Diagnostic summary for the frame this group lowers to. Set by the pass that
      created a guarded group, so a failed frame is reported in the vocabulary the
      author wrote (`throwsOn modifies clause`), not the pass's. -/
  summary : Option String := none

/--
The body of a procedure. A body can be transparent (with a visible
implementation), opaque (with a postcondition and optional implementation),
or abstract (requiring overriding in extending types).
-/
inductive Body where
  /-- A transparent body whose implementation is visible to callers. -/
  | Transparent (body : AstNode StmtExpr)
  /-- An opaque body with a postcondition, optional implementation, and modifies clause. Without an implementation the postcondition is assumed.

      Each `modifies` entry lists state the procedure may change; everything else
      on the heap is preserved. The legal forms, recognized by the downstream
      `ModifiesClauses` pass, are:
      - `modifies o` — a single object reference; any field of `o` may change.
      - `modifies s` — an object set; any field of any member of `s` may change.
      - `modifies o#f` — a single field of a single object; only field `f` of `o`
        may change (field-granular).
      - `modifies *` — the wildcard (`StmtExpr.All`); the procedure may change anything.

      A 'field of an object set' (e.g. `s#f`) is intentionally not yet supported:
      Laurel cannot yet construct set values, so there is no way to test it. -/
  | Opaque
      (postconditions : List Condition)
      (implementation : Option (AstNode StmtExpr))
      -- See the constructor doc above for the allowed `modifies` forms.
      (modifies : List ModifiesGroup)
      -- TODO: add back non-determinism together with an implementation
      -- deterministic : Bool
  /-- An abstract body that must be overridden in extending types. A type containing any members with abstract bodies cannot be instantiated. -/
  | Abstract (postconditions : List Condition)
  /-- An external body for procedures that are not translated to Core (e.g., built-in primitives). -/
  | External

/--
A variable reference or declaration: a local variable, a field access on an expression, or a local variable declaration.
-/
inductive Variable : Type where
  /-- A local variable reference by name. -/
  | Local (name : Identifier)
  /-- Read a field from a target expression. Combined with `Assign` for field writes. -/
  | Field (target : AstNode StmtExpr) (fieldName : Identifier)
  /-- A local variable declaration with a name and an optional type annotation (see `Parameter?`). -/
  | Declare (parameter : Parameter?)
  | Stack (type : Option (AstNode HighType))
  /-- The element at `index`, an `int`, of the array that `array` refers to. Combined with
      `Assign` for element writes. An index outside the array is an error. -/
  | ArrayElement (array : AstNode StmtExpr) (index : AstNode StmtExpr)

/--
The unified statement-expression type for Laurel programs.

`StmtExpr` contains both statement-like constructs (conditionals, loops,
assignments, returns) and expression-like constructs (literals, identifiers,
operations, calls). Using a single type avoids duplication of shared concepts
such as conditionals and variable declarations.
-/
inductive StmtExpr : Type where
  /-- Conditional with a then-branch and optional else-branch. -/
  | IfThenElse (cond : AstNode StmtExpr) (thenBranch : AstNode StmtExpr) (elseBranch : Option (AstNode StmtExpr))
  /-- A sequence of statements with an optional label, the target of a `Goto`.
      A labelled block may start with a stack annotation (`stackAnnotation?`), the
      types of the operand stack values live at its start.

      `invariants` and `decreases` matter when the block is the target of a
      backward `Goto` (`destination = .blockStart`), which makes the block a loop:
      the invariants are checked on entry and on every jump back to the start,
      and the measure must decrease from one jump back to the next. A block that
      no backward `Goto` targets checks its invariants once, on entry. -/
  | Block (statements : List (AstNode StmtExpr)) (label : Option String)
    (invariants : List (AstNode StmtExpr))
    (decreases : Option (AstNode StmtExpr))
  /-- A while loop with a condition, invariants, optional termination measure, and body.
      Only allowed in impure contexts.

      `postTest` selects when the condition is tested relative to the body:
      - `false` (default) — a *pre-test* loop (`while`): the condition is checked
        before the body, so the body may run zero times.
      - `true` — a *post-test* loop (`do … while`): the body runs once before the
        condition is first checked, so it always runs at least once.

      Invariants are checked at the loop head (before each body) in both cases.
      A post-test loop is lowered to the pre-test form by the `EliminateDoWhile` pass. -/
  | While (cond : AstNode StmtExpr) (invariants : List (AstNode StmtExpr))
    (decreases : Option (AstNode StmtExpr))
    (body : AstNode StmtExpr)
    (postTest : Bool)
  /-- Jump to the start or past the end of a labelled block. Models `break` and
      `continue` statements when the block encloses the jump. The block may also be
      any other labelled block in a statement position of the same procedure body,
      named by a label unique there, which models the control flow of a bytecode
      method: see `LabelledJumps` for the rules. -/
  | Goto (target : String) (destination : GotoDestination)
  /-- Return from the enclosing procedure with one value per declared output; a bare
      `return` is `[]`. The arity is checked by `Check.return`. -/
  | Return (values : List (AstNode StmtExpr))
  /-- An integer literal. -/
  | LiteralInt (value : Int)
  /-- A boolean literal. -/
  | LiteralBool (value : Bool)
  /-- A string literal. -/
  | LiteralString (value : String)
  /-- A decimal literal. -/
  | LiteralDecimal (value : Decimal)
  /-- A bitvector literal with value and width. -/
  | LiteralBv (value : Nat) (width : Nat)
  /-- A variable reference or declaration. When `var` is `Variable.Local`, this is a reference
      that evaluates to the variable's value. When `var` is `Variable.Declare`, this is a
      declaration without an initializer (used as a standalone statement in a block). -/
  | Var (var : Variable)
  /-- Assignment to one or more targets. Multiple targets are only supported with identifier targets and a call as the RHS. -/
  | Assign (targets : List (AstNode Variable)) (value : AstNode StmtExpr)
  /-- Java-style increment/decrement operator. The target must be a `Local` or `Field`
      `Variable`. As an expression, prefix form yields the new value (after the update)
      and postfix form yields the old value (before the update). As a statement the
      yielded value is discarded.
      Eliminated by the `EliminateIncrDecrAndCompoundAssign` pass before lifting imperative expressions. -/
  | IncrDecr (mode : IncrDecrMode) (op : IncrDecrOp) (target : AstNode Variable)
  /-- C-style compound assignment (`x += e`, `x -= e`, `x *= e`, `x /= e`, `x %= e`),
      plus `x ^= e` for string concatenation (Laurel uses `^` for concat, OCaml-style,
      not bitwise XOR). Lowers to `target := target op rhs` and yields the new value.
      The target must be a `Local` or `Field` `Variable`.
      Invariant: `op` is one of `Add`/`Sub`/`Mul`/`Div`/`Mod`/`StrConcat` — the only
      operators the concrete-to-abstract translator ever constructs here. Downstream
      sites may treat any other `Operation` as a `StrataBug`.
      Eliminated by the `EliminateIncrDecrAndCompoundAssign` pass before lifting imperative expressions. -/
  | CompoundAssign (op : Operation) (target : AstNode Variable) (rhs : AstNode StmtExpr)
  /-- Update a field on a pure (value) type, producing a new value. -/
  | PureFieldUpdate (target : AstNode StmtExpr) (fieldName : Identifier) (newValue : AstNode StmtExpr)
  /-- Call a procedure by name with the given arguments.

      `receiver?` is `none` for a static call and `some target` for an instance
      call `target#callee(args)`, whose callee is resolved in the target's
      composite type. `LiftInstanceProcedures` rewrites every instance call into
      a static one that passes the receiver as the first argument.

      Primitive operators are calls too: `x + y` is a static call to the
      built-in wrapper `$add`. See `Operation.procName`.

      `typeArgs` carries the call's INFERRED type arguments, in the callee's
      declaration order, for a generic callee — `Resolution` stamps them once it
      has determined every one (and reports the call when it cannot); a generic
      destructor carries its receiver's, in its datatype's order; an instance call
      carries those inferred for the method's own type parameters. Empty for a
      monomorphic callee, and empty on a freshly parsed tree: there is no surface
      syntax for type arguments at a call, so this is a resolution output, not
      something the user writes. Deliberately NOT defaulted: a defaulted field is
      matched against its default in a PATTERN, so `.Call none f args` would
      silently narrow to "no recorded instantiation" and any call carrying one
      would fall through a non-exhaustive match with no compile error. Recorded rather than re-derived because a
      downstream pass cannot recover it — `computeExprType` reports the callee's
      DECLARED return type, without the call-site substitution, so the
      instantiation of an external generic primitive (`mapConst`, `setEmpty`)
      would otherwise be lost between resolution and Core translation. Mirrors
      `New`'s `typeArgs` in purpose. -/
  | Call (receiver? : Option (AstNode StmtExpr)) (callee : Identifier)
      (arguments : List (AstNode StmtExpr)) (typeArgs : List (AstNode HighType))
  /-- Create new object (`new`). `typeArgs` carries explicit instantiation
      arguments for a generic composite, e.g. `new Box<int>` → `ref = Box`,
      `typeArgs = [int]`. Empty for a non-generic `new C` (the common case and the
      pre-existing surface syntax), so the monomorphizer can read the concrete
      instantiation directly off the allocation site rather than recovering it
      from surrounding context. -/
  | New (ref : Identifier) (typeArgs : List (AstNode HighType) := [])
  /-- Allocate an array of `length` elements of type `elementType`, each the default value of
      that type (`new Array<T>(n)`). A negative length is an error. -/
  | NewArray (elementType : AstNode HighType) (length : AstNode StmtExpr)
  /-- The number of elements of the array that `array` refers to. -/
  | ArrayLength (array : AstNode StmtExpr)
  /-- Reference to the current object (`this`/`self`). -/
  | This
  /-- Reference equality test between two expressions. -/
  | ReferenceEquals (lhs : AstNode StmtExpr) (rhs : AstNode StmtExpr)
  /-- Type cast: treat the target as the given type. -/
  | AsType (target : AstNode StmtExpr) (targetType : AstNode HighType)
  /-- Type test: check whether the target is an instance of the given type. -/
  | IsType (target : AstNode StmtExpr) (type : AstNode HighType)
  /-- Quantification (universal or existential) over a typed parameter with an optional trigger. -/
  | Quantifier (mode : QuantifierMode) (param : Parameter) (trigger : Option (AstNode StmtExpr)) (body : AstNode StmtExpr)
  /-- Check whether a variable has been assigned. -/
  | Assigned (name : AstNode StmtExpr)
  /-- Refer to the value of `value` at an earlier program point.

      `label?` names *which* earlier state:
      * `none` — the procedure's native pre-state (Core's two-state `old`). This
        is the only form on the regular path; surface `old(e)` produces it.
      * `some h` — a named earlier state `h`, so `old` reads that state rather
        than the procedure entry state. `h` is bound either by a `Snapshot h`
        earlier in the body or by a threaded `Heap` parameter. -/
  | Old (value : AstNode StmtExpr) (label? : Option Identifier := none)
  /-- Coroutine-only: refer to the value of `value` at the start of the
      *current* coroutine step. Surface form: `oldGuarantee(value)`.

      Outside a coroutine body it is a resolution error. The lowering depends on
      the path:
      * **Body path** — the start-of-step heap is the previous yield's
        post-havoc snapshot (or procedure entry for the first yield), so it
        lowers to a labeled `Old value (some $old_heap)` reading the
        start-of-step `Snapshot` — the same lowering as an implicit `old(...)`
        inside a `guarantees` clause.
      * **Caller path** — the start-of-step heap is `resume`'s native entry
        state (`H2`), so it lowers to a plain `Old value` (no label) that
        push-old distributes onto the inout `$heap`.

      The user uses this in body asserts and loop invariants where the
      framework needs to relate the current heap to the previous yield's
      resume point. -/
  | OldGuarantee (value : AstNode StmtExpr)
  /-- Coroutine-only: the `old` state of a two-state `relies R(old, now)`
      — the heap at the coroutine's most recent suspension (`H1`). Surface
      form: `oldRelies(value)`. Unlike `OldGuarantee` (whose `old` heap is
      `resume`'s native entry state), `H1` is tracked by the caller per
      instance and threaded in as an explicit `$h_rely_old : Heap`
      parameter, so on the caller path `oldRelies(e)` lowers to
      `Old e (some $h_rely_old)` (no Core `old`, since relies become `resume`
      preconditions). Seeded to the current heap on the first resume, so
      `R(H1, now)` becomes `R(H0, H0)` there. -/
  | OldRelies (value : AstNode StmtExpr)
  /-- Check whether a reference is freshly allocated. May only target impure composite types. -/
  | Fresh (value : AstNode StmtExpr)
  /-- Assert a condition, generating a proof obligation. The optional summary is
      a human-readable description of the property being checked.

      `checkOnly` is `false` for a user-written `assert`, which lowers to a Core `assert`.
      `checkOnly` is `true` for a user-written `check` and for every assert a pass inserts (a
      contract clause, a modifies clause, an invariant, a constrained type's constraint, an
      exception rule, a coroutine guarantee); it lowers to a Core check-only assert
      (`Core.Statement.check`), which Core checks exactly as an `assert`. Laurel's interpreter
      checks both kinds alike. An Ion serialization without the argument, from a front end that
      predates it, reads as `true`: the meaning its asserts had. A writer that always writes the
      argument from a type without defaults (the generated Go binding, whose zero `bool` is
      `false`) must set it to `true` for today's meaning. -/
  | Assert (condition : AstNode StmtExpr) (summary : Option String) (checkOnly : Bool := true)
  /-- Assume a condition, restricting the state space. -/
  | Assume (condition : AstNode StmtExpr)
  /-- Throw a value on the exceptional channel. The operand is unconstrained
      at the `throw` site; the thrown types are reconciled at each enclosing
      `catch` (typed at their least common ancestor) and against the procedure's
      declared `throwsType`. See the Exceptions section of the Laurel User Guide. -/
  | Throw (value : AstNode StmtExpr)
  /-- Structured exception handler: a `body`, an ordered list of `catch`
      clauses (tried first-match-wins), and an optional `finally` arm that runs on
      every exit path. See the Exceptions section of the Laurel User Guide. -/
  | Try (body : AstNode StmtExpr) (catches : List CatchClause) (finally? : Option (AstNode StmtExpr))
  /-- Attach a proof hint to a value. The semantics are those of `value`, but `proof` helps discharge assertions in `value`. -/
  | ProveBy (value : AstNode StmtExpr) (proof : AstNode StmtExpr)
  /-- Extract the contract (reads, modifies, precondition, or postcondition) of a function. -/
  | ContractOf (type : ContractType) (function : AstNode StmtExpr)
  /-- Marker for abstract contracts. Makes the containing type abstract. -/
  | Abstract
  /-- Refers to all objects in the heap. Used in reads or modifies clauses. -/
  | All
  /-- A hole represents an unknown expression.
      This can be used to represent programs that are still under development, for example the program `3 + `
      The defining property of a hole is that interaction with it and other code should not produce any errors.
      Besides representing partial user programs,
      holes can also be used to handle under development parts of compilers that target Laurel.
      - `deterministic`: if true, the hole represents a deterministic unknown
        (translated as an uninterpreted function); if false, a nondeterministic
        unknown (translated as a havoced variable). Nondeterministic holes are
        not allowed in functions.
      - `type`: this property is used internally by Laurel and can be left to its default value.
        Internal usage: inferred by the hole type inference pass; `none` means not yet inferred. -/
  | Hole (deterministic : Bool := true) (type : Option (AstNode HighType) := none)
  /-- Yield expression used inside coroutines.

      Statement position: suspends the coroutine; the resumed value is dropped.
      Expression position (`z := yield`): suspends; evaluates to the value the
      next `resume(co, v)` sends in (type matches the coroutine's `resumes`
      binding).

      To yield a value outward, the user assigns it to the coroutine's
      `yields` binding before the suspension: `x := e; yield`. -/
  | Yield
  /-- Resume a coroutine instance, optionally sending it a value.
      `target` evaluates to the coroutine instance to resume.
      `value` is the value sent into the coroutine (the binding for the
      yield expression that suspended it); `none` for a unit-valued resume.
      As a statement, the resumed value (the next yield's payload) is dropped;
      in expression position (`x := resume(g, v)`) it is bound to `x`. -/
  | Resume (target : AstNode StmtExpr) (value : Option (AstNode StmtExpr))
  /-- Has-next test on a coroutine instance: `has_next(co)` evaluates to
      `true` iff `co` has not yet run to completion (its internal `$pc`
      has not reached the END state). -/
  | HasNext (target : AstNode StmtExpr)
  /-- Lowering artifact (no surface syntax): capture the current state at this
      program point under the opaque label `label`, so a later
      `Old e (some label)` reads `e` against it. -/
  | Snapshot (label : Identifier)

inductive ContractType where
  | Reads | Modifies | Precondition | PostCondition | Relies | Guarantees
end

/--
The coroutine-specific contract clauses of a procedure.

A regular procedure carries none of these (`Regular`); a coroutine carries all
four (`Coroutine`), any of which may be empty. Bundling them in one sum type —
rather than four independent fields guarded by a separate `ProcedureKind` flag —
makes the illegal state "a regular procedure with a non-empty `relies`"
unrepresentable: the clauses exist *only* in the `Coroutine` case. `Procedure.kind`
is recovered from which constructor is present, so `ProcedureKind` remains the
public spelling for the regular/coroutine distinction.
-/
inductive CoroutineContracts where
  /-- An ordinary (non-coroutine) procedure: no coroutine clauses. -/
  | Regular
  /-- A coroutine's four contract clauses.

      - `relies`: a property the caller is required to (re-)establish between
        yields, and which the body may assume on entry and immediately after
        every `yield`. The `resumes (y: U)` binding is in scope here.
      - `guarantees`: a property the body must establish at every `yield` site
        (and at the implicit yield on construction-spec exit, if any). The
        `yields (x: T)` binding is in scope here.
      - `yields`: the outgoing-channel bindings declared by
        `yields (x1: T1, ...)`. Names are in scope inside the body, inside the
        `guarantees` clauses (per-yield guarantee), and inside the halt
        `ensures` clauses if the body assigns to them before falling off. The
        grammar rejects empty parens.
      - `resumes`: the incoming-channel bindings declared by
        `resumes (y1: U1, ...)`. Names are in scope inside the `relies` clauses
        (per-yield rely); the body retrieves resumed values via the
        expression-form of `yield`. -/
  | Coroutine
      (relies : List Condition)
      (guarantees : List Condition)
      (yields : List Parameter)
      (resumes : List Parameter)

/--
A procedure in Laurel. Procedures are the main unit of specification and
verification. Unlike separate functions and methods, Laurel uses a single
general concept that covers both.
-/
structure Procedure : Type where
  /-- The procedure's name. -/
  name : Identifier
  /-- Type parameters, e.g. `T` in `procedure f<T>(...)`. Empty for monomorphic
      procedures. Brought into scope by resolution so `T` in a signature
      resolves to `.TVar`. -/
  typeArgs : List Identifier := []
  /-- Input parameters with their types. -/
  inputs : List Parameter
  /-- Output parameters with their types. Multiple outputs are supported. -/
  outputs : List Parameter
  /-- The preconditions that callers must satisfy. For regular
      procedures, the standard call-time precondition. For coroutines,
      the construction precondition: fires once at spawn time (when
      the coroutine value is first created) and is *not* re-checked at
      each resume. -/
  preconditions : List Condition
  /-- The coroutine-specific contract clauses (`relies` / `guarantees` /
      `yields` / `resumes`). `Regular` for an ordinary procedure; a
      `Coroutine` bundle for a coroutine. This field also determines
      `Procedure.kind`. -/
  contracts : CoroutineContracts := .Regular
  /-- Optional termination measure for recursive procedures. -/
  decreases : Option (AstNode StmtExpr) -- optionally prove termination
  /-- The procedure body: transparent, opaque, or abstract. -/
  body : Body
  /-- Optional trigger for auto-invocation. When present, the translator also emits an axiom
      whose body is the ensures clause universally quantified over the procedure's inputs,
      with this expression as the SMT trigger. -/
  invokeOn : Option (AstNode StmtExpr) := none
  /-- When `true`, the producer marked this procedure as an entry point for
      concrete interpretation (`laurelInterpret`). It has no effect on
      verification.

      Distinct from `Core.EntryPoint` (the verifier's `.main | .roots | .all`
      target selector) — this marker drives the concrete interpreter only. -/
  isInterpretEntry : Bool := false
  /-- Axioms to emit alongside this procedure. Populated by the contract pass from
      `invokeOn` and ensures clauses. -/
  axioms : List (AstNode StmtExpr) := []
  /-- Optional declared exception type: the single type this procedure may
      throw, drawn from the front end's own hierarchy (no built-in upper bound).
      Its upper bound *is* enforced, by `validateExceptionEscapes` during
      resolution: only a subtype of this type may escape. A procedure with no
      `throwsType` may let nothing escape, but that is a verification obligation
      (`EliminateExceptions` asserts it where an exception would escape), not a
      static check. Not lowered until
      `EliminateExceptions`, which turns it into the `Err` argument of the
      procedure's `Result<Val, Err>`. -/
  throwsType : Option (AstNode HighType) := none
  /-- The name the `throws (e: T)` clause binds to the thrown value. Scoped over the
      `throwsOn` blocks' postconditions — not over their guards, which are pre-state
      conditions evaluated on entry.

      Paired with `throwsType`: the grammar has a single `throws` op, which carries
      both, so a parsed procedure has either both fields or neither. Code that only
      needs to know whether a procedure throws should therefore test `throwsType`. -/
  throwsBinding : Option Identifier := none
  /-- When `true`, the `throws` clause is *inferred*: `inferThrows` replaces
      `throwsType` with the join of the declared type (if any) and every exception
      type that may escape the body uncaught, then clears this flag. Written
      `throws (e: inferred)`, or `throws (e: T inferred)` to keep a declared part.

      Before inference an inferred procedure may carry a `throwsBinding` with no
      `throwsType`; inference restores the pairing invariant. Every pass after
      `inferThrows` sees this flag `false`. -/
  throwsInferred : Bool := false
  /-- Exceptional behavior cases (`throwsOn C { ensures … modifies … }`), one per
      case. See `ThrowsOnBlock`. Empty means the procedure states nothing about
      its throwing paths beyond the declared `throwsType`. -/
  throwsOn : List ThrowsOnBlock := []
  /-- File-scope globals this procedure declares that it reads, via a `reads` clause
      on its opaque spec. Only meaningful for a bodiless procedure: with no
      statements there is nothing for the effect analysis to infer from, so the
      declaration is the only evidence -- the role `modifies` plays for the heap.
      A defaulted field rather than a `Body.Opaque` argument so that
      `{ proc with ... }` rebuilds preserve it. -/
  readsGlobals : List Identifier := []
  /-- File-scope globals this procedure writes. See `readsGlobals`. -/
  writesGlobals : List Identifier := []
  /-- Marked `implicit`: a one-input, one-output procedure that resolution may
      insert as a cast where a value of its input type fills a slot of its
      output type. Resolution clears the flag once it realizes the casts. -/
  isImplicit : Bool := false
  /-- Marked `frame`: takes one composite and returns the composites it frames;
      a `modifies` entry whose type has a frame procedure is rewritten through
      it. Resolution clears the flag once it realizes the casts. -/
  isFrame : Bool := false
  /-- Marked `unverified`: the body is trusted, not checked. Callers see the procedure as they
      would a verified one -- a transparent body as its definition, an opaque one through its
      contract -- but nothing inside the body is reported: not its assertions, the
      preconditions of its operations, its check against its own postconditions, the range of
      a constrained output, or the termination of a recursive definition. The preconditions
      callers must meet stay checked at call sites. -/
  isUnverified : Bool := false

/-- A short user-facing name for the construct, used in diagnostic messages. -/
def StmtExpr.constrName : StmtExpr → String
  | .IfThenElse ..       => "if"
  | .Block ..            => "block"
  | .While ..            => "while"
  | .Goto _ .blockEnd    => "exit"
  | .Goto _ .blockStart  => "goto"
  | .Return ..           => "return"
  | .LiteralInt ..       => "integer literal"
  | .LiteralBool ..      => "boolean literal"
  | .LiteralString ..    => "string literal"
  | .LiteralDecimal ..   => "decimal literal"
  | .LiteralBv ..        => "bitvector literal"
  | .Var ..              => "variable"
  | .Assign ..           => ":="
  | .IncrDecr _ .Incr .. => "++"
  | .IncrDecr _ .Decr .. => "--"
  | .CompoundAssign ..   => "compound assignment"
  | .PureFieldUpdate ..  => "field update"
  | .Call none ..        => "call"
  | .Call (some _) ..    => "method call"
  | .New ..              => "new"
  | .NewArray ..         => "new array"
  | .ArrayLength ..      => "array length"
  | .This                => "this"
  | .ReferenceEquals ..  => "reference equality"
  | .AsType ..           => "as"
  | .IsType ..           => "is"
  | .Quantifier ..       => "quantifier"
  | .Assigned ..         => "assigned"
  | .Old ..              => "old"
  | .OldGuarantee ..     => "oldGuarantee"
  | .OldRelies ..        => "oldRelies"
  | .Fresh ..            => "fresh"
  | .Assert ..           => "assert"
  | .Assume ..           => "assume"
  | .Throw ..            => "throw"
  | .Try ..              => "try"
  | .ProveBy ..          => "by"
  | .ContractOf ..       => "contractOf"
  | .Abstract            => "abstract"
  | .All                 => "all"
  | .Hole ..             => "hole"
  | .Yield               => "yield"
  | .Resume ..           => "resume"
  | .HasNext ..          => "has_next"
  | .Snapshot ..         => "snapshot"

abbrev HighTypeMd := AstNode HighType
abbrev StmtExprMd := AstNode StmtExpr
abbrev VariableMd := AstNode Variable

/-! The two degenerate `ModifiesGroup` forms every frontend emits, named so the
    load-bearing distinction is spelled once: an empty-target group means
    "nothing changes", a wildcard group means "may modify anything", and zero
    *groups* would mean unframed. Mixing these up silently flips a procedure's
    frame semantics, so construction sites should route through these rather
    than restate the literals. -/

/-- The postconditions declared by a procedure body. `.Opaque`/`.Abstract` bodies carry
    them; `.Transparent`/`.External` carry none here (their guarantee is their visible body,
    not a refinable contract). Each returned `Condition` keeps its own `free` flag. -/
def bodyPostconditions : Body → List Condition
  | .Opaque posts _ _ => posts
  | .Abstract posts => posts
  | _ => []

def bodyModifies : Body → List ModifiesGroup
  | .Opaque _ _ modifies => modifies
  | _ => []

/-- The opaque default frame: one unguarded group with no targets — the
    procedure changes nothing. Distinct from `[]` (no groups), which means
    *unframed*. -/
def ModifiesGroup.nothingChanges : List ModifiesGroup := [{ targets := [] }]

/-- One unguarded group whose only target is the wildcard — the procedure may
    modify anything. -/
def ModifiesGroup.wildcard (source : FileRange) : List ModifiesGroup :=
  [{ targets := [{ val := .All, source }] }]

/-- Namespace the Python frontend uses for the Laurel it *generates* — its
    parameter copies, condition temporaries and quantifier binders.

    Outside the namespace `validateNoDollarNames` reserves, so it needs no exemption
    there, while still marking these names as generated rather than authored.

    Lives here rather than in the frontend because `bodyLabel` below is built
    from it and is shared with the resolver. -/
def pythonGeneratedPrefix : String := "py$"

/-- The label of the implicit block that wraps every procedure body.

    `LaurelToCoreTranslator` lowers each procedure body to a single
    `Core.Statement.block bodyLabel …`, and lowers an early `return`
    (or, in the Python frontend, a Python `return`) to `exit bodyLabel`,
    so that jumping to the end of the body falls through past the block.
    The resolution pass pre-registers this label in scope (via `withLabel`)
    before walking a body, so those `exit bodyLabel` jumps resolve even
    though the label has no syntactic declaration site.

    Shared here so the translator, the resolver, and frontends agree on the
    exact string rather than each hard-coding it. Only the Python frontend
    actually emits it, so it sits in that frontend's generated namespace rather
    than starting with a bare `$`, which `validateNoDollarNames` reserves. -/
def bodyLabel : String := pythonGeneratedPrefix ++ "body"

/-! ### Names of the injected exception-result datatype

`EliminateExceptions` encodes a throwing procedure's two outcomes as a
`Result<Val, Err>` datatype (defined in `CoreDefinitionsForLaurel`, injected only
into programs that use exceptions). The pass *builds* that encoding, and every
downstream consumer meets it only through expressions the pass itself constructed
(`Result..isGood(<carrier>) ==> …` postconditions and `ModifiesGroup` guards), so
the member names live here for the passes that *print* or *inspect* datatype
members generally, not as a cross-pass contract about the carrier.

The carrier *output* is not named here at all. Its name is private to
`EliminateExceptions`, which references the carrier directly in everything it
emits — no downstream pass reconstructs it, so none can misread an unrelated
output that happens to be spelled the same way. It does have to stay distinct
from `resultOutputName`, the output the short `: T` return form mints for every
procedure: were they equal, both would claim one identifier in a throwing
procedure written `: T`, and the signature's `Result<…>` would contradict the
value type the body assigns; the pass freshens past taken names for exactly that
reason.

The member names are derived from the datatype, constructor, and field names
below, following the same convention as `DatatypeDefinition.testerName` and
`DatatypeDefinition.destructorName`, so renaming a constructor here updates its
tester too. A `#guard` next to the datatype definition checks these against the
definition itself. -/

/-- Name of the datatype encoding a throwing procedure's outcome. -/
def exnResultDatatypeName : String := "Result"

/-- Constructor for the normal-return outcome. -/
def exnResultGoodCtor : String := "Good"

/-- Constructor for the exceptional outcome. -/
def exnResultBadCtor : String := "Bad"

/-- Field of `exnResultGoodCtor`, carrying the returned value. -/
def exnResultValueField : String := "value"

/-- Field of `exnResultBadCtor`, carrying the thrown exception. -/
def exnResultErrField : String := "err"

/-- `Result..member` — a member (tester or destructor) of the result datatype. -/
private def exnResultMember (member : String) : String :=
  s!"{exnResultDatatypeName}..{member}"

/-- Tester for the normal-return outcome: `Result..isGood`. -/
def exnResultIsGood : String := exnResultMember s!"is{exnResultGoodCtor}"

/-- Tester for the exceptional outcome: `Result..isBad`. -/
def exnResultIsBad : String := exnResultMember s!"is{exnResultBadCtor}"

/-- Destructor reading the returned value: `Result..value`. -/
def exnResultValue : String := exnResultMember exnResultValueField

/-- Destructor reading the thrown exception: `Result..err`. -/
def exnResultErr : String := exnResultMember exnResultErrField

def multiOutputDatatypeName (fnName : String) : String := s!"$outputs_{fnName}"

def multiOutputCtorName (fnName : String) : String := s!"$mkOutputs_{fnName}"

/-- Must match the name `Resolution.resolveTypeDefinition` generates for a datatype
    field, i.e. `DatatypeDefinition.destructorName`. -/
def multiOutputDestructorName (fnName outName : String) : String :=
  s!"{multiOutputDatatypeName fnName}..{outName}"

def multiOutputPackedName : String := "$packedOutputs"

def multiOutputCallTempName (site : Nat) : String := s!"$callOutputs_{site}"

/-- The base composite NAME of a type reference, for consumers that need the parent
    name rather than its instantiation: `.UserDefined Base` and `.Applied (UserDefined
    Base) args` both peel to `Base`, and a bare `.TVar T` yields its own name `T` (an
    inherited type-var parent, pre-monomorphization). `none` for a type with no nameable
    base (a primitive, collection, etc.) — callers treat that as "no inheritable parent". Used by
    the `extending`-list consumers after `extending` became `List HighTypeMd`:
    field-scope inheritance, the subtype `parentExprMap`/`ancestors`, and diamond checks
    all key on the parent NAME (field names are instantiation-independent), so peeling to
    the base is correct for them; only prelude dependency-collection needs the full type
    (it recurses the args separately). -/
def highBaseName? : HighType → Option Identifier
  | .UserDefined n => some n
  | .Applied base _ => highBaseName? base.val
  | .TVar n => some n   -- name-keyed lookups still want the tvar's own name
  | _ => none

/-- Recurse a `HighType`'s structural constructors (`TSet`/`TMap`/`Applied`/
    `Intersection`/`MultiValuedExpr`), rewriting each NAMED leaf via `f` — which receives
    the leaf's constructor (`.UserDefined` or `.TVar`) and its name, and returns the
    replacement. Source metadata is preserved per node. The shared traversal skeleton for
    `substTypeVars` (here) and `tvarizeType` (Resolution); they differ only in `f`.

    Lives here (not in MonomorphizeComposites, where the substitution originated) so the
    subtype checker can reuse `substTypeVars` for remap-aware generic upcast without an
    import cycle — it depends only on `HighType`/`HighTypeMd`/`Std.HashMap`, all above. -/
partial def mapHighTypeNames (f : (Identifier → HighType) → Identifier → HighType)
    (ty : HighTypeMd) : HighTypeMd :=
  let rec go (ty : HighTypeMd) : HighTypeMd :=
    let v := match ty.val with
      | .UserDefined name => f .UserDefined name
      | .TVar name => f .TVar name
      | .TSet et => .TSet (go et)
      | .TArray et => .TArray (go et)
      | .TMap kt vt => .TMap (go kt) (go vt)
      | .Applied base args => .Applied (go base) (args.map go)
      | .Intersection ts => .Intersection (ts.map go)
      | .MultiValuedExpr ts => .MultiValuedExpr (ts.map go)
      -- Leaves enumerated rather than a `| other => other` wildcard, for the reason given at
      -- `anyHighType`; the silent failure here would be a subtree returned untouched.
      | e@.TVoid | e@.TBool | e@.TInt | e@.TFloat64 | e@.TReal | e@.TString
      | e@(.TBv _) | e@.Unknown => e
    { val := v, source := ty.source }
  go ty

/-- Does `p` hold at any node of `ty` — the node itself, or anything nested inside a generic
    application, collection or intersection?

    The `.attach` on the list arms exposes the `a ∈ args` hypothesis to the termination proof:
    `List.flatMap` gets that from Lean's `wf_preprocess` set automatically, but `List.any` does not. -/
def anyHighType (p : HighType → Bool) (ty : HighType) : Bool :=
  p ty ||
  match ty with
  | .Applied b args =>
    anyHighType p b.val || args.attach.any (fun ⟨x, _⟩ => anyHighType p x.val)
  | .TMap k v => anyHighType p k.val || anyHighType p v.val
  | .TSet e => anyHighType p e.val
  | .TArray e => anyHighType p e.val
  | .Intersection ts => ts.attach.any (fun ⟨x, _⟩ => anyHighType p x.val)
  | .MultiValuedExpr ts => ts.attach.any (fun ⟨x, _⟩ => anyHighType p x.val)
  -- Leaves enumerated rather than a `| _ => false` wildcard, so a NEW compound constructor is a
  -- compile error here instead of a silent non-descent in every predicate built on this.
  | .TVoid | .TBool | .TInt | .TFloat64 | .TReal | .TString
  | .UserDefined _ | .TVar _ | .TBv _ | .Unknown => false
  termination_by ty
  decreasing_by all_goals ast_recursion_decreasing

/-- Every type variable a `HighType` mentions, at any depth, as the `Identifier` that carries its
    binder identity. Used to ask whether a binding is expressed purely in terms of variables that
    are actually IN SCOPE: a binding to a `.TVar` the enclosing entity does not declare names
    nothing, so it cannot count as determining a type argument. The identifier is kept rather than
    its text because a callee's own parameter may be SPELLED like one the caller declares
    (`mapEmpty`'s `V` inside `outer<K, V>`); only `uniqueId` separates them. -/
partial def tvarIdents : HighType → List Identifier
  | .TVar n => [n]
  | .Applied b args => tvarIdents b.val ++ args.flatMap (tvarIdents ·.val)
  | .TMap k v => tvarIdents k.val ++ tvarIdents v.val
  | .TSet e => tvarIdents e.val
  | .TArray e => tvarIdents e.val
  | .Intersection ts => ts.flatMap (tvarIdents ·.val)
  | .MultiValuedExpr ts => ts.flatMap (tvarIdents ·.val)
  | _ => []

/-- The texts of `tvarIdents`. Only for comparing against a declaring entity's own parameter list,
    where the names are the keys and no foreign variable can reach. -/
def tvarNames (ty : HighType) : List String := (tvarIdents ty).map (·.text)

/-- Does a `HighType` mention a type variable (`.TVar`) anywhere — bare, or nested
    inside a generic application / collection / intersection (`Box<T>`, `TotalMap T int`,
    `A & T`)? The recursive counterpart of the top-level `.TVar` test, used where a
    type must be treated as "not yet concrete" if a parameter appears at any depth:
    the poly-`throws` escape deferral in `Resolution.exceptionEscapes`, and
    `ContractPass`'s polymorphic-callee detection. Single definition so those callers
    can't drift apart. -/
def mentionsTVar (ty : HighType) : Bool := anyHighType (· matches .TVar _) ty

/-- Does `ty` contain `.Unknown` anywhere? A nested one (`Sequence<Unknown>`) is as untranslatable
    as a bare one, so a head-only test under-reports. -/
def mentionsUnknown (ty : HighType) : Bool := anyHighType (· matches .Unknown) ty

/-- Whether a type variable is an INFERENCE VARIABLE: one generic call's not-yet-known type
    argument, which resolution creates and solves. Its name starts with `?`, which no Laurel
    identifier does. -/
def isInferVarName (n : String) : Bool := n.startsWith "?"

/-- Whether identifier `r` is an inference variable, by its name. -/
def isInferVar (r : Identifier) : Bool := isInferVarName r.text

/-- The `n`th inference variable, for type parameter `param`: `?T.3`. Unique, since solutions
    are substituted by name. -/
def inferVarName (param : String) (n : Nat) : String := s!"?{param}.{n}"

/-- The type parameter an inference variable stands for, from its name: what a diagnostic shows. -/
def inferVarParam (name : String) : String :=
  let parts := ((name.drop 1).toString).splitOn "."
  ".".intercalate (parts.take (parts.length - 1))

/-- Does `ty` contain an inference variable anywhere? -/
def mentionsInferVar (ty : HighType) : Bool :=
  anyHighType (fun t => match t with | .TVar r => isInferVar r | _ => false) ty

/-- Does `ty` contain the type variable named `n`? -/
def mentionsTVarNamed (n : String) (ty : HighType) : Bool :=
  anyHighType (fun t => match t with | .TVar r => r.text == n | _ => false) ty

/-- Solve inference variables by aligning two types: `?n ↦ τ` where one side is `?n` and `τ`
    mentions neither `?n` nor `Unknown`. A mismatch binds nothing (the caller's check reports
    it), and a variable `acc` already solves keeps its solution. -/
partial def solveInferVars (a b : HighType) (acc : Std.HashMap String HighType := {})
    : Std.HashMap String HighType :=
  let bind (r : Identifier) (t : HighType) (acc : Std.HashMap String HighType) :=
    if acc.contains r.text || mentionsUnknown t || mentionsTVarNamed r.text t then acc
    else acc.insert r.text t
  match a, b with
  | .TVar r, _ =>
    if isInferVar r then bind r b acc
    else match b with
      | .TVar s => if isInferVar s then bind s a acc else acc
      | _ => acc
  | _, .TVar s => if isInferVar s then bind s a acc else acc
  | .Applied ab aargs, .Applied bb bargs =>
    if aargs.length != bargs.length then acc
    else (aargs.zip bargs).foldl (fun acc (x, y) => solveInferVars x.val y.val acc)
      (solveInferVars ab.val bb.val acc)
  | .TMap ak av, .TMap bk bv => solveInferVars av.val bv.val (solveInferVars ak.val bk.val acc)
  | .TSet ae, .TSet be => solveInferVars ae.val be.val acc
  | .TArray ae, .TArray be => solveInferVars ae.val be.val acc
  | .MultiValuedExpr as, .MultiValuedExpr bs =>
    if as.length != bs.length then acc
    else (as.zip bs).foldl (fun acc (x, y) => solveInferVars x.val y.val acc) acc
  | _, _ => acc

/-- Substitute type variables (by name) throughout a `HighType`. A parameter may appear as
    `.TVar name` (when resolution scoped it) or `.UserDefined name` (if it didn't); either
    is replaced by its `subst` entry (by name), or left as-is. -/
partial def substTypeVars (subst : Std.HashMap String HighTypeMd) (ty : HighTypeMd) : HighTypeMd :=
  mapHighTypeNames (fun ctor name =>
    match subst.get? name.text with
    | some replacement => replacement.val
    | none => ctor name) ty

/-- Apply a generic alias's type arguments to its target: bind `params ↦ args` and substitute
    into `target` (via `substTypeVars`). Returns `none` when `params` is empty (a monomorphic
    alias erroneously reaching an `.Applied` position) or the arity doesn't match — the caller
    then leaves the application unfolded for an upstream arity error. Does NOT recurse: each
    caller (`TypeAliasElim.resolveAliasType`, `TypeLattice.unfold`) recurses with its own
    recursor. Single source of truth for the alias-arg substitution so the consistency relation
    (`unfold`) and the elimination pass cannot drift — the lockstep the false-twin tests pin. -/
def applyAliasArgs (params : List Identifier) (args : List HighTypeMd) (target : HighTypeMd) :
    Option HighTypeMd :=
  if !params.isEmpty && params.length == args.length then
    let subst : Std.HashMap String HighTypeMd :=
      (params.zip args).foldl (fun m (p, a) => m.insert p.text a) {}
    some (substTypeVars subst target)
  else none

/-- The type `new ref<typeArgs…>` allocates: `ref`, or the application `ref<typeArgs…>`, which
    lets monomorphization see the instantiation. -/
def allocatedType (ref : Identifier) (typeArgs : List HighTypeMd) (source : FileRange) :
    HighTypeMd :=
  if typeArgs.isEmpty then ⟨.UserDefined ref, source⟩
  else ⟨.Applied ⟨.UserDefined ref, source⟩ typeArgs, source⟩

theorem Condition.sizeOf_condition_lt (c : Condition) : sizeOf c.condition < 1 + sizeOf c := by
  cases c; grind

theorem CatchClause.sizeOf_body_lt (c : CatchClause) : sizeOf c.body < 1 + sizeOf c := by
  cases c; grind

theorem CatchClause.sizeOf_predicate_lt (c : CatchClause) : sizeOf c.predicate < 1 + sizeOf c := by
  cases c; grind

/-- The target expression inside a `Variable.Field` is strictly smaller than the `Field` itself.
Useful for termination proofs when recursing into `Variable.Field` targets. -/
theorem Variable.sizeOf_field_target_lt (target : AstNode StmtExpr) (fieldName : Identifier) :
    sizeOf target < sizeOf (Variable.Field target fieldName) := by
  simp; omega

/-- Variant of `sizeOf_field_target_lt` that works directly with an `AstNode Variable`
whose `.val` is known to be a `Field`. Eliminates the common three-line termination proof pattern:
```
have := Variable.sizeOf_field_target_lt target fieldName
have : sizeOf v.val = sizeOf (Variable.Field target fieldName) := by exact congrArg sizeOf h
omega
```
-/
theorem Variable.sizeOf_field_target_lt_of_eq {v : AstNode Variable}
    {target : AstNode StmtExpr} {fieldName : Identifier}
    (h : v.val = Variable.Field target fieldName) :
    sizeOf target < sizeOf v := by
  have := AstNode.sizeOf_val_lt v
  have := Variable.sizeOf_field_target_lt target fieldName
  have : sizeOf v.val = sizeOf (Variable.Field target fieldName) := congrArg sizeOf h
  omega

/-- The array of an `ArrayElement` variable is smaller than the variable, as a termination measure. -/
theorem Variable.sizeOf_arrayElement_array_lt_of_eq {v : AstNode Variable}
    {array index : AstNode StmtExpr} (h : v.val = Variable.ArrayElement array index) :
    sizeOf array < sizeOf v := by
  have hv := AstNode.sizeOf_val_lt v
  have heq : sizeOf v.val = sizeOf (Variable.ArrayElement array index) := congrArg sizeOf h
  simp at heq; omega

/-- The index of an `ArrayElement` variable is smaller than the variable, as a termination measure. -/
theorem Variable.sizeOf_arrayElement_index_lt_of_eq {v : AstNode Variable}
    {array index : AstNode StmtExpr} (h : v.val = Variable.ArrayElement array index) :
    sizeOf index < sizeOf v := by
  have hv := AstNode.sizeOf_val_lt v
  have heq : sizeOf v.val = sizeOf (Variable.ArrayElement array index) := congrArg sizeOf h
  simp at heq; omega

/-- Apply a monadic transformation to the condition expression, preserving the summary. -/
@[expose]
def Condition.mapM [Monad m] (f : AstNode StmtExpr → m (AstNode StmtExpr)) (c : Condition) : m Condition :=
  return { c with condition := ← f c.condition }

/-- Apply a pure transformation to the condition expression, preserving the summary. -/
def Condition.mapCondition (f : AstNode StmtExpr → AstNode StmtExpr) (c : Condition) : Condition :=
  { c with condition := f c.condition }

/-- Build a provenance from a source location. -/
def fileRangeToProvenance (source : FileRange) : Provenance :=
  Provenance.ofSourceRange source.file source.range

/-- Build Core metadata from a source location. -/
def fileRangeToCoreMd (source : FileRange) : Imperative.MetaData Core.Expression :=
  Imperative.MetaData.ofProvenance (fileRangeToProvenance source)

/-- Build Core metadata from an AstNode's source location. -/
def astNodeToCoreMd (node : AstNode α) : Imperative.MetaData Core.Expression :=
  fileRangeToCoreMd node.source

/-- Build Core metadata from an Identifier's source location. -/
def identifierToCoreMd (id : Identifier) : Imperative.MetaData Core.Expression :=
  fileRangeToCoreMd id.source

/-- Create a Message from a source location and a message. -/
def diagnosticFromSource (source : FileRange) (msg : String) (type : MessageKind := .userError) : Message :=
  Message.withRange source msg type

instance : Inhabited StmtExpr where
  default := .Hole

instance : Inhabited (AstNode Variable) where
  default := { val := .Local default, source := default }

instance : Inhabited HighTypeMd where
  default := { val := HighType.Unknown, source := default }

instance : Inhabited StmtExprMd where
  default := { val := default, source := default }

def highEq (a : HighTypeMd) (b : HighTypeMd) : Bool := match _a: a.val, _b: b.val with
  | HighType.TVoid, HighType.TVoid => true
  | HighType.TBool, HighType.TBool => true
  | HighType.TInt, HighType.TInt => true
  | HighType.TFloat64, HighType.TFloat64 => true
  | HighType.TReal, HighType.TReal => true
  | HighType.TString, HighType.TString => true
  | HighType.TBv n1, HighType.TBv n2 => n1 == n2
  | HighType.TSet t1, HighType.TSet t2 => highEq t1 t2
  | HighType.TArray t1, HighType.TArray t2 => highEq t1 t2
  | HighType.TMap k1 v1, HighType.TMap k2 v2 => highEq k1 k2 && highEq v1 v2
  | HighType.UserDefined r1, HighType.UserDefined r2 => r1.text == r2.text
  | HighType.TVar r1, HighType.TVar r2 => r1.text == r2.text
  | HighType.Applied b1 args1, HighType.Applied b2 args2 =>
      highEq b1 b2 && args1.length == args2.length && (args1.attach.zip args2 |>.all (fun (a1, a2) => highEq a1.1 a2))
  | HighType.Intersection ts1, HighType.Intersection ts2 =>
      ts1.length == ts2.length && (ts1.attach.zip ts2 |>.all (fun (t1, t2) => highEq t1.1 t2))
  | HighType.Unknown, HighType.Unknown => true
  | HighType.MultiValuedExpr ts1, HighType.MultiValuedExpr ts2 =>
      ts1.length == ts2.length && (ts1.attach.zip ts2 |>.all (fun (t1, t2) => highEq t1.1 t2))
  | _, _ => false
  termination_by (SizeOf.sizeOf a)
  decreasing_by
    all_goals (cases a; cases b; try term_by_mem)
    . cases a1; term_by_mem
    . cases t1; term_by_mem
    . cases t1; term_by_mem

instance : BEq HighTypeMd where
  beq := highEq

instance : BEq HighType where
  beq a b := highEq ⟨a, default⟩ ⟨b, default⟩


/-- Structurally match a DECLARED type (which may mention type variables `.TVar`)
    against an ACTUAL type, accumulating bindings `tv ↦ actual`: matching the declared
    param `Box<T>` against an arg of type `Box<int>` yields `T ↦ int`. It is the primitive
    of call-site type-argument inference (`callSiteTypeSubst`).

    Matching, not unification (binds a `.TVar` only on the DECLARED side): we infer one
    procedure's type args from a single call's arg types, so no two-sided `F<X>` vs `F<Y>`
    constraint ever arises. The actual side is NOT always ground — a pristine poly body's
    internal call can pass `b : Box<T>` — so matching may bind `T ↦ .TVar T`; that binding
    isn't special-cased here: `callSiteTypeSubst` keeps it only for a type variable the call
    site declares. (The occurs-check analogue — a divergent recursive generic — is the
    worklist depth cap's job.)

    Returns the extended binding map, or `none` on a structural mismatch (different
    head constructors / arities) or an INCONSISTENT binding (a `tv` matched to two
    different types — a genuine type error the caller surfaces loudly).
    `acc` threads bindings across multiple parameters. -/
def matchTypeArg (declared actual : HighType)
    (acc : Std.HashMap String HighType) : Option (Std.HashMap String HighType) :=
  match _h : declared with
  | .TVar tv =>
    match acc.get? tv.text with
    | some prev => if highEq ⟨prev, .unknown⟩ ⟨actual, .unknown⟩ then some acc else none  -- inconsistent
    | none => some (acc.insert tv.text actual)
  | .Applied db dargs =>
    match actual with
    | .Applied ab aargs =>
      if dargs.length != aargs.length then none
      -- SELF-GUARD: two `.UserDefined` heads with different base names must NOT match.
      -- The head recursion below binds nothing for `.UserDefined`/`.UserDefined` (it hits
      -- the catch-all), so without this `Box<T>` would structurally match `Pair<int>` on
      -- arity alone (MatchTypeArgTest case 7). No live wrong-accept today — the earlier
      -- gradual-assignability gate rejects such args — but this makes monomorphization
      -- self-guarding rather than trusting an upstream pass. Only the both-named-mismatch
      -- case is constrained; every other head shape keeps the prior behavior.
      else if (match db.val, ab.val with
               | .UserDefined dn, .UserDefined an => dn.text != an.text
               | _, _ => false) then none
      else
        -- match the head, then each arg positionally, threading `acc`
        match matchTypeArg db.val ab.val acc with
        | none => none
        | some acc1 =>
          -- `.attach` on the zipped pairs exposes `⟨d,a⟩ ∈ dargs.zip aargs`, from which
          -- `List.of_mem_zip` recovers `d ∈ dargs` for the termination measure.
          (dargs.zip aargs).attach.foldl (fun acc? ⟨(d, a), _⟩ =>
            acc?.bind (fun m => matchTypeArg d.val a.val m)) (some acc1)
    | _ => none
  | .TSet dv => match actual with | .TSet av => matchTypeArg dv.val av.val acc | _ => none
  | .TMap dk dv => match actual with
    | .TMap ak av => (matchTypeArg dk.val ak.val acc).bind (fun m => matchTypeArg dv.val av.val m)
    | _ => none
  | .TArray dv => match actual with | .TArray av => matchTypeArg dv.val av.val acc | _ => none
  -- A concrete declared type (no tyvar) need only be consistent with the actual;
  -- we don't constrain it (any mismatch is a separate type error, not our concern).
  | _ => some acc
  termination_by declared
  decreasing_by
    -- Most goals recurse into a `.val` child (`db`/`dv`/`dk`), closed by the shared tactic.
    -- The `.Applied` args case recurses on `d.val` for `⟨d,a⟩ ∈ dargs.zip aargs`; recover
    -- `d ∈ dargs` via `List.of_mem_zip` first, then it too closes by the shared tactic.
    all_goals (try (rename_i h; have := (List.of_mem_zip h).1))
    all_goals ast_recursion_decreasing

/-- The proof-relevant verdict of `coerce sub sup`: not just "is `sub <: sup`?" but
    *how* to realize the coercion. `coerce` returns `some verdict` exactly when the
    subtype holds (so `isConsistentSubtype := (coerce ..).isSome`), and the verdict
    tells the frontend's `realizeCoercion` which runtime term to insert. The four
    constructors are exactly the distinct realizer outputs — none collapses into another,
    because each maps to a DIFFERENT operation:

    | verdict     | when                                   | realizer must emit        |
    |-------------|----------------------------------------|---------------------------|
    | `refl`      | same type after unfold, or wildcard    | nothing (identity)        |
    | `upcast`    | nominal composite ≤ ancestor composite | nothing — SAME represn.   |
    | `widen T`   | numeric `int ≤ real/float64`           | `int_to_real` — subtype   |
    |             |                                        |   but DIFFERENT represn.  |
     | `implicitCast f args` | `A` ≤ `B` by an `implicit` `f` | `f<args>(e)`, by resolution |

    Why NOT fewer cases:
    - `upcast` vs `widen`: both are subtyping (`int <: real` just like `Dog <: Animal`),
      but `upcast` is representation-preserving (a subclass reference already IS a
      superclass reference → identity), whereas `int` and `real` have different Core
      sorts, so `widen` needs the `int_to_real` conversion. Merging them and realizing
      as identity would hand Core an `int` in a `real` slot — malformed downstream.
    - `widen` carries a `HighType` because the realizer needs the concrete target type to
      name the exact runtime function.

    Truthiness is NOT a verdict here (it is not subtyping — `list` is not `<: bool`); it is
    a separate `toBool` hook fired only at boolean-context slots, so `coerce` stays an
    honest subtype judgment. -/
inductive Coercion where
  | refl
  | upcast
  | widen (target : HighType)
  | implicitCast (proc : String) (typeArgs : List HighTypeMd)
  deriving Inhabited

structure ImplicitCast where
  name : String
  typeParams : List String
  input : HighTypeMd
  output : HighTypeMd
  total : Bool
  inputId : Option Nat := none
  preconditions : List StmtExprMd := []

def ImplicitCast.ofProcedures (procs : List Procedure) : List ImplicitCast :=
  procs.filterMap fun p =>
    match p.isImplicit, p.inputs, p.outputs with
    | true, [i], [o] =>
      let params := p.typeArgs.map (·.text)
      let tvarize := mapHighTypeNames fun ctor n => if params.contains n.text then .TVar n else ctor n
      some { name := p.name.text, typeParams := params, input := tvarize i.type,
             output := tvarize o.type, total := p.preconditions.isEmpty }
    | _, _, _ => none

@[expose] def Procedure.clearCastMarkers (p : Procedure) : Procedure :=
  { p with isImplicit := false, isFrame := false }

def ImplicitCast.ofFrameProcedures (procs : List Procedure) : List ImplicitCast :=
  ImplicitCast.ofProcedures (procs.map fun p => { p with isImplicit := p.isFrame })

def ImplicitCast.withContracts (casts : List ImplicitCast) (resolved : List Procedure) : List ImplicitCast :=
  casts.map fun c =>
    match resolved.find? (·.name.text == c.name) with
    | some p => match p.inputs with
      | [i] => { c with inputId := i.name.uniqueId, preconditions := p.preconditions.map (·.condition) }
      | _ => c
    | none => c

/-- Lookup tables threaded through subtyping/consistency checks. Built from
    the program's `TypeDefinition`s by the resolution pass:
    - `unfoldMap` maps an alias or constrained type's name to the type it
      unwraps to (alias target / constrained base). Followed transitively to
      reach a non-alias, non-constrained type.
    - `parentExprMap` maps a composite type's name to its type-param names + its
      *direct* parent type EXPRESSIONS (`extending` list, verbatim). The name-walk
      subtype check (`ancestors`) projects these to parent names via
      `directParentNames`; `substitutedAncestors` uses the full expressions to
      compute the true supertypes of an instantiation (applying the `extends` remap).

    Keyed by type-name *text* (`String`), not `Identifier`: this is consistent
    with how `highEq` decides `UserDefined` equality (by `.text`), and is forced
    because the lattice is built from the *unresolved* program in
    `TypeLattice.ofTypes`, before the resolution pass assigns `uniqueId`s.
    Consequence: nominal type identity is by name text, so subtyping
    (`ancestors` walking parent names) assumes type names are globally unique.
    Safe today (no module system); revisit when modules / namespacing / imports
    land, since two distinct same-named types would otherwise share an
    inheritance chain. -/
structure TypeLattice where
  -- The type-param names let `unfold` substitute a generic alias's args
  -- (`Foo<int>` ⇒ target[T↦int]) so the consistency relation agrees with what
  -- `TypeAliasElim` produces (empty param list for a monomorphic alias).
  unfoldMap : Std.HashMap String (List Identifier × HighTypeMd) := {}
  -- Per composite name: type-param names + verbatim parent expressions (see docstring above).
  parentExprMap : Std.HashMap String (List Identifier × List HighTypeMd) := {}
  /-- Names RESERVED by the frontend's coercion machinery: the box/unbox bridge procedures
      and datatype constructors/accessors the `realizeCoercion` realizer synthesizes calls to
      (e.g. the Python pipeline's `from_int`, `Any_sets!`, `Any..as_Dict!`, `int_to_real`,
      `exception`). The realizer inserts calls to these by bare name and assumes they always
      resolve to their prelude declarations; a user binding that shadowed one would break that
      assumption (the synthesized call would re-resolve to the local). So a local/parameter/
      quantifier binding whose name is reserved is rejected at its binding site with a user
      diagnostic, exactly as a keyword would be. Empty for native Laurel (no reservations). -/
  reservedNames : Std.HashSet String := {}
  /-- Caller-supplied REALIZER for an abstract `Coercion` verdict: maps the verdict
      plus the term being coerced to a rewritten term carrying the concrete runtime
      coercion call. `none` (the default, for native Laurel) means "identity" — no
      coercion term is inserted. The Python frontend sets this to its box/unbox
      vocabulary. This REALIZES an already-decided verdict; it makes no subtyping
      decision, so it can never disagree with `coerce`. -/
  realizeCoercion : Option (Coercion → StmtExprMd → StmtExprMd) := none
  /-- Caller-supplied TRUTHINESS realizer: maps an operand's `HighType` plus the term to a
      bool-typed term (e.g. Python `str_to_bool`/`int_to_bool`/`Any_to_bool`). Truthiness is a
      boolean-CONTEXT coercion, NOT subtyping (a coercion to `bool` would be non-functional: unbox
      vs truthify), so it lives here as a separate hook applied at bool-context sites
      (if/assert/assume/bool-ops), not in `coerce`. `none` (native Laurel) = identity. -/
  toBool : Option (HighType → StmtExprMd → StmtExprMd) := none
  datatypeVariance : Std.HashMap String (List Bool) := {}
  implicitCasts : List ImplicitCast := []
  frameCasts : List ImplicitCast := []
  deriving Inhabited

/-- Unfold aliases and constrained types to their underlying type.
    Composites and primitives are returned unchanged. A `visited` set guards
    against cycles in the alias/constrained graph (already cycle-checked
    elsewhere, but keeps `unfold` safe to call independently).

    INVARIANT (AST producers): the primitive keywords `int`/`real`/`bool`/`string`
    must not be used as user type names. `unfold` canonicalizes a `UserDefined` with
    one of those names to the corresponding primitive, so a user/generated type so
    named would be silently reinterpreted. The Laurel parser already reserves these
    (`composite real { … }` fails to parse), so this only constrains non-parser AST
    producers (frontends / generated ASTs). -/
partial def TypeLattice.unfold (ctx : TypeLattice) (ty : HighTypeMd)
    (visited : Std.HashSet String := {}) : HighTypeMd :=
  match ty.val with
  | .UserDefined name =>
    -- A `UserDefined` whose name is a primitive keyword is that primitive. Some paths
    -- (e.g. a `TFloat64`/`real` name round-trip, or a stub type written by name) yield a
    -- phantom `UserDefined "real"` that must denote `TReal` — otherwise it collides with a
    -- genuine `TReal` (both print "real") and `coerce`/`highEq` wrongly reject them.
    match name.text with
    | "real" => { ty with val := .TReal }
    | "int" => { ty with val := .TInt }
    | "bool" => { ty with val := .TBool }
    | "string" => { ty with val := .TString }
    | _ =>
      if visited.contains name.text then ty
      else match ctx.unfoldMap.get? name.text with
        -- Monomorphic alias / constrained-type base: splice the target.
        | some ([], target) => ctx.unfold target (visited.insert name.text)
        | _ => ty
  -- A generic-alias application `Foo<τ…>` where `Foo` is an alias with params: bind
  -- `params ↦ τ…`, substitute into the target, and recurse. (Mirrors `TypeAliasElim`'s
  -- `resolveAliasType`, so the consistency relation agrees with what elimination produces.)
  -- A non-alias `.Applied` (a real generic composite/datatype) is not in `unfoldMap` ⇒
  -- returned UNCHANGED — `unfold` only rewrites aliases. Generic datatypes/composites keep
  -- their args here; `isConsistent`/`isSubtype` then check them element-wise (invariantly),
  -- so `Opt<int>` and `Opt<bool>` are distinct rather than both erased to `Opt`.
  | .Applied base args =>
    match base.val with
    | .UserDefined name =>
      if visited.contains name.text then ty
      else match ctx.unfoldMap.get? name.text with
        | some (params, target) =>
          match applyAliasArgs params args target with
          | some t => ctx.unfold t (visited.insert name.text)
          | none => ty
        | none => ty
    | _ => ty
  | _ => ty

/-- The direct parent NAMES of a composite, projected from `parentExprMap`'s parent
    EXPRESSIONS (peeling each to its base name). This is the name-only view the subtype
    walk needs; the full expressions stay in `parentExprMap` for `substitutedAncestors`. -/
private def TypeLattice.directParentNames (ctx : TypeLattice) (name : String) : List String :=
  match ctx.parentExprMap.get? name with
  | some (_, exprs) => exprs.filterMap (fun e => (highBaseName? e.val).map (·.text))
  | none => []

/-- All ancestors of a composite type (including itself), reachable via repeated
    `extending` lookups. Visited-set graph traversal (`parents ++ rest`, so DFS —
    but order is irrelevant since the result is a set): `acc` doubles as the visited
    set, each name inserted before its parents are enqueued, so each is processed at
    most once. `acc` only grows, so cycles in a malformed graph terminate — no `fuel`. -/
partial def TypeLattice.ancestors (ctx : TypeLattice) (name : String) : Std.HashSet String :=
  let rec go (acc : Std.HashSet String) (frontier : List String) : Std.HashSet String :=
    match frontier with
    | [] => acc
    | n :: rest =>
      if acc.contains n then go acc rest
      else
        let acc' := acc.insert n
        let parents := ctx.directParentNames n
        go acc' (parents ++ rest)
  go {} [name]

/-- The unique element of `names` that is a subtype of every element (the most
    specific), or `none` when none dominates.

    `ancestors` is reflexive (`go {} [name]` seeds with `name`), so an element
    dominates itself with no special case. On an acyclic `extending` graph at most one
    element can dominate -- two dominators would be mutually reachable, which needs a
    cycle -- so `find?` is equivalent to demanding a singleton. Resolution rejects a cycle
    (`A extends B`, `B extends A`) but still checks calls through it, and in one `find?`
    returns whichever mutually-reachable name it reaches first; that pick is
    order-dependent, unlike every acyclic case.

    Each ancestor set is computed ONCE, outside the inner `all`: that lambda runs per
    pair, so computing it inside would cost a graph walk per pair.

    Serves both directions of specificity, differing only in the set passed and in
    what an absent winner means: the most-specific *declarer* of an inherited member
    (`resolveInheritedMember`) and the join of a set of types (`commonAncestor`). -/
private def TypeLattice.mostSpecific (ctx : TypeLattice) (names : List String) : Option String :=
  let withAncestors := names.map fun n => (n, ctx.ancestors n)
  (withAncestors.find? fun (_, anc) => names.all anc.contains).map Prod.fst

/-- The elements of `names` that no OTHER element is a strict subtype of -- the
    most-specific ones, i.e. the maximal antichain under `extending`.

    This is what an ambiguity is *between*. A declarer that some other declarer sits
    strictly below is shadowed along that branch and can never be selected, so naming it
    as a candidate would describe a choice the resolver does not have: for `A` declaring
    `m`, `B extends A` overriding it, and unrelated `C` also declaring it, a type
    extending `B, C` is ambiguous between `B` and `C` alone -- `A` is out, and calling
    `A` and `B` "unrelated" would be false besides, since `B <: A`.

    Reflexivity is why the comparison excludes `n` itself: every element is its own
    ancestor, so an unguarded test would find each element dominated by itself and
    return nothing.

    Dominance is STRICT (`!nAnc.contains other`), which matters only for an `extending`
    cycle (resolution rejects one but still checks calls through it): two
    mutually-extending names each contain the other, so a non-strict test calls each
    dominated by the other and drops BOTH. For `Ac <-> Bc` both declaring `m` with
    unrelated `Cc`, and `Tc extends Bc, Cc`, a non-strict test yields "the unrelated
    types Cc" -- one name, for an ambiguity, and a set that no longer contains the
    branch the user has to choose between. Strictness keeps a cyclic pair in the list,
    where the message is at least honest about what competes. `InheritedCallDominance`
    D7 pins this.

    Filtering never changes WHETHER a call is ambiguous, only which names are reported:
    `mostSpecific` returns `some` exactly when this antichain is a singleton. (Acyclic
    case; in a cycle `mostSpecific` already returns `some`, so this is unreachable.) -/
private def TypeLattice.nonDominated (ctx : TypeLattice) (names : List String) : List String :=
  let withAncestors := names.map fun n => (n, ctx.ancestors n)
  (withAncestors.filter fun (n, nAnc) =>
    !(withAncestors.any fun (other, otherAnc) =>
        other != n && otherAnc.contains n && !nAnc.contains other)).map Prod.fst

/-- Outcome of resolving an instance procedure inherited through `extends`: the
    unique most-specific declarer, none, or a same-specificity ambiguity the caller
    must reject.

    Procedures only. Inherited FIELDS bypass this: `typeScope` copies each parent's
    scope in `extending` order (see `Resolution.lean`), so a field declared by two
    incomparable parents gets a silent last-parent-wins pick, not the ambiguity this
    type surfaces. Routing fields here would change field-resolution behaviour and
    wants its own change; flagged so the asymmetry is not read as an oversight.

    `ambiguous` carries the non-dominated declarers only -- the antichain the ambiguity
    is between -- sorted, since they come from a `HashSet` walk and the diagnostic text is
    derived from them. A shadowed declarer is omitted: it is not a choice the resolver
    has. `resolved` needs no such guarantee -- dominance makes its winner unique. -/
inductive MemberResolution where
  | resolved (declarer : String)
  | undeclared
  | ambiguous (candidates : List String)
  deriving Repr, BEq

/-- Resolve `p` (in practice "declares instance procedure m") across `name`'s
    ancestor chain by MOST-SPECIFIC declarer, the standard rule for static
    multiple-inheritance name lookup (cf. Java interface defaults, C++ member lookup):
    among the ancestors declaring the member, the one that is a subtype of every other
    declarer wins, so an override on a nearer type shadows a farther one along any
    single chain. Declarers on incomparable branches (a diamond: `D extends L, R`,
    both declaring, `D` not) have no most-specific declarer and yield `ambiguous` —
    never a silent pick. `name` is itself a candidate, so a type declaring its own
    member resolves to itself. -/
def TypeLattice.resolveInheritedMember
    (ctx : TypeLattice) (name : String) (p : String → Bool) : MemberResolution :=
  if p name then .resolved name else
  -- `ancestors` is a `HashSet`, so this list's order is incidental: specificity
  -- comes from the subtype relation below, never from position.
  match (ctx.ancestors name).toList.filter p with
  | [] => .undeclared
  | declarers =>
    -- Deduplicated by DECLARER IDENTITY (each ancestor visited once), which stops a
    -- shared base forging a false winner: every composite extends a common root
    -- (Object), yet a diamond `Z extends P, Q` with both declaring `m` yields two
    -- DISTINCT declarers, neither dominating => `ambiguous`. One declaration
    -- reached by two paths is a single entry => `resolved`.
    match ctx.mostSpecific declarers with
    | some winner => .resolved winner
    -- Report the antichain, not every declarer: a dominated declarer is shadowed and
    -- could never be selected (see `nonDominated`). Sorted, since the declarers come
    -- from a `HashSet` walk and the diagnostic text is derived from this list.
    | none => .ambiguous ((ctx.nonDominated declarers).mergeSort (· < ·))

/-- The least common ancestor (join) of a list of composite type names in the
    `extending` hierarchy: the unique most-specific type that is an ancestor of
    every name. Used to type a `catch` binding at the join of the exception types
    that reach it, so `e#field` is well-typed against the shared supertype
    without a downcast.

    Returns `none` when there is no common ancestor, or when the join is
    *ambiguous* — two or more equally-specific common ancestors, possible under
    multiple inheritance (`extends A, B`). Callers treat `none` as "type at
    `Unknown`"; the `try`/`catch` check in `Resolution` reports the
    missing/ambiguous join as an error there.

    A singleton list joins to itself (a type is its own most-specific ancestor). -/
def TypeLattice.commonAncestor (ctx : TypeLattice) (names : List String) : Option String :=
  match names with
  | [] => none
  | first :: rest =>
    -- Common ancestors: ancestors of `first` that are also ancestors of every
    -- other name. The join is the most specific of those -- the same dominance
    -- rule `resolveInheritedMember` applies to declarers, hence `mostSpecific`
    -- for both.
    ctx.mostSpecific <| (ctx.ancestors first).toList.filter fun a =>
      rest.all fun n => (ctx.ancestors n).contains a

/-- The instantiation-tag arms COMMON to both monomorphization (`tyTag`) and heap-box
    naming (`appliedBoxTag`): identifier-legal, `$`-delimited, `none` on any type the caller
    doesn't handle. The two callers differ only in the extra leaf arm (`tyTag` allows `.TVoid`,
    `appliedBoxTag` adds none), supplied via `leaf` (see below). Returning `none` (not a
    catch-all) on an untaggable arg is important: such an arg has no stable name, so a
    `Box<T>` (unbound `T`) argument makes the whole tag `none` (fail loud). E.g.
    `Box<Pair<int,bool>>` → `Box$a1$Pair$a2$int$bool`,
    `Box<TotalMap int int>` → `Box$a1$TotalMap$a2$int$int`.

    INJECTIVITY CAVEAT: this encoding is NOT injective in general. The `$`-delimited join is
    only injective under the assumption that no rendered leaf name itself contains `$` — but
    `$` is a legal identifier character, so a user composite literally named `Pair$a2$int$bool`
    renders the same string as `Box<Pair<int,bool>>`'s inner tag, and `Pair<X$Y,Z>` collides
    with `Pair<X,Y$Z>` (a `$` migrating across the comma). Such collisions are NOT prevented
    here; they are caught DOWNSTREAM — a coalesced composite with a divergent field layout
    fails the duplicate-definition / type re-resolution net after `MonomorphizeComposites`
    (see `LaurelCompilationPipeline.runLaurelPasses`), and divergent value sorts fail the Core
    type checker. Making this encoding injective (escaping/length-prefixing `$`) would be a
    defense-in-depth hardening; today the downstream nets are what guarantee soundness. -/
-- `leaf` (the caller's extra arm) is consulted first, then the shared arms recurse on
-- `instTagCommon leaf` STRUCTURALLY — that direct recursion is what lets this be a total `def`
-- (an opaque `recurse` callback would hide the subterm decrease from the termination checker).
def instTagCommon (leaf : HighType → Option String) (ty : HighType) : Option String :=
  match leaf ty with
  | some t => some t
  | none =>
  match ty with
  | .TInt => some "int" | .TBool => some "bool" | .TReal => some "real"
  | .TString => some "string" | .TFloat64 => some "float64"
  | .TBv n => some s!"bv{n}"
  | .UserDefined n => some n.text
  | .Applied b as =>
    match b.val with
    | .UserDefined n => do
      let argTags ← as.attach.mapM (fun ⟨a, _⟩ => instTagCommon leaf a.val)
      some s!"{n.text}$a{argTags.length}${String.intercalate "$" argTags}"
    | _ => none
  -- Built-in collection formers tag like a 2-/1-ary applied type, so a `TotalMap`-/`Set`-typed
  -- composite FIELD can be heap-boxed (the box-name fns route through this tagger). These are
  -- their own HighType nodes (`.TMap`/`.TSet`), NOT `.Applied` heads: `TotalMap K V` has a
  -- dedicated surface production (`totalMapType`) that parses to `.TMap`, and `.TSet` has no
  -- surface production today (so only the `.TMap` arm is exercised — see lines 1162/1316).
  --
  -- Tagged `TotalMap$a2$…`, matching the surface spelling. (A user composite literally named
  -- `TotalMap$a2$int$int` still collides — see the injectivity caveat above.) The `do`-block
  -- short-circuits to `none` on an untaggable element (e.g. a nested `.TVar`), fail-loud
  -- exactly like the `.Applied` arm.
  | .TMap k v => do
    let kt ← instTagCommon leaf k.val
    let vt ← instTagCommon leaf v.val
    some s!"TotalMap$a2${kt}${vt}"
  -- `.TSet` is unreachable today (no Set surface production — LaurelGrammar.st has only
  -- `totalMapType`); kept for symmetry with `.TMap` / the `.TSet` arm in `isConsistent`.
  | .TSet e => do
    let et ← instTagCommon leaf e.val
    some s!"Set$a1${et}"
  | .TArray e => do
    let et ← instTagCommon leaf e.val
    some s!"Array$a1${et}"
  | _ => none
  termination_by ty
  decreasing_by ast_recursion_decreasing


/-- The fully-SUBSTITUTED ancestor TYPES of `C<args>`. Starting from the
    given composite `name` instantiated at `args`, look up `(params, parentExprs)` in
    `parentExprMap`, substitute `{params := args}` into each parent EXPRESSION, and recurse
    on each substituted parent — so `P2<A,B> extends Pair<B,A>` gives `P2<int,bool>` the TRUE
    supertype `Pair<bool,int>` (NOT `Pair<int,bool>`), and `extends Base<int>` yields
    `Base<int>` regardless of the child's own args (concretization). This remap is what makes
    upcasting sound under type-argument substitution. Returns the parent types (NOT including `C<args>` itself);
    `isSubtype` checks the target against this set with INVARIANT args.
    Termination: `highEq` dedup drops structural repeats (a malformed cyclic `extends`
    stops re-enqueuing) + `fuel` backstop. -/
partial def TypeLattice.substitutedAncestors (ctx : TypeLattice)
    (name : String) (args : List HighTypeMd) : List HighTypeMd := Id.run do
  let mut out : Array HighTypeMd := #[]
  -- `out` by base name, for the dedup
  let mut byBase : Std.HashMap String (List HighTypeMd) := {}
  -- worklist of (composite name, its concrete args) to expand, from `next` on
  let mut work : Array (String × List HighTypeMd) := #[(name, args)]
  let mut next := 0
  let mut fuel : Nat := 1024
  while next < work.size && fuel > 0 do
    fuel := fuel - 1
    let (curName, curArgs) := work[next]!
    next := next + 1
    match ctx.parentExprMap.get? curName with
    | none => pure ()
    | some (params, parentExprs) =>
      let subst : Std.HashMap String HighTypeMd :=
        (params.zip curArgs).foldl (fun m (p, a) => m.insert p.text a) {}
      for pe in parentExprs do
        let pe' := substTypeVars subst pe
        -- Dedup by `highEq` — the same equality `isSubtype` uses on these ancestors — among the
        -- ancestors with the same base, as `highEq` equates no two with different bases.
        let base := ((highBaseName? pe'.val).map (·.text)).getD ""
        let same := byBase.getD base []
        unless same.any (fun a => highEq a pe') do
          out := out.push pe'
          byBase := byBase.insert base (pe' :: same)
          -- enqueue the substituted parent for transitive ancestors
          match pe'.val with
          | .UserDefined pn => work := work.push (pn.text, [])
          | .Applied pb pargs =>
            match highBaseName? pb.val with
            | some pn => work := work.push (pn.text, pargs)
            | none => pure ()
          | _ => pure ()
  return out.toList

/-- The arguments a holder of type `holderTy` supplies for the parameters of the composite
    `declType` that declares a member, by parameter name.
    - OWN: `{D.params := holderArgs}`.
    - INHERITED: find `D<dArgs>` in `substitutedAncestors holder holderArgs` (remap-aware:
      `GHolder<A,B> extends Base<B,A>` → `Base<bool,int>`), then `{D.params := dArgs}`.
    `none` where the holder supplies no arguments for `D`: it is not a composite, or the arities
    differ (the legacy bare `new C`). -/
def TypeLattice.holderSubst? (ctx : TypeLattice) (declType : Identifier) (holderTy : HighTypeMd) :
    Option (Std.HashMap String HighTypeMd) :=
  -- Peel the holder to (base name, concrete args).
  let holder? : Option (String × List HighTypeMd) := match (ctx.unfold holderTy).val with
    | .UserDefined n => some (n.text, [])
    | .Applied base args => (highBaseName? base.val).map (fun n => (n.text, args))
    | _ => none
  holder?.bind fun (holderName, holderArgs) =>
    -- The concrete args the holder supplies *for the declaring composite* D.
    let declArgs? : Option (List HighTypeMd) :=
      if holderName == declType.text then some holderArgs
      else (ctx.substitutedAncestors holderName holderArgs).findSome? fun anc =>
        match anc.val with
        | .UserDefined n => if n.text == declType.text then some [] else none
        | .Applied base args =>
          match highBaseName? base.val with
          | some n => if n.text == declType.text then some args else none
          | none => none
        | _ => none
    match declArgs?, ctx.parentExprMap.get? declType.text with
    | some declArgs, some (declParams, _) =>
      if declParams.length == declArgs.length && !declParams.isEmpty then
        some ((declParams.zip declArgs).foldl (fun m (p, a) => m.insert p.text a) {})
      else none
    | _, _ => none

/-- A field's declared type `fldType` at a holder of type `holderTy` (`holderSubst?`). -/
def TypeLattice.fieldTypeAt (ctx : TypeLattice) (declType : Identifier)
    (fldType holderTy : HighTypeMd) : Option HighTypeMd :=
  (ctx.holderSubst? declType holderTy).map (substTypeVars · fldType)

/-- Match a SUBSTITUTED ancestor `anc` (from `substitutedAncestors`) against a target `sup`,
    wildcarding an inference variable or `.Unknown` on either side and recursing element-wise
    through applications/collections; every other leaf is exact `highEq`. Used at `isSubtype`'s
    `substitutedAncestors` sites instead of exact `highEq`.

    Motivating case: an instance method INHERITED (not redeclared) from a generic parent lifts to
    `Base$get<T>(self: Base<T>)`, checked against a `Sub<int>` receiver. `substitutedAncestors Sub
    [int]` yields concrete `Base<int>`, but the target is `Base<T>`, so exact `highEq` would
    mis-reject the sound upcast (`int` ≠ `T`). At the call the target is instantiated, `Base<?T>`,
    and the inference variable absorbs the concrete arg. (`anc` is not always concrete — a
    still-generic body can yield `Base<?T>` — so the wildcard fires on either side.)

    SOUND (no new admission): concrete-vs-concrete stays strict (`Base<int>` vs `Base<bool>` fails
    on the leaf), a declared type variable matches only itself, and the wildcard set (an inference
    variable or `Unknown`) is a subset of `isConsistent`'s. A local `partial def` (not a call to
    `isConsistent`) only because the latter is defined below `isSubtype`. -/
partial def ancestorMatchesTarget (anc sup : HighTypeMd) : Bool :=
  let wildcard (t : HighType) := match t with
    | .TVar r => isInferVar r
    | .Unknown => true
    | _ => false
  if wildcard anc.val || wildcard sup.val then true else
  match anc.val, sup.val with
  | .Applied ba aargs, .Applied bb bargs =>
    ancestorMatchesTarget ba bb && aargs.length == bargs.length &&
      (aargs.zip bargs).all (fun (x, y) => ancestorMatchesTarget x y)
  | .TMap ka va, .TMap kb vb => ancestorMatchesTarget ka kb && ancestorMatchesTarget va vb
  | .TSet ea, .TSet eb => ancestorMatchesTarget ea eb
  | .TArray ea, .TArray eb => ancestorMatchesTarget ea eb
  | _, _ => highEq anc sup

private def isSubtypeUnfolded (ctx : TypeLattice) (sub sup : HighTypeMd) : Bool :=
  let sub' := ctx.unfold sub
  let sup' := ctx.unfold sup
  match sub'.val, sup'.val with
  | .UserDefined subName, .UserDefined supName =>
    -- After unfolding, both sides are composites (or unresolved). A composite
    -- is a subtype of any type in its extending chain.
    (ctx.ancestors subName.text).contains supName.text || highEq sub' sup'
  -- GENERIC UPCAST (remap-aware, sound): `C<args> <: sup` iff some SUBSTITUTED ancestor of
  -- `C<args>` matches `sup`. `substitutedAncestors` applies the `extends` remap, so
  -- `P2<A,B> extends Pair<B,A>` gives `P2<int,bool>` the ancestor `Pair<bool,int>` (not
  -- `Pair<int,bool>`), and `Box<bool> extends Base<int>` has ancestor `Base<int>`. The match is
  -- `ancestorMatchesTarget` (wildcard-aware on an inference variable or `.Unknown`), NOT exact
  -- `highEq`, so a concrete substituted ancestor `Base<int>` also satisfies an instantiated target
  -- `Base<?T>` (the inherited-generic-method `self` case). Concrete args stay INVARIANT
  -- (`Base<int>` vs `Base<bool>` fails on the leaf), so wrong instantiations
  -- (`Box<int> <: Base<bool>`) still fail; a non-substituting check would be unsound.
  | .Applied subBase subArgs, _ =>
    (match highBaseName? subBase.val with
     | some subName => (ctx.substitutedAncestors subName.text subArgs).any (fun anc => ancestorMatchesTarget anc sup')
     | none => false)
    || highEq sub' sup'
  -- CONCRETE child of a GENERIC-INSTANTIATION parent (`IntBox extends Box<int>` ⊢
  -- `IntBox <: Box<int>`): same remap-aware check as the `.Applied` arm, with no args to
  -- substitute — `substitutedAncestors subName []` yields the `extends` expression verbatim
  -- (`Box<int>`), matched by `ancestorMatchesTarget` (so a `Box<T>` target is also satisfied). So
  -- `IntBox <: Box<bool>` (wrong inst) still fails on the leaf. No reflexive `highEq` fallback: a
  -- `.UserDefined` never matches an `.Applied`, so it'd be dead.
  | .UserDefined subName, .Applied _ _ =>
    (ctx.substitutedAncestors subName.text []).any (fun anc => ancestorMatchesTarget anc sup')
  | _, _ => highEq sub' sup'

/-- Pure subtyping `<:`. Walks the `extending` chain for `CompositeType`
    (via `TypeLattice.ancestors`), unfolds `TypeAlias` to its target, and
    unwraps `ConstrainedType` to its base (both via `TypeLattice.unfold`),
    then falls back to structural equality via `highEq`.

    Used together with `isConsistent` to form `isConsistentSubtype`, which
    is what the bidirectional checker invokes at every check-mode boundary
    (rule `[⇐] Sub`). -/
def isSubtype (ctx : TypeLattice) (sub sup : HighTypeMd) : Bool :=
  match _a: sub.val, _b: sup.val with
  | .Applied subBase subArgs, .Applied supBase supArgs =>
    (match highBaseName? subBase.val, highBaseName? supBase.val with
     | some subName, some supName =>
       (match ctx.datatypeVariance.get? subName.text with
        | some variance =>
          subName.text == supName.text && subArgs.length == supArgs.length &&
            variance.length == subArgs.length &&
            (subArgs.zip (supArgs.zip variance)).attach.all
              (fun ⟨(x, y, cov), _⟩ => if cov then isSubtype ctx x y else highEq x y)
        | none => false)
     | _, _ => false) || isSubtypeUnfolded ctx sub sup
  | _, _ => isSubtypeUnfolded ctx sub sup
  termination_by (SizeOf.sizeOf sub)
  decreasing_by
    all_goals (try (rename_i h _; have := (List.of_mem_zip h).1))
    all_goals ast_recursion_decreasing

/-- The least common ancestor (join) of a list of TYPES: the unique most-specific type
    that every element is a subtype of. The type-level counterpart of the name-keyed
    `TypeLattice.commonAncestor`, and defined here because it is stated in terms of
    `isSubtype`.

    Both exist because a NAME cannot express type arguments. `commonAncestor` keys on
    the `extending` graph's node names, so `Box<int>` and `Box<bool>` both key as `Box`
    and join there — erasing the very arguments that make them incompatible — and the
    join of `IntBox extends Box<int>` with `Box<int>` can only come back as the
    argument-less head `Box`. Stated over types instead, the arguments survive: the walk
    goes through `substitutedAncestors`, which applies the `extends` type-argument remap
    (`P2<A,B> extends Pair<B,A>` gives `P2<int,bool>` the supertype `Pair<bool,int>`), so
    an inherited instantiation is reported as the instantiation it actually is.

    Same shape as the name-level version. The candidates are the REFLEXIVE ancestors of
    the FIRST element — the element itself, plus its `substitutedAncestors` (which
    deliberately excludes the starting type, so it is prepended here) — narrowed to those
    every element is a subtype of; the join is the most specific survivor. A primitive,
    set, map or type variable names no node in the `extending` graph, so its only
    candidate is itself; since `isSubtype` bottoms out in `highEq`, such a set joins
    exactly when every member *is* that one type, with no separate case.

    Returns `none` when there is no common ancestor, and when the join is AMBIGUOUS: two
    equally-specific incomparable common ancestors (possible under multiple inheritance,
    `extends A, B`) each fail to dominate the other, so no survivor dominates all. Unlike
    `mostSpecific`'s `find?`, the winner is required to be UNIQUE rather than merely
    first: with the candidates deduplicated by `highEq` (the same equality
    `substitutedAncestors` dedups by), a second dominator means two structurally distinct
    types are mutually subtypes, which needs an `extending` cycle (rejected by resolution),
    and picking whichever came first would be silently order-dependent.

    A singleton list joins to itself (a type is its own most-specific ancestor). -/
def TypeLattice.commonAncestorType (ctx : TypeLattice) (tys : List HighTypeMd)
    : Option HighTypeMd :=
  match tys with
  | [] => none
  | first :: _ =>
    -- Only a composite -- bare (`Box`) or applied (`Box<int>`) -- has an ancestry to
    -- walk; `highBaseName?` peels the head off either spelling.
    let ancestry : List HighTypeMd :=
      match (ctx.unfold first).val with
      | .UserDefined r => ctx.substitutedAncestors r.text []
      | .Applied base args =>
        match highBaseName? base.val with
        | some n => ctx.substitutedAncestors n.text args
        | none => []
      | _ => []
    let candidates : List HighTypeMd :=
      (first :: ancestry).foldl (fun acc c => if acc.any (highEq c) then acc else acc ++ [c]) []
    let common := candidates.filter fun a => tys.all fun t => isSubtype ctx t a
    match common.filter (fun a => common.all fun b => isSubtype ctx a b) with
    | [winner] => some winner
    | _ => none

/-- Whether some composite descends from both `a` and `b`, so a value of one type may
    at runtime also be the other even when neither is a subtype of the other (multiple
    inheritance, `composite D extends A, B`). Keyed on the types' base names, so it
    over-approximates for generic instantiations; a type without a base name (a
    primitive, set, map) has no descendants and yields `false`. -/
def TypeLattice.haveCommonDescendant (ctx : TypeLattice) (a b : HighTypeMd) : Bool :=
  match highBaseName? (ctx.unfold a).val, highBaseName? (ctx.unfold b).val with
  | some an, some bn =>
    ctx.parentExprMap.toList.any fun (name, _) =>
      let anc := ctx.ancestors name
      anc.contains an.text && anc.contains bn.text
  | _, _ => false

/- ### Variance policy (covers `isSubtype` and `isConsistent`)
   `isConsistent` RECURSES element-wise (with `isConsistent`, not `highEq`) through
   `TSet`, `TMap`, `Applied`, and `MultiValuedExpr`, so an `Unknown`/inference-variable wildcard
   DOES penetrate under these constructors: `TSet Unknown ~ TSet TInt` is TRUE (the inner
   `Unknown ~ TInt` hits the wildcard). The recursion keeps two CONCRETE instantiations
   INVARIANT, though — `TSet TInt ~ TSet TBool` is FALSE (`int`/`bool` on the element leaf) —
   so this is gradual-wildcard penetration, not covariance; `TSet`/`TMap` stay sound as
   mutable collections. (`Intersection` still bottoms out in `highEq`.)

   `MultiValuedExpr` and `Applied` recurse element-wise as above:
   - `MultiValuedExpr` is a transient tuple of independent procedure-output
     values matched against multi-assignment targets, so per-element consistency
     (letting an `Unknown` output flow into one slot) is correct, not unsound.
     `coerce` additionally admits a SUBTYPE per position: destructured at the
     assignment rather than stored, the tuple has no aliasing for invariance to
     protect. That covariance is `coerce`-only; a tuple reaching `isConsistent` or
     `isSubtype` stays invariant.
   - `Applied` (generics) recurses element-wise in `isConsistent` so a concrete
     `Box<int>` argument can satisfy a `Box<?T>` parameter at its call (the inner
     `int`/`?T` pairing reaches the inference-variable wildcard). The args stay INVARIANT
     between two CONCRETE instantiations — `Box<int> ~ Box<bool>` still FAILS on
     `int`/`bool`, so this is not covariance, just wildcard-penetration.
     For SUBTYPING, `isSubtype` additionally relates `C<args> <: P<pargs>` via
     `substitutedAncestors` (the `extends` chain with the type-arg remap applied);
     args there are likewise invariant (compared against the already-substituted
     ancestor). The one exception is a DATATYPE application `D<A> <: D<B>` (same head, same
     arity, `ctx.datatypeVariance`), where a parameter relates covariantly by `isSubtype` only
     if it occurs in every constructor field solely at immutable positions (`occursOnlyCovariantly`:
     bare, a set element, a map value). Datatype values are immutable and `HighType` has no
     procedure or function type, so no such position is contravariant. A parameter under a
     composite or any other applied type (`Box<T>`, whose field is mutable) stays invariant,
     since the composite reference is shared and writable. Other per-constructor parametric
     variance remains deferred.

   `Intersection` is NOT a variance question: `A & B` has lattice structure
   (`A & B <: A`, `A & B <: B`, etc.) that is not modeled, and the current
   `highEq` arm zips element-wise IN DECLARATION ORDER, so `A & B ≠ B & A` even
   though intersection is conceptually unordered. Known limitation, to fix with
   bespoke subtyping rules when intersections become live. -/
/-- Consistency `~` (Siek–Taha): the symmetric gradual relation. `Unknown`
    is the dynamic type and is consistent with everything; otherwise
    structural equality after unfolding aliases / constrained types.

    `MultiValuedExpr` is checked element-wise so the same equivalence
    propagates through procedure-output tuples.

    Used directly by `[⇒] Op-Eq`, where the operand types must be mutually
    consistent (no subtype direction is privileged), and as one half of
    `isConsistentSubtype`. -/
def isConsistent (ctx : TypeLattice) (a b : HighTypeMd) : Bool :=
  -- `MultiValuedExpr` is checked element-wise *before* unfolding so elements
  -- remain demonstrable subterms of `a`/`b`. `unfold` is `partial`, and is in
  -- any case the identity on `MultiValuedExpr`, so this loses no precision.
  match _a: a.val, _b: b.val with
  | .MultiValuedExpr ts1, .MultiValuedExpr ts2 =>
    ts1.length == ts2.length &&
      (ts1.attach.zip ts2).all (fun (t1, t2) => isConsistent ctx t1.1 t2)
  -- A generic application `C<τ…>` is checked element-wise *before* unfolding (like
  -- `MultiValuedExpr`), so the args remain demonstrable subterms for termination and
  -- `unfold` (identity on a generic-COMPOSITE `.Applied` — composites aren't in `unfoldMap`;
  -- only alias applications unfold) loses no precision here. This is what lets a concrete
  -- `Box<int>` argument satisfy a call's `Box<?T>` parameter: the bases match by consistency
  -- and the inner `int`/`?T` pairing hits the inference-variable wildcard below. Without this
  -- arm `.Applied` falls to the invariant structural `highEq`, where `int` vs `?T` is false,
  -- since the wildcard only fires at the TOP of a type. (The recursion keeps full strictness
  -- between two CONCRETE instantiations: `Box<int>` vs `Box<bool>` still fails on the inner
  -- `int`/`bool`.)
  | .Applied base1 args1, .Applied base2 args2 =>
    args1.length == args2.length && isConsistent ctx base1 base2 &&
      (args1.attach.zip args2).all (fun (t1, t2) => isConsistent ctx t1.1 t2)
  -- Collection types recurse element-wise *before* unfolding, for the same reason as
  -- `.Applied`: so the wildcard reaches a nested inference variable (a `TotalMap ?K ?V` parameter
  -- satisfied by a concrete `TotalMap int bool` argument). Recursion only — concrete-vs-concrete
  -- stays strict (`TotalMap int bool` vs `TotalMap int int` fails on the value leaf). `.TSet` mirrors
  -- `.TMap` for symmetry with the other type traversals (`highEq`, `substTypeVars`), though
  -- `Set` has no surface-Laurel production today, so only the `.TMap` arm is exercised.
  | .TMap k1 v1, .TMap k2 v2 => isConsistent ctx k1 k2 && isConsistent ctx v1 v2
  | .TSet e1, .TSet e2 => isConsistent ctx e1 e2
  | .TArray e1, .TArray e2 => isConsistent ctx e1 e2
  -- A BARE composite name and its INSTANTIATION are consistent when the base names
  -- match: `Box ~ Box<int>`. This is the legacy `new C` correlation form — `var b:
  -- Box<int> := new Box` synthesizes the allocation as `.UserDefined "Box"` (no args;
  -- the monomorphizer recovers `int` from the declared `Box<int>` type), so the
  -- assignment check sees `.UserDefined Box` vs `.Applied Box [int]`. All instantiations
  -- of a generic composite erase to the SAME Core `Composite` type, so distinguishing
  -- them by arity here would reject sound legacy programs ("expected 'Box', got 'Box'").
  -- Base names are compared AFTER unfolding aliases (`ctx.unfold` turns a generic-alias
  -- application `Foo<int>` into its target `Opt<int>`, and a bare alias into its base), so
  -- a var typed via a generic alias of a datatype (`type Foo<T> = Opt<T>`; `var o: Foo<int>
  -- := Som(5)`, where the constructor `Som` synthesizes the bare `Opt`) matches. Unfolding
  -- cannot widen this beyond same-base-name: distinct targets still differ.
  | .UserDefined _, .Applied _ _ | .Applied _ _, .UserDefined _ =>
    match highBaseName? (ctx.unfold a).val, highBaseName? (ctx.unfold b).val with
    | some na, some nb => na.text == nb.text
    | _, _ => false
  | _, _ =>
    let a' := ctx.unfold a
    let b' := ctx.unfold b
    -- An INFERENCE VARIABLE is consistent with everything, like `Unknown`: resolution solves it
    -- from this evidence and checks again. A declared type variable is not: inside `w<U>`, `U` is
    -- one fixed type and matches only itself.
    let isGradual (t : HighType) := match t with
      | .Unknown => true
      | .TVar r => isInferVar r
      | _ => false
    if isGradual a'.val || isGradual b'.val then true
    else highEq a' b'
  termination_by (SizeOf.sizeOf a)
  decreasing_by
    all_goals (cases a; cases b; try term_by_mem)
    all_goals (first | (cases base1; term_by_mem) | (cases t1; term_by_mem))

/-- Test whether a type is gradual (consistent with everything): `Unknown`. Mirrors the
    `isGradual` local inside `isConsistent` (minus `.TVar`) — that local sees only unfolded
    values, so this unfolds too, and an alias of `Unknown` answers the way `Unknown` does. -/
def TypeLattice.isGradualTop (ctx : TypeLattice) (t : HighTypeMd) : Bool :=
  match (ctx.unfold t).val with
  | .Unknown => true
  -- An inference variable teaches nothing about a type argument either, until it is solved.
  | .TVar r => isInferVar r
  | _ => false

/-- Would `unfold` expand either side's head? These are the two shapes it expands, so a head it
    leaves alone cannot grow the type. -/
private def TypeLattice.headIsAlias (ctx : TypeLattice) (a b : HighTypeMd) : Bool :=
  [a, b].any fun t =>
    match t.val with
    | .UserDefined n => ctx.unfoldMap.contains n.text
    | .Applied ⟨.UserDefined n, _⟩ _ => ctx.unfoldMap.contains n.text
    | _ => false

/-- Gradual PRECISION `a ⊑ b`: is `a` at least as precise as `b`? Standard Siek–Taha precision, and
    a PARTIAL order — `TotalMap int Unknown` and `TotalMap Unknown int` refine each other in neither
    direction.

    `.TSet` has no arm, unlike `isConsistent`: nothing constructs one — not the grammar, where
    `Set<int>` is the prelude `opaque Set<T>`, and not a frontend — so it falls to `highEq` with the
    rest.

    Which arms exist is decided by `isConsistent`, since only mutually CONSISTENT candidates ever
    tie. The ranking is deliberately STRICTER: heads unfold at every step — `isConsistent` matches
    its structural arms first — because a candidate bound from a NESTED position keeps the alias the
    program wrote and has to rank the way its target does, or `BI` (`type BI = Box<int>`) loses to a
    gradual `Box<Unknown>`. What that leaves unranked is a tie `isConsistent` allows by base name ALONE
    (`BI` against `Box<bool>`), which the caller's first-wins fallback still decides.

    `budget` is what makes unfolding at every step terminate, since nothing rejects
    `type A = Box<A>`: only a step that expands a head alias spends it, and `unfold` already follows
    a chain to its end, so one step per level is all an acyclic alias graph can need. Starting at the
    number of aliases therefore never runs out on a program whose aliases terminate, and a cyclic one
    stops with the pair unranked rather than looping.

    `.TVar` is deliberately not gradual here, unlike in `isConsistent`: a candidate in the
    caller's own type variables is the call's instantiation, not a wildcard. -/
private def TypeLattice.atLeastAsPrecise (ctx : TypeLattice) (a b : HighTypeMd)
    (budget : Nat := ctx.unfoldMap.size) : Bool :=
  match budget, ctx.headIsAlias a b with
  | n+1, true => ctx.atLeastAsPrecise (ctx.unfold a) (ctx.unfold b) n
  | n, _ =>
    if ctx.isGradualTop b then true
    else if ctx.isGradualTop a then false
    else match _a: a.val, _b: b.val with
      | .MultiValuedExpr ta, .MultiValuedExpr tb =>
        ta.length == tb.length &&
          (ta.attach.zip tb).all (fun (⟨x, _⟩, y) => ctx.atLeastAsPrecise x y n)
      | .Applied ba aa, .Applied bb ab =>
        aa.length == ab.length && ctx.atLeastAsPrecise ba bb n &&
          (aa.attach.zip ab).all (fun (⟨x, _⟩, y) => ctx.atLeastAsPrecise x y n)
      | .TMap ka va, .TMap kb vb =>
        ctx.atLeastAsPrecise ka kb n && ctx.atLeastAsPrecise va vb n
      -- A bare composite name and its INSTANTIATION are consistent — `isConsistent`'s legacy
      -- `new C` arm relates `Box` and `Box<int>` by base name — so the two can dominate each other
      -- and precision has to rank them. Without this arm they are incomparable and
      -- `var b: Box<int> := new Box` reintroduces the order dependence this selection removes.
      | .Applied _ _, .UserDefined _ =>
        match highBaseName? (ctx.unfold a).val, highBaseName? (ctx.unfold b).val with
        | some na, some nb => na.text == nb.text
        | _, _ => false
      | .UserDefined _, .Applied _ _ => false
      | _, _ => highEq (ctx.unfold a) (ctx.unfold b)
  termination_by (budget, sizeOf a)
  decreasing_by
    all_goals (first | (apply Prod.Lex.left; omega)
                     | (apply Prod.Lex.right; ast_recursion_decreasing))

def ImplicitCast.instantiate (ctx : TypeLattice) (c : ImplicitCast) (sub sup : HighTypeMd)
    (exact : Bool := false) : Option (List HighTypeMd) :=
  let fits (a b : HighTypeMd) : Bool :=
    !(a.val matches .MultiValuedExpr _) && (isConsistent ctx a b || isSubtype ctx a b)
  let sub' := ctx.unfold sub
  let sup' := ctx.unfold sup
  let bind (first : HighTypeMd × HighTypeMd) (second : HighTypeMd × HighTypeMd) :
      Option (Std.HashMap String HighType) := do
    let b1 ← matchTypeArg first.1.val first.2.val {}
    let b2 := (matchTypeArg second.1.val second.2.val {}).getD {}
    pure (b2.fold (fun acc k v => match acc.get? k with
      | some (.TVar r) => if isInferVar r then acc.insert k v else acc
      | some _ => acc
      | none => acc.insert k v) b1)
  let attempt (b : Std.HashMap String HighType) : Option (List HighTypeMd) := do
    let args ← c.typeParams.mapM fun p => b[p]?
    let subst : Std.HashMap String HighTypeMd :=
      (c.typeParams.zip args).foldl (fun acc (p, t) => acc.insert p { val := t, source := sup.source }) {}
    let input := substTypeVars subst c.input
    let output := substTypeVars subst c.output
    if (if exact then highEq sub' input && highEq output sup' else fits sub' input && fits output sup')
    then pure (args.map fun t => { val := t, source := sup.source })
    else none
  ((bind (c.output, sup') (c.input, sub')).bind attempt).or
    ((bind (c.input, sub') (c.output, sup')).bind attempt)

def TypeLattice.implicitCastMatches (ctx : TypeLattice) (sub sup : HighTypeMd) (exact : Bool := false) :
    List (String × List HighTypeMd) :=
  if sub.val matches .Unknown || sup.val matches .Unknown then []
  else ctx.implicitCasts.filterMap fun c => (c.instantiate ctx sub sup exact).map (c.name, ·)

def TypeLattice.findImplicitCast (ctx : TypeLattice) (sub sup : HighTypeMd) (exact : Bool := false) :
    Option Coercion :=
  match ctx.implicitCastMatches sub sup exact with
  | [(name, args)] => some (.implicitCast name args)
  | _ => none

def TypeLattice.ambiguousImplicitCast? (ctx : TypeLattice) (sub sup : HighTypeMd) : Option (List String) :=
  let exact := ctx.implicitCastMatches sub sup (exact := true)
  let loose := ctx.implicitCastMatches sub sup
  if exact.length > 1 then some (exact.map (·.1))
  else if exact.isEmpty && loose.length > 1 then some (loose.map (·.1))
  else none

def ImplicitCast.bindFrom (c : ImplicitCast) (declared actual : HighTypeMd) (source : FileRange) :
    Option (List HighTypeMd × Std.HashMap String HighTypeMd) := do
  let b ← matchTypeArg declared.val actual.val {}
  let args ← c.typeParams.mapM fun p => b[p]?
  let argsMd := args.map fun t => ({ val := t, source := source } : HighTypeMd)
  pure (argsMd, (c.typeParams.zip argsMd).foldl (fun acc (p, t) => acc.insert p t) {})

def TypeLattice.implicitCastsFrom (ctx : TypeLattice) (sub : HighTypeMd) :
    List (String × List HighTypeMd × HighTypeMd) :=
  let sub' := ctx.unfold sub
  if sub'.val matches .Unknown || sub'.val matches .TVar _ then [] else
  ctx.implicitCasts.filterMap fun c => do
    let (args, subst) ← c.bindFrom c.input sub' sub.source
    let input := substTypeVars subst c.input
    if isConsistent ctx sub' input || isSubtype ctx sub' input then
      pure (c.name, args, substTypeVars subst c.output)
    else none

def TypeLattice.frameCastFrom (ctx : TypeLattice) (sub : HighTypeMd) :
    Option (String × List HighTypeMd) :=
  (({ ctx with implicitCasts := ctx.frameCasts } : TypeLattice).implicitCastsFrom sub).head?.map
    fun (n, args, _) => (n, args)

def TypeLattice.isTotalImplicitCast (ctx : TypeLattice) (name : String) : Bool :=
  ctx.implicitCasts.any fun c => c.name == name && c.total

def TypeLattice.implicitCastSourceInto (ctx : TypeLattice) (head : String) (sup : HighTypeMd) :
    Option HighTypeMd :=
  let sup' := ctx.unfold sup
  if sup'.val matches .Unknown || sup'.val matches .TVar _ then none else
  ctx.implicitCasts.findSome? fun c => do
    let (_, subst) ← c.bindFrom c.output sup' sup.source
    let input := substTypeVars subst c.input
    let output := substTypeVars subst c.output
    let isHead := match highBaseName? input.val with
      | some id => id.text == head
      | none => false
    if isHead && (isConsistent ctx output sup' || isSubtype ctx output sup') then pure input
    else none

/-- PROOF-RELEVANT consistent subtyping: the ONE subtyping judgment. Returns the
    abstract `Coercion` verdict witnessing `sub ≤ sup`, or `none` when unrelated.
    `isConsistentSubtype` is its `.isSome`.

    That decision follows `isConsistent ∨ isSubtype` arm for arm, with three exceptions. A
    proc-output tuple admits a SUBTYPE at each position where those two admit only a
    consistent one. Numeric widening (int → real/float64) is an exception only once a
    frontend installs `realizeCoercion` to insert the conversion: native Laurel installs
    none and rejects int in a real slot as before. A check-mode site that rebuilds the term
    can obtain the witness and realize it. GENERIC: the verdict names the KIND of coercion
    (upcast/widen/refl), never a runtime function; the frontend's
    `realizeCoercion` turns it into a concrete term.

    Case-for-case:
    - `MultiValuedExpr` (proc-output tuples): per position, covariantly; `refl`.
    - equal after unfold → `refl`.
    - either side a bare wildcard (`Unknown`) → `refl` (gradual, no runtime op).
    - `int` into `real`/`float64` → `widen`, but only with `realizeCoercion` installed.
    - both `UserDefined` with `sub`'s ancestors ∋ `sup` → `upcast` (nominal).
    - otherwise, an `implicit` procedure whose input `sub` fits and whose output fits `sup`
      → `implicitCast`. This is the third exception to the arm-for-arm agreement. It is tried
      only after every other relation fails, so a value that fits a slot as it is is never
      cast, unless the cast's instantiated input and output are exactly `sub` and `sup`
      (which differ): that cast is tried first, before the gradual `.TVar` wildcard. -/
def coerce (ctx : TypeLattice) (sub sup : HighTypeMd) : Option Coercion :=
  (if highEq (ctx.unfold sub) (ctx.unfold sup) then none
   else ctx.findImplicitCast sub sup (exact := true)).or
    ((coerceNative ctx sub sup).or (ctx.findImplicitCast sub sup))
where
  coerceNative (ctx : TypeLattice) (sub sup : HighTypeMd) : Option Coercion :=
  match sub.val, sup.val with
  | .MultiValuedExpr ts1, .MultiValuedExpr ts2 =>
    -- Per-position verdicts are DISCARDED: carrying one would need a tuple `Coercion` constructor,
    -- which does not exist. What `isSubtype` adds is representation-preserving (nominal `upcast`,
    -- generic ancestor match), so discarding it costs nothing. Recursing into `coerce` instead
    -- would admit the realizer-gated `int`→`real` and lose the `int_to_real` the `.TInt, .TReal`
    -- arms below insert.
    if ts1.length == ts2.length &&
       (ts1.zip ts2).all (fun (t1, t2) => isConsistent ctx t1 t2 || isSubtype ctx t1 t2)
    then some .refl else none
  | _, _ =>
    let sub' := ctx.unfold sub
    let sup' := ctx.unfold sup
    -- `Unknown` is the only wildcard: a synth gap / hole / unresolved accessor with no
    -- runtime form, so a coercion against it is `refl` (it flows freely, no runtime op).
    let isWildcard (t : HighType) : Bool := match t with | .Unknown => true | _ => false
    if isWildcard sub'.val || isWildcard sup'.val then some .refl
    else if highEq sub' sup' then some .refl
    else match sub'.val, sup'.val with
      -- Numeric widening: an `int` flows into a `real`/`float64` slot (e.g. `total: float = 0`).
      -- Legitimate in Python (int <: float); realized by `int_to_real`.
      -- Option A (Heimdall blocking finding): only produce a widen verdict when a realizer is
      -- available to actually insert the int_to_real conversion. Native Laurel supplies
      -- realizeCoercion = none, so it still rejects int in a real slot (behavior-neutral); a
      -- widen verdict nobody can realize is exactly `none`.
      | .TInt, .TReal => if ctx.realizeCoercion.isSome then some (.widen .TReal) else none
      | .TInt, .TFloat64 => if ctx.realizeCoercion.isSome then some (.widen .TFloat64) else none
      | .UserDefined subName, .UserDefined supName =>
        if (ctx.ancestors subName.text).contains supName.text then some .upcast else none
      -- Generic polymorphism (poly feature): the element-wise / substituted-ancestor
      -- relations live in `isConsistent`/`isSubtype` (a concrete `Box<int>` satisfying a
      -- `Box<?T>` param via the nested inference-variable wildcard; a bare-composite wildcard;
      -- `C<args> <: P<pargs>` via `substitutedAncestors`). None of these carry a runtime
      -- coercion — generic composites monomorphize and type variables erase before Core —
      -- so the witness is `refl`. This keeps `isConsistentSubtype := coerce.isSome` equal to
      -- `isConsistent ∨ isSubtype` (the stated invariant) across the poly extensions.
      -- Wildcards cannot reach the arms above: they are consumed by the `isWildcard` guard on
      -- the SAME unfolded values this branch tests, so isGradualTop is always false by here.
      | _, _ =>
        if isConsistent ctx sub' sup' || isSubtype ctx sub' sup' then some .refl else none

/-- Consistent subtyping: `∃ R. sub ~ R ∧ R <: sup`. DERIVED from the
    proof-relevant `coerce` so the yes/no answer and the inserted coercion can
    never disagree (ONE judgment). Used by rule `[⇐] Sub` and every bespoke check
    rule. That single choice is what makes the system *gradual*: an expression of
    type `Unknown` (a hole, an unresolved name, a `Hole _ none`) flows freely into
    any typed slot, and any expression flows freely into a slot of type `Unknown`.

    Generic polymorphism flows through `coerce`'s final fallback, which delegates
    to `isConsistent`/`isSubtype` (element-wise generic args, inference-variable wildcard,
    `substitutedAncestors`) — so a concrete `Box<int>` satisfies a `Box<?T>` slot and
    `C<args> <: P<pargs>` holds, all as a `refl` witness. -/
def isConsistentSubtype (ctx : TypeLattice) (sub sup : HighTypeMd) : Bool :=
  (coerce ctx sub sup).isSome

/-- Whether some non-generic composite is a subtype of both `a` and `b`, neither of which
    mentions a type variable. Monomorphization drops a generic composite that is never
    instantiated and may instantiate a `Box<T>` at a `T` the descendant does not extend,
    and re-resolution would then reject what this accepted. -/
def TypeLattice.shareDescendant (ctx : TypeLattice) (a b : HighTypeMd) : Bool :=
  !mentionsTVar a.val && !mentionsTVar b.val &&
    ctx.parentExprMap.toList.any fun (name, (params, _)) =>
      let d : HighTypeMd := { val := .UserDefined name, source := .unknown }
      params.isEmpty && isSubtype ctx d a && isSubtype ctx d b

/-- Whether a value of type `a` may also be a `b`: one is a (consistent) subtype of the
    other, or they `shareDescendant`. A gradual (`Unknown`) type is related to
    everything. -/
def TypeLattice.mayBeBoth (ctx : TypeLattice) (a b : HighTypeMd) : Bool :=
  isConsistentSubtype ctx a b || isConsistentSubtype ctx b a || ctx.shareDescendant a b

/-- Whether `ty` is unrelated to a `catch` binding's type `bindTy`: neither is a
    (consistent) subtype of the other and no composite descends from both, so the
    caught exception can never be a `ty`. A gradual (`Unknown`) binding type is
    related to everything. Unlike `mayBeBoth`, it also counts generic descendants and
    ignores type arguments: it over-approximates, so a test that may hold is never folded
    to `false`. -/
def TypeLattice.unrelatedToCatchBinding (ctx : TypeLattice) (bindTy ty : HighTypeMd) : Bool :=
  !isConsistentSubtype ctx bindTy ty && !isConsistentSubtype ctx ty bindTy
    && !ctx.haveCommonDescendant bindTy ty

/-- The substituted-ancestor instantiations of `actual` that reach `declared`'s head, for when the
    actual's head is a DESCENDANT of the declared one. An INHERITED generic method is lifted to
    `GBase$get(self: GBase<T>)` and called on a `GDerived` (where `GDerived extends GBase<int>`), so
    a purely structural `matchTypeArg` compares `GBase<T>` against `GDerived` and gets nothing.
    `substitutedAncestors` remaps `GDerived` up to `GBase<int>`, which matches head-to-head.

    Empty when the heads already agree, when either side has no head, or when no ancestor reaches
    the declared head; the caller then uses `actual` unchanged. -/
def ancestorLiftCandidates (ctx : TypeLattice) (declared actual : HighType) : List HighTypeMd :=
  match highBaseName? declared, highBaseName? actual with
  | some dHead, some aHead =>
    if dHead.text == aHead.text then []
    else
      let aArgs : List HighTypeMd := match actual with
        | .Applied _ args => args
        | _ => []
      (ctx.substitutedAncestors aHead.text aArgs).filter
        (fun anc => (highBaseName? anc.val).any (·.text == dHead.text))
  | _, _ => []

/-- The ancestor instantiation a call site may SUBSTITUTE THROUGH, complete with its type
    arguments, or `none` to leave the actual as it is.

    `none` also for an ambiguous diamond — two distinct instantiations of the declared head, as
    when `D` extends both `Base<int>` and `Base<bool>`. Binding off an arbitrary witness would
    make the call report a type argument the program never fixed, so nothing is bound and the case
    is left to `MonomorphizeComposites.settleCallNode`, which rejects it with a diagnostic naming
    both instantiations and the disambiguating upcast.

    Distinctness is `highEq`, the equality `substitutedAncestors` already dedups with, so a
    redundant `extends` edge re-deriving one instantiation is not an ambiguity. -/
def callSiteAncestorLift? (ctx : TypeLattice) (declared actual : HighType) : Option HighTypeMd :=
  match ancestorLiftCandidates ctx declared actual with
  | [] => none
  | hit :: rest => if rest.all (highEq · hit) then some hit else none

/-- Whether `actual` reaches `declared`'s head through more than one instantiation: an ambiguous
    diamond, where `callSiteAncestorLift?` binds nothing. -/
def callSiteLiftAmbiguous (ctx : TypeLattice) (declared actual : HighType) : Bool :=
  match ancestorLiftCandidates ctx declared actual with
  | [] => false
  | hit :: rest => !rest.all (highEq · hit)

/-- Call-site type-argument inference: the substitution a call makes for its callee's type
    parameters, derived by matching each DECLARED parameter type against the ACTUAL argument
    type. `select<K,V>(map: TotalMap K V, key: K)` applied to a `TotalMap int bool` and an `int` yields
    `{K ↦ int, V ↦ bool}`, so the declared return `V` can be reported as `bool` rather than as
    the callee's own `V`, which means nothing at the call.

    Deliberately BEST-EFFORT: a parameter that fails to match contributes nothing instead of
    abandoning the whole call, and a type parameter that no argument determines
    (`mapConst<K,V>(value: V)` never fixes `K`) is left unbound, and the call's inference variable
    stands for it until something solves it.

    Best-effort HERE does not mean the call site gets away with it. This function answers only
    "what do the ARGUMENTS say"; the call's own inference solves its inference variables from the
    expected type too, and reports a type parameter that is still open when its statement ends.

    Each parameter matches under its OWN accumulator and the results are merged here, so a
    type variable occurring in two parameters (`$eq<T>(x: T, y: T)`) is reconciled by
    CONSISTENCY rather than by `matchTypeArg`'s strict `highEq`. That distinction matters: a
    hole or unresolved operand synthesizes `Unknown`, which must still be comparable against a
    concrete operand, whereas `highEq` would call that a conflict.
    Genuine disagreements are returned in the second component for the caller to report, and
    the first binding is kept so one bad slot cannot poison the others.

    A binding is kept only when every type variable it mentions means something at the call: one
    the call site declares (`tvarInScope`: inside `outer<T>`, `inner(b)` at `b : Box<T>` is
    instantiated at `outer`'s `T`), or an inference variable.

    Actuals are `unfold`ed first so an alias-typed argument (`type IM = TotalMap int bool`) matches
    a `TotalMap K V` parameter — `matchTypeArg` is purely structural and would otherwise compare
    `.UserDefined IM` against `.TMap` and fail.

    A DESCENDANT actual is lifted to the declared head's instantiation via the shared
    `callSiteAncestorLift?`: matching `Base<T>` structurally against an `IntBox` (where
    `IntBox extends Base<int>`) would bind nothing, and `T` would be reported undetermined. -/
def callSiteCandidates (ctx : TypeLattice) (tvarInScope : Identifier → Bool)
    (params actuals : List HighTypeMd) : List (String × HighTypeMd) :=
    (params.zip actuals).flatMap fun (p, a) =>
      -- BOTH sides unfolded. `matchTypeArg` is purely structural, so an alias-declared parameter
      -- (`m: Map<K,V>`) never matches an unfolded actual (`TotalMap int ($MapEntry bool)`) and
      -- would bind nothing — leaving the reported result type full of type variables even though
      -- the call is perfectly determined.
      let d := (ctx.unfold p).val
      let a' := (ctx.unfold a).val
      let lifted := match callSiteAncestorLift? ctx d a' with
        | some anc => anc.val
        | none => a'
      match matchTypeArg d lifted {} with
      | none => []
      | some bindings =>
        bindings.toList.filterMap fun (name, ty) =>
          if (tvarIdents ty).all (fun r => isInferVar r || tvarInScope r) then
            some (name, ({ val := ty, source := a.source } : HighTypeMd))
          else none

/-- `o` reaches `cand` through a total implicit cast (`C` reaching `NullableRef<C>`). -/
def reachesByTotalCast (ctx : TypeLattice) (o cand : HighTypeMd) : Bool :=
  match coerce ctx o cand with
  | some (.implicitCast proc _) => ctx.isTotalImplicitCast proc
  | _ => false

/-- One type parameter's candidates as `callSiteCombine` weighs them, kept as they arrive
    (`CandidatePool.add`): each pool without repeats, and its dominators, in pool order.

    A candidate that is gradual at the TOP teaches nothing, so it is set aside unless it is all
    there is: `<?> == 1` binds `T ↦ int` rather than stalling at `Unknown`. It also dominates
    every sibling, so keeping it would hide a disagreement between two concrete ones. A type
    gradual only BELOW the top (`Box<Unknown>`) stays in the pool, because its head can still
    conflict with a sibling of another shape (`Pair<int,int>`); the ranking in `winner?` is what
    deprioritizes it. Equal candidates decide alike, so only the first of each is kept. -/
structure CandidatePool where
  concrete : List HighTypeMd := []
  concreteDominators : List HighTypeMd := []
  gradual : List HighTypeMd := []
  gradualDominators : List HighTypeMd := []

/-- `cp` with candidate `t`.

    The binding is the candidate every other candidate satisfies, by consistency or by
    subtyping. `isConsistent` alone relates two distinct composites only when they are the
    same type, so a subtype argument would otherwise conflict with its own supertype: this is
    what lets `update<K,V>(map: TotalMap K V, key: K, value: V)` take a `TotalMap int Animal` and a
    `Dog`, binding `V ↦ Animal`. A total implicit cast (`C` reaching `NullableRef<C>`) satisfies
    a candidate too.

    Decided over the WHOLE candidate set rather than by folding pairwise, which would make the
    verdict depend on argument order once a variable occurs three or more times: widening the
    accumulated binding to a supertype would then absorb a later sibling that the original
    binding would have rejected. `both3<T>` at a `Dog`, an `Animal` and a `Cat` resolves in
    every order — `Animal` dominates both siblings — and a `Dog` with a `Cat` alone conflicts
    in every order, since neither is a supertype of the other and their common ancestor is not
    among the candidates. Reconciling to a common ancestor is deliberately NOT done: passing a
    `Dog` where a `Cat` is also expected is far more often a mistake than an intent.

    The dominators are kept as candidates arrive: an old one stays if it satisfies `t`, and `t`
    joins if every candidate satisfies it. So a call with many arguments at one type parameter
    costs one pass over its pool per argument. -/
def CandidatePool.add (ctx : TypeLattice) (cp : CandidatePool) (t : HighTypeMd) : CandidatePool :=
  let sat := fun (o cand : HighTypeMd) =>
    isConsistent ctx o cand || isSubtype ctx o cand || reachesByTotalCast ctx o cand
  let step := fun (pool doms : List HighTypeMd) =>
    if pool.any (highEq · t) then (pool, doms) else
    let pool' := pool ++ [t]
    (pool', doms.filter (sat t ·) ++ (if pool'.all (sat · t) then [t] else []))
  if ctx.isGradualTop t then
    let (g, gd) := step cp.gradual cp.gradualDominators
    { cp with gradual := g, gradualDominators := gd }
  else
    let (c, cd) := step cp.concrete cp.concreteDominators
    { cp with concrete := c, concreteDominators := cd }

/-- The pool `cp` decides over: the concrete candidates, or the gradual ones if there are none. -/
def CandidatePool.pool (cp : CandidatePool) : List HighTypeMd :=
  if cp.concrete.isEmpty then cp.gradual else cp.concrete

/-- The binding `cp` decides, when a candidate dominates.

    Two candidates can dominate EACH OTHER when graduality relates them, or a bare composite name
    its own instantiation, and then argument position must not decide the winner. Take a MOST
    PRECISE dominator instead: one that no other dominator strictly refines. That is the
    informative choice (`Box<int>` over `Box<Unknown>`, `int` over `Unknown`). Where precision relates
    the tied candidates in neither direction, the first dominator wins. -/
def CandidatePool.winner? (ctx : TypeLattice) (cp : CandidatePool) : Option HighTypeMd :=
  let dominators := if cp.concrete.isEmpty then cp.gradualDominators else cp.concreteDominators
  let mostPrecise := dominators.find? (fun c =>
    !dominators.any (fun o => ctx.atLeastAsPrecise o c && !ctx.atLeastAsPrecise c o))
  mostPrecise <|> dominators.head?

/-- One type parameter's candidates as `callSiteCombine` weighs them: the pool it decides over, and
    the binding, when a candidate dominates. -/
def callSiteDecide (ctx : TypeLattice) (forName : List HighTypeMd) : List HighTypeMd × Option HighTypeMd :=
  let cp := forName.foldl (CandidatePool.add ctx) {}
  (cp.pool, cp.winner? ctx)

/-- `callSiteTypeSubst`'s reconciliation of the candidates `callSiteCandidates` found. -/
def callSiteCombine (ctx : TypeLattice) (candidates : List (String × HighTypeMd))
    : Std.HashMap String HighTypeMd × List (String × HighTypeMd × HighTypeMd) :=
  -- Grouped once, in first-occurrence order, so a call with many type parameters is linear here.
  let (names, byName) := candidates.foldl (init := (([] : List String), ({} : Std.HashMap String (List HighTypeMd))))
    fun (names, byName) (name, ty) =>
      (if byName.contains name then names else name :: names, byName.insert name (ty :: byName.getD name []))
  names.reverse.foldl (init := ({}, [])) fun (subst, conflicts) name =>
    let forName := (byName.getD name []).reverse
    match callSiteDecide ctx forName with
    | (_, some winner) => (subst.insert name winner, conflicts)
    | (pool, none) =>
      -- No candidate dominates: report the first mutually unrelated pair, which is the one a
      -- reader can act on.
      match pool.findSome? (fun a =>
              (pool.find? (fun b => !isConsistent ctx a b && !isSubtype ctx a b && !isSubtype ctx b a
                && !reachesByTotalCast ctx a b && !reachesByTotalCast ctx b a)).map
                (fun b => (a, b))) with
      | some (a, b) => (subst, (name, a, b) :: conflicts)
      | none => (subst, conflicts)

/-- Call-site type-argument inference over `params` and `actuals`: `callSiteCombine` of their
    `callSiteCandidates` (see the docstring above `callSiteCandidates`). -/
def callSiteTypeSubst (ctx : TypeLattice) (tvarInScope : Identifier → Bool)
    (params actuals : List HighTypeMd)
    : Std.HashMap String HighTypeMd × List (String × HighTypeMd × HighTypeMd) :=
  callSiteCombine ctx (callSiteCandidates ctx tvarInScope params actuals)

def HighType.isBool : HighType → Bool
  | TBool => true
  | _ => false

/-- Return the constructor name of a `StmtExprMd` as a `String`. -/
def StmtExpr.constructorName (e : StmtExpr) : String :=
  match e with
  | .IfThenElse .. => "IfThenElse"
  | .Block .. => "Block"
  | .While .. => "While"
  | .Goto .. => "Goto"
  | .Return .. => "Return"
  | .LiteralInt .. => "LiteralInt"
  | .LiteralBool .. => "LiteralBool"
  | .LiteralString .. => "LiteralString"
  | .LiteralDecimal .. => "LiteralDecimal"
  | .LiteralBv .. => "LiteralBv"
  | .Var .. => "Var"
  | .Assign .. => "Assign"
  | .PureFieldUpdate .. => "PureFieldUpdate"
  | .Call .. => "Call"
  | .New .. => "New"
  | .NewArray .. => "NewArray"
  | .ArrayLength .. => "ArrayLength"
  | .This => "This"
  | .ReferenceEquals .. => "ReferenceEquals"
  | .AsType .. => "AsType"
  | .IsType .. => "IsType"
  | .Quantifier .. => "Quantifier"
  | .Assigned .. => "Assigned"
  | .Old .. => "Old"
  | .OldGuarantee .. => "OldGuarantee"
  | .OldRelies .. => "OldRelies"
  | .Fresh .. => "Fresh"
  | .Assert .. => "Assert"
  | .Assume .. => "Assume"
  | .Throw .. => "Throw"
  | .Try .. => "Try"
  | .ProveBy .. => "ProveBy"
  | .ContractOf .. => "ContractOf"
  | .Abstract => "Abstract"
  | .All => "All"
  | .Hole .. => "Hole"
  | .IncrDecr .. => "IncrDecr"
  | .Yield => "Yield"
  | .Resume .. => "Resume"
  | .HasNext .. => "HasNext"
  | .Snapshot .. => "Snapshot"
  | .CompoundAssign .. => "CompoundAssign"

/-- Build an expression that reads back the value of a variable reference.

    The result is always a `Var` expression that evaluates to the variable's
    value. A `Declare` is read back as a `Local` reference to the declared name
    (so a declaration target reads back the variable it introduces). -/
def Variable.toReadbackExpr : Variable → StmtExpr
  | .Local name => .Var (.Local name)
  | .Declare param => .Var (.Local param.name)
  | .Field target fieldName => .Var (.Field target fieldName)
  | .Stack type => .Var (.Stack type)
  | .ArrayElement a i => .Var (.ArrayElement a i)

/-- Source-preserving read-back expression for a `VariableMd`
    (see `Variable.toReadbackExpr`). -/
def VariableMd.toReadbackExpr (v : VariableMd) : StmtExprMd :=
  ⟨ v.val.toReadbackExpr, v.source ⟩

/-- Check whether a single modifies entry is the wildcard (`*`). -/
def StmtExprMd.isWildcard (m : StmtExprMd) : Bool := match m.val with | .All => true | _ => false

/-- Check whether a modifies list contains the wildcard (`*`). -/
def hasModifiesWildcard (modifiesExprs : List StmtExprMd) : Bool :=
  modifiesExprs.any StmtExprMd.isWildcard

/-- The per-yield `relies` clauses; `[]` for a regular procedure. -/
@[expose] def CoroutineContracts.relies : CoroutineContracts → List Condition
  | .Regular => []
  | .Coroutine r _ _ _ => r

/-- The per-yield `guarantees` clauses; `[]` for a regular procedure. -/
@[expose] def CoroutineContracts.guarantees : CoroutineContracts → List Condition
  | .Regular => []
  | .Coroutine _ g _ _ => g

/-- The outgoing-channel `yields` bindings; `[]` for a regular procedure. -/
@[expose] def CoroutineContracts.yields : CoroutineContracts → List Parameter
  | .Regular => []
  | .Coroutine _ _ y _ => y

/-- The incoming-channel `resumes` bindings; `[]` for a regular procedure. -/
@[expose] def CoroutineContracts.resumes : CoroutineContracts → List Parameter
  | .Regular => []
  | .Coroutine _ _ _ rs => rs

/-- The `ProcedureKind` implied by which contract bundle is present. -/
@[expose] def CoroutineContracts.kind : CoroutineContracts → ProcedureKind
  | .Regular => .Regular
  | .Coroutine .. => .Coroutine

/-- Replace the clause lists of a `Coroutine` bundle, keeping it a coroutine.
    A no-op on `Regular` (a regular procedure has no clauses to carry). -/
@[expose] def CoroutineContracts.withClauses (c : CoroutineContracts)
    (relies : List Condition := c.relies) (guarantees : List Condition := c.guarantees)
    (yields : List Parameter := c.yields) (resumes : List Parameter := c.resumes)
    : CoroutineContracts :=
  match c with
  | .Regular => .Regular
  | .Coroutine .. => .Coroutine relies guarantees yields resumes

/-- Map a transformation over the `relies` and `guarantees` clause lists,
    leaving the channel bindings (`yields` / `resumes`) untouched. A no-op on
    `Regular`. -/
def CoroutineContracts.mapConditions (c : CoroutineContracts)
    (f : Condition → Condition) : CoroutineContracts :=
  c.withClauses (relies := c.relies.map f) (guarantees := c.guarantees.map f)

/-- Kind of the procedure, either a regular procedure or a coroutine.
    Recovered from `contracts`. -/
@[expose] def Procedure.kind (p : Procedure) : ProcedureKind := p.contracts.kind

/-- The coroutine's per-yield `relies` clauses; `[]` for a regular procedure. -/
@[expose] def Procedure.relies (p : Procedure) : List Condition := p.contracts.relies

/-- The coroutine's per-yield `guarantees` clauses; `[]` for a regular procedure. -/
@[expose] def Procedure.guarantees (p : Procedure) : List Condition := p.contracts.guarantees

/-- The coroutine's outgoing-channel `yields` bindings; `[]` for a regular procedure. -/
@[expose] def Procedure.yields (p : Procedure) : List Parameter := p.contracts.yields

/-- The coroutine's incoming-channel `resumes` bindings; `[]` for a regular procedure. -/
@[expose] def Procedure.resumes (p : Procedure) : List Parameter := p.contracts.resumes

def Procedure.is_coroutine (p : Procedure) : Bool :=
  match p.kind with | .Coroutine => true | _ => false

def Body.isExternal : Body → Bool
  | .External => true
  | _ => false

def Body.isTransparent : Body → Bool
  | .Transparent _ => true
  | _ => false

/-- The body's postconditions. An opaque or abstract body carries them; a transparent or
    external body has none. -/
def Body.postconditions : Body → List Condition
  | .Opaque posts _ _ => posts
  | .Abstract posts   => posts
  | _                 => []

/-- The body's implementation, when it has one — the code a checked condition is verified
    against. A bodiless `.Opaque`, an `.Abstract` body (checked at its concrete overrides
    instead) and an `.External` body have none. -/
def Body.implementation : Body → Option StmtExprMd
  | .Transparent b   => some b
  | .Opaque _ impl _ => impl
  | _                => none

def HighTypeMd.isBool (t : HighTypeMd) : Bool := t.val.isBool

/--
A field in a composite type, also used for file-scope globals (which resolution
registers as fields of the reserved `$static` owner). Fields declare their
name, mutability, and type.
Mutability affects what permissions are needed to access the field.
-/
structure Field where
  /-- The field name. -/
  name : Identifier
  /-- Whether the field is mutable. Mutable fields require write permission. -/
  isMutable : Bool
  /-- The field's type. -/
  type : HighTypeMd
  /-- An optional initializer expression evaluated to produce the field's initial value. -/
  initializer : Option StmtExprMd := none

/--
A composite defines a type with fields and instance procedures.

Composite types may extend other composite types, forming a type hierarchy
that affects the results of `IsType` and `AsType` operations.
-/
structure CompositeType where
  /-- The type name. -/
  name : Identifier
  /-- Type parameters, e.g. `T` in `composite Box<T> { ... }`. Empty for
      monomorphic composites (default keeps existing sites compiling). -/
  typeArgs : List Identifier := []
  /-- Composite types this type extends, as type references. Usually a bare name
      (`.UserDefined Base`), but a generic composite may extend a generic parent at an
      instantiation (`Box<T> extends Base<T>` → `.Applied (UserDefined Base) [TVar T]`).
      Consumers that only need the parent NAME peel the base via `highBaseName?`.
      The type hierarchy affects `IsType`/`AsType` results. -/
  extending : List HighTypeMd
  /-- The fields of this type. -/
  fields : List Field
  /-- Instance procedures (methods) defined on this type. -/
  instanceProcedures : List Procedure
  deriving Inhabited

/--
A constrained (refinement) type defined by a base type and a predicate.

Algebraic datatypes can be encoded using composite and constrained types.
For example, `Option<T>` can be defined as a constrained type over `Dynamic`
with the constraint `value is Some<T> || value is Unit`.
-/
structure ConstrainedType where
  /-- The constrained type's name. -/
  name : Identifier
  /-- The base type being refined. -/
  base : HighTypeMd
  /-- The name bound to the value in the constraint expression. -/
  valueName : Identifier
  /-- The predicate that values of this type must satisfy. -/
  constraint : StmtExprMd
  /-- A witness value proving the type is inhabited. -/
  witness : StmtExprMd
  /-- When true, the constraint is assumed wherever a value of this type
  enters and is never asserted. -/
  free : Bool := false

/-- A constructor of a Laurel datatype, with a name and typed arguments. -/
structure DatatypeConstructor where
  name : Identifier
  args : List Parameter
  /-- Identifier for the auto-generated tester function (e.g. `IntList..isNil`).
      Populated with a `uniqueId` during resolution. -/
  testerName : Identifier := mkId ""

/-- A Laurel datatype definition with optional type parameters.
    Zero constructors produces an opaque (abstract) type in Core.

    The use-case of this type is to enable incremental translation to Core.
    Core features datatypes and having these in Laurel allows Laurel->Laurel passes
    to already translate to datatypes.
     -/
structure DatatypeDefinition where
  name : Identifier
  typeArgs : List Identifier
  constructors : List DatatypeConstructor

/-- Canonical resolution name for the tester of constructor `ctor` in this datatype.
    Matches the override name used by `Resolution.resolveTypeDefinition`. -/
def DatatypeDefinition.testerName (dt : DatatypeDefinition) (ctor : DatatypeConstructor) : String :=
  s!"{dt.name}..is{ctor.name}"

/-- Canonical resolution name for the destructor of field `field` in this datatype. -/
def DatatypeDefinition.destructorName (dt : DatatypeDefinition) (field : Parameter) : String :=
  s!"{dt.name.text}..{field.name.text}"

/-- Canonical resolution name for the unsafe (bang) destructor of field `field`. -/
def DatatypeDefinition.unsafeDestructorName (dt : DatatypeDefinition) (field : Parameter) : String :=
  s!"{dt.name.text}..{field.name.text}!"

partial def HighType.mentionedNames : HighType → List String
  | .UserDefined n | .TVar n => [n.text]
  | .TSet et => et.val.mentionedNames
  | .TArray et => et.val.mentionedNames
  | .TMap kt vt => kt.val.mentionedNames ++ vt.val.mentionedNames
  | .Applied base args => base.val.mentionedNames ++ args.flatMap (·.val.mentionedNames)
  | .Intersection tys => tys.flatMap (·.val.mentionedNames)
  | _ => []

partial def DatatypeDefinition.isRecursive (lookup : String → Option DatatypeDefinition)
    (dt : DatatypeDefinition) : Bool :=
  let fieldNames (d : DatatypeDefinition) : List String :=
    d.constructors.flatMap fun c => c.args.flatMap fun p => p.type.val.mentionedNames
  let rec go (visited : Std.HashSet String) : List String → Bool
    | [] => false
    | n :: rest =>
      if n == dt.name.text then true
      else if visited.contains n then go visited rest
      else match lookup n with
        | some d => go (visited.insert n) (fieldNames d ++ rest)
        | none => go (visited.insert n) rest
  go {} (fieldNames dt)

partial def DatatypeDefinition.constrainedArgsSupported
    (lookup : String → Option DatatypeDefinition) (dt : DatatypeDefinition) : Bool :=
  let rec supported (visited : List String) (d : DatatypeDefinition) : Bool :=
    !visited.contains d.name.text && !d.isRecursive lookup &&
    let params := d.typeArgs.map (·.text)
    let rec shapeOk (ty : HighType) : Bool :=
      match ty with
      | .UserDefined _ | .TVar _ => true
      | .Applied base args =>
        match base.val with
        | .UserDefined n =>
          match lookup n.text with
          | some inner => supported (d.name.text :: visited) inner &&
              args.all fun a => !(a.val.mentionedNames.any params.contains) || shapeOk a.val
          | none => false
        | _ => false
      | _ => false
    d.constructors.all fun c => c.args.all fun p =>
      !(p.type.val.mentionedNames.any params.contains) || shapeOk p.type.val
  supported [] dt

/-- A type alias, mapping a name to an existing type. Eliminated by the
    `TypeAliasElim` pass after the first resolution. -/
structure TypeAlias where
  name : Identifier
  /-- Type parameters for a generic alias (`type Pair<A,B> = …`); empty for a monomorphic alias.
      `TypeAliasElim` binds these to the instantiation args; `TypeLattice.unfold` does the same
      so the consistency relation agrees with elimination. -/
  typeArgs : List Identifier := []
  target : HighTypeMd
  deriving Repr

/-- An opaque type: a named type, optionally generic, whose *implementation is native*
    rather than given in Laurel. Unlike a datatype it has no constructors, so a Laurel
    program can pass values of it around, compare them, and store them, but cannot take
    them apart — the only operations are the procedures declared over it (typically
    `external` ones backed by Core primitives).

    Lowered to a Core opaque type constructor (`Core.TypeDecl.con`), i.e. an SMT
    `declare-sort`. Contrast a zero-constructor `DatatypeDefinition`, which cannot stay
    opaque: Core's `LDatatype` requires a non-empty constructor list, so the schema pass
    injects a synthetic unit constructor and the type collapses to a singleton. An opaque
    type is the right spelling whenever every value must stay distinct.

    Example: `opaque Set<T>;` — the element type is a real type parameter, but `Set` has
    no Laurel-visible structure. -/
structure OpaqueTypeDefinition where
  name : Identifier
  /-- Type parameters (`opaque Set<T>;`); empty for a monomorphic opaque type. Scoped over
      nothing — an opaque type has no constructor arguments for them to appear in — but they
      fix the type's *arity*, which Core's `declare-sort` and every use site must agree on. -/
  typeArgs : List Identifier := []
  deriving Repr

/--
A user-defined type, either a composite type, a constrained type, an algebraic datatype,
an opaque (natively implemented) type, or a type alias.

Algebriac datatypes can also be encoded uses composite and constrained types. Here are two examples:

Example 1:
`composite Some<T> { value: T }`
`constrained Option<T> = value: Dynamic | value is Some<T> || value is Unit`

Example 2:
`composite Cons<T> { head: T, tail: List<T> }`
`constrained List<T> = value: Dynamic | value is Cons<T> || value is Unit`
-/
inductive TypeDefinition where
  /-- A composite (class-like) type with fields and methods. -/
  | Composite (ty : CompositeType)
  /-- A constrained (refinement) type with a base type and predicate. -/
  | Constrained (ty : ConstrainedType)
  /-- An algebriac datatype. -/
  | Datatype (ty : DatatypeDefinition)
  /-- An opaque type with a native implementation (e.g. `opaque Set<T>;`). -/
  | Opaque (ty : OpaqueTypeDefinition)
  /-- A type alias (e.g. `MyInt = int`). Eliminated before Core translation. -/
  | Alias (ty : TypeAlias)
  deriving Inhabited

def TypeDefinition.name : TypeDefinition → Identifier
  | .Composite ty => ty.name
  | .Constrained ty => ty.name
  | .Datatype ty => ty.name
  | .Opaque ty => ty.name
  | .Alias ty => ty.name

/-- Reserved prefix of the field-free parent that `MonomorphizeComposites` gives
    every instantiation of one generic composite; the rest of the name is the
    generic composite's own. `HeapParameterization` stores a field an instantiation
    declares under its family, so one object seen at two instantiations (a
    `D extends Box<int>, Box<bool>` is both) has one heap location for each field. -/
def genericFamilyPrefix : String := "$Family$"

def isGenericFamilyName (name : String) : Bool := name.startsWith genericFamilyPrefix

/-- Whether `parent`, one of a composite's `extending`, is its family parent. -/
def isGenericFamilyParent (parent : HighTypeMd) : Bool :=
  (highBaseName? parent.val).any (isGenericFamilyName ·.text)

partial def HighType.occursOnlyCovariantly (p : String) (covariant : Bool) : HighType → Bool
  | .TVar n | .UserDefined n => n.text != p || covariant
  | .TSet e => e.val.occursOnlyCovariantly p covariant
  | .TMap k v => k.val.occursOnlyCovariantly p false && v.val.occursOnlyCovariantly p covariant
  | t => !(t.mentionedNames.contains p)

/-- Build a `TypeLattice` from a list of `TypeDefinition`s.
    Aliases populate `unfoldMap` with their target; constrained types populate
    it with their base; composites populate `parentExprMap` with their direct
    parent expressions, less a family parent (`genericFamilyPrefix`): beside a real
    common parent, two instantiations would have no single least common ancestor.
    Datatypes contribute each parameter's covariance; opaque types contribute nothing — they're
    nominal and irreducible. -/
def TypeLattice.ofTypes (types : List TypeDefinition) : TypeLattice :=
  types.foldl (init := {}) fun ctx td =>
    match td with
    | .Alias ta => { ctx with unfoldMap := ctx.unfoldMap.insert ta.name.text (ta.typeArgs, ta.target) }
    | .Constrained ct => { ctx with unfoldMap := ctx.unfoldMap.insert ct.name.text ([], ct.base) }
    | .Composite c =>
      let parents := c.extending.filter (!isGenericFamilyParent ·)
      { ctx with parentExprMap := ctx.parentExprMap.insert c.name.text (c.typeArgs, parents) }
    | .Datatype dt =>
      let variance := dt.typeArgs.map fun p =>
        dt.constructors.all fun c => c.args.all fun a => a.type.val.occursOnlyCovariantly p.text true
      { ctx with datatypeVariance := ctx.datatypeVariance.insert dt.name.text variance }
    | .Opaque _ => ctx

structure Constant where
  name : Identifier
  type : HighTypeMd
  initializer : Option StmtExprMd := none

/-- A field of a lowered composite type, declared at program level. -/
structure HeapField extends Field where
  /-- The field's storage location, `Owner.field`. `Owner` is the declaring
      composite, or the generic family it instantiates, so all instantiations of a
      generic composite share one location per field. -/
  location : Identifier

/--
A Laurel program consisting of static procedures, static fields, type
definitions, and constants.
-/
structure LaurelProgram where
  /-- Top-level procedures not attached to any type. -/
  staticProcedures : List Procedure
  /-- Top-level functions. Empty in a front end's program; the Transparency pass fills it. -/
  staticFunctions : List Procedure := []
  /-- Top-level fields (global variables). -/
  staticFields : List Field
  /-- User-defined type definitions (see the `TypeDefinition` constructors). -/
  types : List TypeDefinition
  /-- Named constants. -/
  constants : List Constant := []
  /-- Fields of composite types, named `Composite.field`. Empty in a front end's
      program; `LowerComposite` fills it in place of the composites' own fields,
      and `HeapParameterization` clears it again. -/
  heapFields : List HeapField := []
  deriving Inhabited

/-- Reserved internal name of a function's anonymous (short `: T`) return
    output. The leading `$` follows Strata's reserved-name convention, so user
    parameters/locals named `result` never collide with the return value. To
    refer to the return value explicitly, use the named-return form
    `returns (r: T)`.

    This is the one `$`-prefixed spelling a source program may still write, and
    only in the position the desugaring itself produces: a procedure's sole
    output. Used anywhere else — a local, a global, a bound variable, a second
    output — it is rejected by `validateNoDollarNames` like any other name
    starting with `$`. -/
def resultOutputName : String := "$result"

def heapFieldOwner : String := "$heap"

/-- The datatype every composite (object) reference is flattened to by `LowerComposite`. -/
def compositeTypeName : Identifier := "Composite"

def compositeRefAccessor : String := "Composite..ref!"

def allocateProcName : String := "$allocate"

/-- Reserved prefix stamped onto a call site whose overload resolution failed
    (no overload matched, or the call was ambiguous). The `UniqueOverloadNames`
    pass renames every overloaded definition away, so an unrewritten call site
    would otherwise re-resolve to a spurious *'<name>' is not defined* error.
    The marker lets re-resolution recognize the site and stay silent. -/
def overloadFailurePrefix : String := "$ovFail$"

/-- Rename a call site to the reserved overload-failure marker. -/
def overloadFailureName (name : Identifier) : Identifier :=
  { name with text := overloadFailurePrefix ++ name.text }

end -- public section

end Laurel
end Strata
