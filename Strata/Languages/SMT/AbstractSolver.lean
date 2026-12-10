/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.SMT.Solver

/-!
# Abstract Solver Interface

Defines `AbstractSolver τ σ m`, a generic solver interface parameterized by an
opaque term type `τ`, an opaque sort type `σ`, and a monad `m`. All operations
that can fail throw `IO.Error` via `MonadExceptOf`. The monad `m` captures any
state or effects the backend needs.

For the incremental SMT-LIB backend, `τ = SMT.Term`, `σ = SMT.TermType`,
`m = StateT IncrementalSolverState IO`.

## Design

- `declareNew` allows shadowing: declaring the same name twice creates two
  distinct variables. The backend handles disambiguation internally.
- Models return keys as `(String × Nat)` where `Nat` is the shadow depth
  (0 = most recently declared).
- Quantifier bound variables are scoped via a callback pattern.
- Terms (`τ`) are opaque handles whose meaning is backend-specific. They may
  be internal addresses and should not be assumed valid across sessions.
- Sorts are first-class: backends can create and pass their own sort
  representations via `intSort`, `boolSort`, `bitvecSort`, `arraySort`, etc.
-/

namespace Strata.SMT

public section

/-- Handles for a single datatype constructor returned by `declareDatatype`.
    - `constr` is the constructor function (use with `mkApp` to build values)
    - `tester` is the recognizer predicate (use with `mkApp` to test membership)
    - `selectors` are the field accessors in declaration order -/
structure DatatypeConstructorHandles (τ : Type) where
  constr : τ
  tester : τ
  selectors : List τ

/-- Result of declaring a datatype: the sort and handles for each constructor. -/
structure DatatypeInfo (τ : Type) (σ : Type) where
  sort : σ
  constructors : List (DatatypeConstructorHandles τ)

/-- Abstract solver interface parameterized by term type `τ`, sort type `σ`,
and monad `m`.

All term constructors are fallible. Solvers might not accept certain constructs
(e.g., wrong sorts, unsupported combinations) and we need to surface the issue
precisely via `MonadExceptOf IO.Error`. -/
structure AbstractSolver (τ : Type) (σ : Type) (m : Type → Type) [Monad m] [MonadExceptOf IO.Error m] where
  -- Configuration (for solvers that support them; ignored otherwise)
  setLogic : String → m Unit
  setOption : String → String → m Unit
  comment : String → m Unit

  -- Sort constructors
  boolSort : m σ
  intSort : m σ
  realSort : m σ
  stringSort : m σ
  regexSort : m σ
  bitvecSort : Nat → m σ
  arraySort : σ → σ → m σ

  /-- Construct a sort for a named type (datatype or user-defined sort)
      with the given type arguments. -/
  constrSort : String → List σ → m σ

  -- Literal / leaf constructors
  mkBool : Bool → m τ
  mkInt : Int → m τ
  mkPrim : TermPrim → m τ

  /-- Fallback for operations not covered by specific mk* methods
      (e.g. bitvectors, strings, regex). The backend receives the raw `Op`,
      the already-encoded arguments, and the result sort. -/
  mkAppOp : Op → List τ → σ → m τ

  -- Boolean operations
  mkAnd : List τ → m τ
  mkOr : List τ → m τ
  mkNot : τ → m τ
  mkImplies : τ → τ → m τ

  -- Arithmetic operations
  mkAdd : List τ → m τ
  mkSub : List τ → m τ
  mkMul : List τ → m τ
  mkDiv : τ → τ → m τ
  mkMod : τ → τ → m τ
  mkNeg : τ → m τ
  mkAbs : τ → m τ

  -- Comparison operations
  mkEq : List τ → m τ
  mkLt : List τ → m τ
  mkLe : List τ → m τ
  mkGt : List τ → m τ
  mkGe : List τ → m τ

  -- Conditional
  mkIte : τ → τ → τ → m τ

  -- Array operations
  mkSelect : τ → τ → m τ
  mkStore : τ → τ → τ → m τ

  -- Function application (for uninterpreted functions)
  mkApp : τ → List τ → m τ

  -- Quantifiers
  /-- Construct a universally quantified term.
      Takes name-sort pairs for bound variables and a monadic callback that
      receives the bound variable terms and returns the body and trigger groups.
      The callback is monadic so callers can encode sub-terms using the
      bound variable handles. Bound variables cannot escape the quantifier scope. -/
  mkForall : List (String × σ) → (List τ → m (τ × List (List τ))) → m τ

  /-- Construct an existentially quantified term. Same callback pattern as `mkForall`. -/
  mkExists : List (String × σ) → (List τ → m (τ × List (List τ))) → m τ

  /-- Declare a new variable. Shadowing is allowed: declaring the same name
      twice creates two distinct variables. The backend handles disambiguation
      internally. -/
  declareNew : String → σ → m τ

  /-- Declare an uninterpreted function. -/
  declareFun : String → List σ → σ → m τ

  /-- A parameter of a function about to be defined with `defineFun`, by the name it is given
      there. It declares nothing, so a body built from it refers to that parameter, where a
      variable from `declareNew` would be a global the body captures instead. -/
  mkParam : String → σ → m τ

  /-- Define an interpreted function with a body term. -/
  defineFun : String → List (String × σ) → σ → τ → m Unit

  /-- Define a recursive function (`define-fun-rec`): the body may refer to
      the function being defined. Only used under
      `VerifyOptions.recursiveFnsAsDefineFunRec`; backends without support
      keep the default, which fails. -/
  defineFunRec : String → List (String × σ) → σ → τ → m Unit :=
    fun name _ _ _ => throw (IO.userError
      s!"define-fun-rec ({name}) is not supported by this solver backend")

  /-- Declare a new sort with the given arity. Returns the declared sort. -/
  declareSort : String → Nat → m σ

  /-- Declare an algebraic datatype.
      Takes the datatype name, type parameter names, and a callback that
      receives `(selfSort, typeParamSorts)` and returns the constructors.
      Returns the declared sort and constructor/tester/selector handles.
      This callback pattern (like `mkForall`) allows recursive and parametric
      datatypes: the sort being declared does not exist yet when selectors
      need to reference it. -/
  declareDatatype : String → List String →
    (σ → List σ → Except String (List (String × List (String × σ)))) →
    m (DatatypeInfo τ σ)

  /-- Declare mutually recursive algebraic datatypes.
      Takes a list of `(name, typeParams)` and a callback that receives
      `(selfSorts, typeParamSorts)` and returns constructors for each datatype.
      Returns the declared sorts and constructor/tester/selector handles. -/
  declareDatatypes : List (String × List String) →
    (List σ → List (List σ) → Except String (List (List (String × List (String × σ))))) →
    m (List (DatatypeInfo τ σ))

  -- Session operations

  /-- Assert a term (must be Bool-typed). -/
  assert : τ → m Unit

  /-- Check satisfiability of the current assertions. -/
  checkSat : m Decision

  /-- Check satisfiability under additional assumptions. -/
  checkSatAssuming : List τ → m Decision

  /-- After an `unsat` result from `checkSatAssuming`, retrieve the subset of
      assumptions that contributed to unsatisfiability. -/
  getUnsatAssumptions : m (List τ)

  /-- Retrieve the model after a `sat` result.
      Keys are `(name, shadow_depth)` where 0 = most recently declared. -/
  getModel : m (List ((String × Nat) × τ))
  /-- The values of the given terms as text, for reporting a counterexample. A consumer
      working against an abstract term type cannot take a model apart, and each backend
      already knows how to render its own: the SMT-LIB one returns the solver's reply to
      `get-value` verbatim, which is what `parseModelDDM` reads.

      Defaulted to a refusal, the way `getModel` is, so that a backend which cannot produce a
      model says so: empty text would read as a counterexample with no values in it. A backend
      that can render one overrides this. -/
  getModelText : List τ → m String := fun _ =>
    throw (IO.userError "getModelText: this solver does not render models")

  /-- Get values of specific terms in the current model. -/
  getValue : List τ → m (List (τ × τ))
  /-- Why the last check answered `unknown`, as the solver states it (`(get-info :reason-unknown)`),
      such as `incomplete`; `none` when the solver does not say, which a solver that cannot be
      asked answers always. -/
  reasonUnknown : m (Option String) := pure none

  /-- Convert a term to its SMT-LIB string representation, making model values inspectable.
      The returned string must be valid SMT-LIB syntax. -/
  termToSMTLibString : τ → m String

  /-- Reset the solver session to its initial state. -/
  reset : m Unit

  /-- Close the solver session and release resources. -/
  close : m Unit

end

end Strata.SMT
