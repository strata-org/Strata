/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Imperative.CmdTrace
public import Strata.Util.ListMapProps
import all Strata.Util.ListUtils
import all Strata.Util.ListUtilsProps

---------------------------------------------------------------------

namespace Imperative

public section

section

variable (P : PureExpr)

abbrev SemanticEval := P.Factory → SemanticStore P → P.Expr → Option P.Val
abbrev SemanticEvalBool := P.Factory → SemanticStore P → P.Expr → Option Bool
/-- Command evaluation relation that reports an ordered event trace.  Commands
do not modify the evaluator.  The event payload type `EventT` is a parameter so
that generic operational metatheory can be stated over an arbitrary payload; the
base command semantics `EvalCmdE` instantiates it at `Trace P`. -/
abbrev EvalCmdParamE (P : PureExpr) (Cmd : Type) (EventT : Type _) :=
  P.Factory → SemanticStore P → Cmd → SemanticStore P → List EventT → Prop

/-! ### Well-Formedness of `SemanticStore` -/

/-- A store is well-formed when every binding it holds is a value of `f`.  The
    predicates below only constrain such stores, so the value rule and the var
    rule stay jointly satisfiable (an arbitrary store could bind a variable to a
    non-value). -/
@[expose] def WellFormedStore {P : PureExpr} [HasVal P] (σ : SemanticStore P) (f : P.Factory) : Prop :=
    ∀ x v, σ x = some v → HasVal.value f v

/-! ### Evaluation as a relation -/

/-- The expression `e` evaluates to `v` under the factory `F` in the store `σ`.  An expression
    with no value (a stuck evaluation) is one with `¬ ∃ v, EvalsTo F σ e v`. -/
@[expose] def EvalsTo {P : PureExpr} (F : P.Factory) (σ : SemanticStore P) (e : P.Expr)
    (v : P.Val) : Prop :=
  P.eval F σ e = some v

/-! ### Well-Formedness of `SemanticEval` -/

/-- The evaluator respects Boolean negation: for any store `σ` and expression
    `e`, `P.eval f σ e = some (ttVal f)` iff `P.eval f σ (not e) = some (ffVal f)`,
    and dually. -/
@[expose] def WellFormedSemanticEvalBool {P : PureExpr} [HasBool P] [HasBoolOps P]
    (f : P.Factory) : Prop :=
    ∀ σ e,
      (P.eval f σ e = some (Imperative.HasBool.ttVal f) ↔
        P.eval f σ (Imperative.HasBoolOps.not e) = some (HasBool.ffVal f)) ∧
      (P.eval f σ e = some (Imperative.HasBool.ffVal f) ↔
        P.eval f σ (Imperative.HasBoolOps.not e) = some (HasBool.ttVal f))

/-- Well-formedness of a `SemanticEval`'s value behavior, split into named
    clauses. -/
structure WellFormedSemanticEvalVal {P : PureExpr} [HasBool P]
    (f : P.Factory) : Prop where
  /-- The evaluator produces only values of `f` (on well-formed stores). -/
  outputsAreValues : ∀ e v σ, WellFormedStore σ f → P.eval f σ e = some v → HasVal.value f v
  /-- The Boolean constant `tt` evaluates to the value `ttVal f`. -/
  eval_tt : ∀ σ, P.eval f σ HasBool.tt = some (HasBool.ttVal f)
  /-- The Boolean constant `ff` evaluates to the value `ffVal f`. -/
  eval_ff : ∀ σ, P.eval f σ HasBool.ff = some (HasBool.ffVal f)

/-- The evaluator resolves free variables via the store: on a well-formed
    store, evaluating a free-variable expression yields its store binding. -/
@[expose] def WellFormedSemanticEvalVar {P : PureExpr} [HasVal P] [HasFvar P]
    (f : P.Factory) : Prop :=
    (∀ e v σ, WellFormedStore σ f → HasFvar.getFvar e = some v → P.eval f σ e = σ v)

/-- The evaluator agrees on well-formed stores that agree on the free variables
    of the expression under evaluation. -/
@[expose] def WellFormedSemanticEvalExprCongr {P : PureExpr} [HasVal P] [HasFvars P]
    (f : P.Factory) : Prop :=
    ∀ e σ σ', WellFormedStore σ f → WellFormedStore σ' f →
      (∀ x ∈ HasFvars.getFvars e, σ x = σ' x) → P.eval f σ e = P.eval f σ' e

/-- Well-formedness for the integer fragment of a factory-based evaluator. -/
structure WellFormedSemanticEvalInt {P : PureExpr}
    [HasBool P] [HasFvars P] [HasInt P] [HasIntOps P]
    (f : P.Factory) : Prop where
  /-- Comparing two evaluated integer numerals with `<` reduces to a Boolean
      value: the result is either `tt` or `ff`, never a stuck or non-Boolean
      expression. -/
  ltReduces : ∀ σ x y nx ny,
    P.eval f σ x = some nx → HasInt.isNumeralVal nx = Bool.true →
    P.eval f σ y = some ny → HasInt.isNumeralVal ny = Bool.true →
    P.eval f σ (HasIntOps.lt x y) = some (HasBool.ttVal f) ∨
    P.eval f σ (HasIntOps.lt x y) = some (HasBool.ffVal f)

/-- The evaluator is monotone under store extension: if `σ'` retains every
    binding of `σ`, a successful evaluation at `σ` succeeds identically at `σ'`.
    A successful result depends only on the bindings the evaluation reads, so
    growing the store preserves it. -/
@[expose] def WellFormedSemanticEvalMono {P : PureExpr}
    (f : P.Factory) : Prop :=
    ∀ e v σ σ', (∀ x w, σ x = some w → σ' x = some w) →
      P.eval f σ e = some v → P.eval f σ' e = some v

/-! ### Variable-renaming substitutions -/

/-- The substitution `sm` maps every key to a free variable that is defined in
    the post store `σ'`: each codomain entry is itself a free-variable expression
    (so `sm` renames variables to variables), and that target variable is bound in
    `σ'`.

    `sm` is a `Map P.Ident P.Expr` rather than `Map P.Ident P.Ident` so that it can
    be applied by `HasSubstFvar.substFvars` (whose codomain is expressions); the
    variable-only conjunct recovers the target identifier via `HasFvar.getFvar`. -/
@[expose] def SubstVarsDefined {P : PureExpr} [HasFvar P]
    (σ' : SemanticStore P) (sm : Map P.Ident P.Expr) : Prop :=
  ∀ k w, @Map.find? P.Ident P.Expr P.EqIdent sm k = some w →
    ∃ y, HasFvar.getFvar w = some y ∧ (σ' y).isSome

/-- Store substitution along a variable-only *expression* substitution `sm`:
    read `x` through its rename target when `sm` maps `x` to a variable
    (`HasFvar.getFvar`), otherwise read `x` directly.  This is the
    expression-substitution view that `WellFormedSemanticEvalRename` uses, so
    its codomain matches `HasSubstFvar.substFvars`. -/
@[expose] def substStoreExpr {P : PureExpr} [HasFvar P]
    (σ' : SemanticStore P) (sm : Map P.Ident P.Expr) : SemanticStore P :=
  fun x =>
    match @Map.find? P.Ident P.Expr P.EqIdent sm x with
    | some w =>
      match HasFvar.getFvar w with
      | some y => σ' y
      | none => σ' x
    | none => σ' x

/-- The evaluator commutes with variable renaming, under definedness of the
    rename targets.  For a variable-only `sm` whose targets are all defined in
    the well-formed store `σ'`, evaluating the renamed expression in `σ'` equals
    evaluating the original in the pulled-back store.  The `WellFormedStore σ'`
    guard rules out store bindings that are not values under which a step-indexed
    evaluator could otherwise diverge. -/
@[expose] def WellFormedSemanticEvalRename {P : PureExpr} [HasVal P] [HasFvar P] [HasSubstFvar P]
    (f : P.Factory) : Prop :=
    ∀ e σ' sm, WellFormedStore σ' f →
      SubstVarsDefined (P := P) σ' sm →
      P.eval f σ' (HasSubstFvar.substFvars e sm) = P.eval f (substStoreExpr σ' sm) e

/-- The evaluator commutes with a by-name free-variable rename.  Evaluating
    `renameFvars e subst` in a well-formed store `σ'` whose rename targets are all
    defined equals evaluating `e` in the store pulled back along the first-match
    rename `renameLookup subst`.  Stated directly for `renameFvars` (rather than
    the `substFvars`/`substMapOf` substitution view) so a rename pass discharges
    it once from the factory's well-formedness, not per expression. -/
@[expose] def WellFormedSemanticEvalRenameFvars {P : PureExpr} [HasVal P] [HasFvar P] [HasSubstFvar P]
    (f : P.Factory) : Prop :=
    ∀ e σ' subst, WellFormedStore σ' f →
      SubstVarsDefined (P := P) σ' (substMapOf subst) →
      P.eval f σ' (HasSubstFvar.renameFvars e subst)
        = P.eval f (fun x => σ' (renameLookup subst x)) e

/-- The evaluator commutes with substituting variables or Boolean literals holding the values:
    substituting, for each substituted variable `k`, a variable (bare or annotated) holding `k`'s
    value in `σ` or the Boolean literal equal to `k`'s value in `σ`, preserves evaluation, when
    the variables not substituted agree and both stores are well formed. -/
@[expose] def WellFormedSemanticEvalSubstLits {P : PureExpr} [DecidableEq P.Ident] [HasBool P]
    [HasFvar P] [HasFvars P] [HasSubstFvar P] (f : P.Factory) : Prop :=
  ∀ {σ σ' : SemanticStore P}, WellFormedStore σ' f → WellFormedStore σ f →
    ∀ (sm : Map P.Ident P.Expr) (e : P.Expr),
    (∀ k v, Map.find? sm k = some v →
      (∃ y, (v = HasFvar.mkFvar y ∨ ∃ ty, v = HasFvar.mkTypedFvar y ty) ∧ σ' y = σ k ∧
        (σ k).isSome) ∨
      (v = HasBool.tt ∧ σ k = some (HasBool.ttVal f)) ∨
        (v = HasBool.ff ∧ σ k = some (HasBool.ffVal f))) →
    (∀ x ∈ HasFvars.getFvars e, Map.find? sm x = none → σ' x = σ x) →
    P.eval f σ' (HasSubstFvar.substFvars e sm) = P.eval f σ e

/-- The well-formedness conditions on `P.eval` against a factory `f` that do not involve the
    Boolean or integer operations: variables, values, agreement on free variables, renaming. -/
structure WellFormedSemanticEvalBase {P : PureExpr} [HasBool P] [HasFvar P] [HasFvars P]
    [HasSubstFvar P] (f : P.Factory) : Prop where
  /-- The evaluator resolves free variables via the store. -/
  var : WellFormedSemanticEvalVar f
  /-- The evaluator only outputs values and evaluates the Boolean constants. -/
  val : WellFormedSemanticEvalVal f
  /-- The evaluator agrees on stores that agree on free variables. -/
  exprCongr : WellFormedSemanticEvalExprCongr f
  /-- The evaluator commutes with variable renaming (targets defined). -/
  rename : WellFormedSemanticEvalRename f

/-- Bundle of well-formedness conditions on `P.eval` against a factory `f`. -/
structure WellFormedSemanticEval {P : PureExpr} [HasBool P] [HasBoolOps P]
    [HasFvar P] [HasFvars P] [HasInt P] [HasIntOps P] [HasSubstFvar P]
    (f : P.Factory) : Prop extends WellFormedSemanticEvalBase f where
  /-- The evaluator respects boolean negation:
      `eval e = some tt` iff `eval (not e) = some ff`, and dually. -/
  bool : WellFormedSemanticEvalBool f
  /-- The evaluator reduces integer comparisons to booleans. -/
  int : WellFormedSemanticEvalInt f
  /-- The evaluator is monotone under store extension. -/
  mono : WellFormedSemanticEvalMono f

/-- The factory map `φ` keeps what the semantics reads of a factory.  Replacing every factory
    of a run by its image under such a map gives a run (`EvalCmdE.mapFactory`,
    `StepStmtE.mapFactory`). -/
structure FactoryMapPreservesSemantics {P : PureExpr} [HasBool P]
    (φ : P.Factory → P.Factory) : Prop where
  /-- `φ f` evaluates as `f` does. -/
  eval : ∀ f, P.eval (φ f) = P.eval f
  /-- `φ f` has the values of `f`. -/
  value : ∀ f, HasVal.value (P := P) (φ f) = HasVal.value f
  /-- `φ f` has the typed values of `f`. -/
  valueOfTy : ∀ f, HasVal.valueOfTy (P := P) (φ f) = HasVal.valueOfTy f
  /-- `φ f` has the `true` value of `f`. -/
  ttVal : ∀ f, HasBool.ttVal (P := P) (φ f) = HasBool.ttVal f
  /-- `φ f` has the `false` value of `f`. -/
  ffVal : ∀ f, HasBool.ffVal (P := P) (φ f) = HasBool.ffVal f


/-- Store agreement modulo a rename: wherever `σ_src` is defined, `σ_tgt` assigns
the same value at the *renamed* variable `renameLookup subst x`. This is exactly
`StoreAgreement` between `σ_src` and the target store read through the rename, so
it inherits `StoreAgreement`'s theory (defined in
`Strata.DL.Imperative.StoreRelations`). -/
@[expose] def SubstStoreAgreement {P : PureExpr}
    (subst : List (P.Ident × P.Ident)) (σ_src σ_tgt : SemanticStore P) : Prop :=
  StoreAgreement σ_src (fun x => σ_tgt (renameLookup subst x))

/-! ### Formal Semantics of Command. -/

/--
Abstract variable update.

This does not specify how `σ` is represented, only what it maps each variable to.
-/
inductive UpdateState : SemanticStore P → P.Ident → P.Val → SemanticStore P → Prop where
  /-- The state `σ'` is be equivalent to `σ` except at `x`, where it maps to
  `v`. Requires that `x` mapped to something beforehand. -/
  | update :
    σ x = .some v' →
    σ' x = .some v →
    (∀ y, x ≠ y → σ' y = σ y) →
    ----
    UpdateState σ x v σ'

/-- The facts an update records: `x` was bound, is bound to `v` after, and nothing else changes. -/
theorem UpdateState.inv {σ σ' : SemanticStore P} {x : P.Ident} {v : P.Val}
    (h : UpdateState P σ x v σ') :
    (∃ v', σ x = some v') ∧ σ' x = some v ∧ ∀ y, x ≠ y → σ' y = σ y :=
  match h with
  | .update h1 h2 h3 => ⟨⟨_, h1⟩, h2, h3⟩

/--
Abtract variable initialization.

This does not specify how `σ` is represented, only what it maps each variable to.
-/
inductive InitState : SemanticStore P → P.Ident → P.Val → SemanticStore P → Prop where
  /-- The state `σ'` is be equivalent to `σ` except at `x`, where it maps to
  `v`. Requires that `x` mapped to nothing beforehand. -/
  | init :
    σ x = none →
    σ' x = .some v →
    (∀ y, x ≠ y → σ' y = σ y) →
    ----
    InitState σ x v σ'

/-- Evaluate a list of expressions with the language evaluator `P.eval`; every
    free variable of each expression must be bound. -/
inductive EvalExpressions {P : PureExpr} [HasFvars P] :
    P.Factory → SemanticStore P → List P.Expr → List P.Val → Prop where
  | eval_none : EvalExpressions f σ [] []
  | eval_some :
    SemanticStore.varsDefined (· ∈ (HasFvars.getFvars e)) σ →
    P.eval f σ e = .some v →
    EvalExpressions f σ es vs →
    EvalExpressions f σ (e :: es) (v :: vs)

/-- Read values from store slots.  Every returned value is a value of `f`. -/
inductive ReadValues {P : PureExpr} [HasVal P] (f : P.Factory) :
    SemanticStore P → List P.Ident → List P.Val → Prop where
  | read_none : ReadValues f σ [] []
  | read_some :
      σ x = .some v →
      HasVal.value f v →
      ReadValues f σ xs vs →
      ReadValues f σ (x :: xs) (v :: vs)

/-- A positional fold of `UpdateState`: each target must already be bound. -/
inductive UpdateStates {P : PureExpr} :
    SemanticStore P → List P.Ident → List P.Val → SemanticStore P → Prop where
  | update_none : UpdateStates σ [] [] σ
  | update_some :
    UpdateState P σ x v σ' →
    UpdateStates σ' xs vs σ'' →
    UpdateStates σ (x :: xs) (v :: vs) σ''

/-- A positional fold of `InitState`: each target must be unbound beforehand. -/
inductive InitStates {P : PureExpr} :
    SemanticStore P → List P.Ident → List P.Val → SemanticStore P → Prop where
  | init_none : InitStates σ [] [] σ
  | init_some :
    InitState P σ x v σ' →
    InitStates σ' xs vs σ'' →
    InitStates σ (x :: xs) (v :: vs) σ''

/-- `v` has the same type as the value currently stored at `x`. -/
@[expose] def HasVal.valueOfStoredTy [HasVal P]
    (f : P.Factory) (σ : SemanticStore P) (x : P.Ident)
    (v : P.Val) : Prop :=
  ∃ previous ty,
    σ x = some previous ∧
    HasVal.valueOfTy f previous ty ∧
    HasVal.valueOfTy f v ty

/-- The event trace emitted by a base command at its input snapshot. An assertion emits its
captured condition as a check and then as an assumption: it is checked, then assumed by what
follows it. Check-only assertions, assumptions, and covers emit their captured condition once;
all other commands are silent. -/
@[expose] def Cmd.emittedEvents :
    Cmd P → P.Factory → SemanticStore P → Trace P
  | .assert label expr metadata, f, σ =>
      [.check { factory := f, store := σ, label, expr, metadata },
       .assume { factory := f, store := σ, label, expr, metadata }]
  | .check label expr metadata, f, σ =>
      [.check { factory := f, store := σ, label, expr, metadata }]
  | .assume label expr metadata, f, σ =>
      [.assume { factory := f, store := σ, label, expr, metadata }]
  | .cover label expr metadata, f, σ =>
      [.cover { factory := f, store := σ, label, expr, metadata }]
  | .init .., _, _ | .set .., _, _ => []

/-- The events `post` are what the step emitting the last of the events `evs` emits after it,
when a run stops inside that step: nothing, or, after the check of an assertion, the assumption
of the same condition (an assertion emits its check and then that assumption,
`Cmd.emittedEvents`). -/
@[expose] def AfterLast {Q : PureExpr} (evs post : Trace Q) : Prop :=
  post = [] ∨ ∃ a, evs.getLast? = some (.check a) ∧ post = [.assume a]

/-- Event-producing semantics of the base commands over an abstract state `S`.

The relation reads and writes `S` only through its arguments: `store` reads the variable store a
state holds, `eval` evaluates an expression in a state, and `Init`/`Update` initialize and update
one variable. `EvalCmdE` is its instance at the store itself; a language whose state holds more
than a store (a heap, say) instantiates `S` with that state and reuses these rules.

Assertions, assumptions, and covers are unconditional skips on the state that emit their
unevaluated condition at the input store. They do not ask the partial evaluator to reduce the
condition to a Boolean.

This relation covers the monomorphic runtime semantics: every type carried by an `.init`, and
every type witnessed for a `.set`, is assumed to have already been monomorphized by type checking.
Polymorphic instantiation is outside `EvalCmdStateE`. -/
inductive EvalCmdStateE [HasFvar P] [HasBool P] {S : Type _} (store : S → SemanticStore P)
    (eval : P.Factory → S → P.Expr → Option P.Val)
    (Init Update : S → P.Ident → P.Val → S → Prop) :
    P.Factory → S → Cmd P → S → Trace P → Prop where
  /-- Evaluate a deterministic initializer, update the state, and emit no
  observation. The typed-value premise mirrors nondeterministic init, which
  makes deterministic-to-nondeterministic refinement direct. -/
  | eval_init :
    eval f σ e = .some v →
    Init σ x v σ' →
    HasVal.valueOfTy f v ty →
    WellFormedSemanticEvalVar (P := P) f →
    EvalCmdStateE store eval Init Update f σ (.init x ty (.det e) md) σ' []

  /-- Initialize a variable with an arbitrary value and emit no observation. -/
  | eval_init_unconstrained :
    Init σ x v σ' →
    HasVal.valueOfTy f v ty →
    WellFormedSemanticEvalVar (P := P) f →
    EvalCmdStateE store eval Init Update f σ (.init x ty .nondet md) σ' []

  /-- Evaluate a deterministic assignment and emit no observation. The
  stored-type premise mirrors nondeterministic set for refinement proofs. -/
  | eval_set :
    eval f σ e = .some v →
    Update σ x v σ' →
    HasVal.valueOfStoredTy (P := P) f (store σ) x v →
    WellFormedSemanticEvalVar (P := P) f →
    EvalCmdStateE store eval Init Update f σ (.set (P.ofIdent x) (.det e) md) σ' []

  /-- Assign an arbitrary value and emit no observation. -/
  | eval_set_nondet :
    Update σ x v σ' →
    HasVal.valueOfStoredTy (P := P) f (store σ) x v →
    WellFormedSemanticEvalVar (P := P) f →
    EvalCmdStateE store eval Init Update f σ (.set (P.ofIdent x) .nondet md) σ' []

  /-- Preserve the state and emit the captured assertion condition as a check, then as an
  assumption. -/
  | eval_assert :
    EvalCmdStateE store eval Init Update f σ (.assert label e md) σ
      [.check { factory := f, store := store σ, label := label, expr := e, metadata := md },
       .assume { factory := f, store := store σ, label := label, expr := e, metadata := md }]

  /-- Preserve the state and emit the captured check-only assertion condition. -/
  | eval_check :
    EvalCmdStateE store eval Init Update f σ (.check label e md) σ
      [.check { factory := f, store := store σ, label := label, expr := e, metadata := md }]

  /-- Preserve the state and emit the captured assumption condition. -/
  | eval_assume :
    EvalCmdStateE store eval Init Update f σ (.assume label e md) σ
      [.assume { factory := f, store := store σ, label := label, expr := e, metadata := md }]

  /-- Preserve the state and emit the captured coverage condition. -/
  | eval_cover :
    EvalCmdStateE store eval Init Update f σ (.cover label e md) σ
      [.cover { factory := f, store := store σ, label := label, expr := e, metadata := md }]

/-- Event-producing command semantics on a variable store: `EvalCmdStateE` at the store itself,
which reads the store as it is, evaluates with `P.eval`, and initializes and updates a variable
by `InitState` and `UpdateState`. -/
abbrev EvalCmdE [HasFvar P] [HasBool P] :
    P.Factory → SemanticStore P → Cmd P → SemanticStore P → Trace P → Prop :=
  EvalCmdStateE P (fun σ => σ) P.eval (InitState P) (UpdateState P)

/-- Event-producing semantics of the base commands over an abstract state `S` that also
writes locations that are not variables, such as the fields of objects and the elements of
arrays. A variable-location command is `EvalCmdStateE`; a `set` to any other location is a
`Write` of the state, which may read the state to resolve the location (a receiver, an index).
A state with no such writes, such as a variable store, never uses the two location rules. -/
inductive EvalCmdLocStateE [HasFvar P] [HasBool P] {S : Type _} (store : S → SemanticStore P)
    (eval : P.Factory → S → P.Expr → Option P.Val)
    (Init Update : S → P.Ident → P.Val → S → Prop)
    (Write : P.Factory → S → P.Location → P.Val → S → Prop) :
    P.Factory → S → Cmd P → S → Trace P → Prop where
  /-- A command whose writes are to variables. -/
  | base :
    EvalCmdStateE P store eval Init Update f σ c σ' evs →
    EvalCmdLocStateE store eval Init Update Write f σ c σ' evs
  /-- Evaluate a deterministic assignment to a location that is not a variable, write it with
  the state's `Write`, and emit no observation. -/
  | eval_set_loc :
    P.toIdent? loc = none →
    eval f σ e = .some v →
    Write f σ loc v σ' →
    WellFormedSemanticEvalVar (P := P) f →
    EvalCmdLocStateE store eval Init Update Write f σ (.set loc (.det e) md) σ' []
  /-- Write an arbitrary value to a location that is not a variable, and emit no
  observation. -/
  | eval_set_loc_nondet :
    P.toIdent? loc = none →
    Write f σ loc v σ' →
    WellFormedSemanticEvalVar (P := P) f →
    EvalCmdLocStateE store eval Init Update Write f σ (.set loc .nondet md) σ' []

/-- A command whose variable writes are all impossible leaves the state unchanged. -/
theorem EvalCmdStateE.noWrite_state {P : PureExpr} [HasFvar P] [HasBool P] {S : Type _}
    {store : S → SemanticStore P} {eval : P.Factory → S → P.Expr → Option P.Val}
    {f : P.Factory} {σ σ' : S} {c : Cmd P} {evs : Trace P}
    (h : EvalCmdStateE P store eval (fun _ _ _ _ => False) (fun _ _ _ _ => False) f σ c σ' evs) :
    σ' = σ := by
  cases h
  all_goals first | rfl | (exfalso; assumption)

/-- No base command rule of `EvalCmdStateE` assigns a location that is not a variable. -/
theorem EvalCmdStateE.not_set_loc {P : PureExpr} [HasFvar P] [HasBool P] {S : Type _}
    {store : S → SemanticStore P} {eval : P.Factory → S → P.Expr → Option P.Val}
    {Init Update : S → P.Ident → P.Val → S → Prop} {f : P.Factory} {σ σ' : S}
    {loc : P.Location} {rhs : ExprOrNondet P} {md : MetaData P} {evs : Trace P}
    (hn : P.toIdent? loc = none)
    (h : EvalCmdStateE P store eval Init Update f σ (.set loc rhs md) σ' evs) : False := by
  generalize hc : Cmd.set loc rhs md = c at h
  cases h
  all_goals first
    | (simp only [Cmd.set.injEq] at hc; obtain ⟨rfl, -, -⟩ := hc; simp [P.toIdent?_ofIdent] at hn)
    | (simp at hc)

/-! The rules of `EvalCmdE`: `EvalCmdStateE`'s rules with their premises stated on the store.

`EvalCmdE` is an `abbrev`, so it has no constructors of its own, and `EvalCmdE.eval_init` and
its siblings would not exist as names. Each rule below supplies one, with the binders and
premises the rule has at the store instance. Each is an `abbrev` marked `@[match_pattern]`,
not a `theorem`: a `match` or `cases` alternative written with the qualified name unfolds it to
the `EvalCmdStateE` constructor, so the pattern binds the constructor's arguments. A theorem
of the same type would be an opaque function, and the pattern would be rejected. -/

/-- Evaluate a deterministic initializer, update the store, and emit no observation. -/
@[match_pattern]
abbrev EvalCmdE.eval_init {P : PureExpr} [HasFvar P] [HasBool P] {f : P.Factory}
    {σ : P.Ident → Option P.Val} {e : P.Expr} {v : P.Val} {x : P.Ident} {σ' : SemanticStore P}
    {ty : P.Ty} {md : MetaData P} :
    P.eval f σ e = .some v →
    InitState P σ x v σ' →
    HasVal.valueOfTy f v ty →
    WellFormedSemanticEvalVar (P := P) f →
    EvalCmdE P f σ (.init x ty (.det e) md) σ' [] :=
  EvalCmdStateE.eval_init

/-- Initialize a variable with an arbitrary value and emit no observation. -/
@[match_pattern]
abbrev EvalCmdE.eval_init_unconstrained {P : PureExpr} [HasFvar P] [HasBool P]
    {σ : SemanticStore P} {x : P.Ident} {v : P.Val} {σ' : SemanticStore P} {f : P.Factory}
    {ty : P.Ty} {md : MetaData P} :
    InitState P σ x v σ' →
    HasVal.valueOfTy f v ty →
    WellFormedSemanticEvalVar (P := P) f →
    EvalCmdE P f σ (.init x ty .nondet md) σ' [] :=
  EvalCmdStateE.eval_init_unconstrained

/-- Evaluate a deterministic assignment and emit no observation. -/
@[match_pattern]
abbrev EvalCmdE.eval_set {P : PureExpr} [HasFvar P] [HasBool P] {f : P.Factory}
    {σ : P.Ident → Option P.Val} {e : P.Expr} {v : P.Val} {x : P.Ident} {σ' : SemanticStore P}
    {md : MetaData P} :
    P.eval f σ e = .some v →
    UpdateState P σ x v σ' →
    HasVal.valueOfStoredTy (P := P) f σ x v →
    WellFormedSemanticEvalVar (P := P) f →
    EvalCmdE P f σ (.set (P.ofIdent x) (.det e) md) σ' [] :=
  EvalCmdStateE.eval_set (store := fun σ => σ)

/-- Assign an arbitrary value and emit no observation. -/
@[match_pattern]
abbrev EvalCmdE.eval_set_nondet {P : PureExpr} [HasFvar P] [HasBool P] {σ : SemanticStore P}
    {x : P.Ident} {v : P.Val} {σ' : SemanticStore P} {f : P.Factory} {md : MetaData P} :
    UpdateState P σ x v σ' →
    HasVal.valueOfStoredTy (P := P) f σ x v →
    WellFormedSemanticEvalVar (P := P) f →
    EvalCmdE P f σ (.set (P.ofIdent x) .nondet md) σ' [] :=
  EvalCmdStateE.eval_set_nondet (store := fun σ => σ)

/-- Preserve the store and emit the captured assertion condition as a check, then as an
assumption. -/
@[match_pattern]
abbrev EvalCmdE.eval_assert {P : PureExpr} [HasFvar P] [HasBool P] {f : P.Factory}
    {σ : SemanticStore P} {label : String} {e : P.Expr} {md : MetaData P} :
    EvalCmdE P f σ (.assert label e md) σ
      [.check { factory := f, store := σ, label := label, expr := e, metadata := md },
       .assume { factory := f, store := σ, label := label, expr := e, metadata := md }] :=
  EvalCmdStateE.eval_assert

/-- Preserve the store and emit the captured check-only assertion condition. -/
@[match_pattern]
abbrev EvalCmdE.eval_check {P : PureExpr} [HasFvar P] [HasBool P] {f : P.Factory}
    {σ : SemanticStore P} {label : String} {e : P.Expr} {md : MetaData P} :
    EvalCmdE P f σ (.check label e md) σ
      [.check { factory := f, store := σ, label := label, expr := e, metadata := md }] :=
  EvalCmdStateE.eval_check

/-- Preserve the store and emit the captured assumption condition. -/
@[match_pattern]
abbrev EvalCmdE.eval_assume {P : PureExpr} [HasFvar P] [HasBool P] {f : P.Factory}
    {σ : SemanticStore P} {label : String} {e : P.Expr} {md : MetaData P} :
    EvalCmdE P f σ (.assume label e md) σ
      [.assume { factory := f, store := σ, label := label, expr := e, metadata := md }] :=
  EvalCmdStateE.eval_assume

/-- Preserve the store and emit the captured coverage condition. -/
@[match_pattern]
abbrev EvalCmdE.eval_cover {P : PureExpr} [HasFvar P] [HasBool P] {f : P.Factory}
    {σ : SemanticStore P} {label : String} {e : P.Expr} {md : MetaData P} :
    EvalCmdE P f σ (.cover label e md) σ
      [.cover { factory := f, store := σ, label := label, expr := e, metadata := md }] :=
  EvalCmdStateE.eval_cover

end section

end -- public section
