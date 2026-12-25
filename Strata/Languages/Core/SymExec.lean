/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.AbstractionMarkers
public import Strata.Languages.Core.Interpreter
public import Strata.Languages.Core.Procedure
public import Strata.Languages.Core.ProgramFact
public import Strata.DL.Lambda.LExprEvalShared
import all Strata.DL.Lambda.LExprProps

/-! # Symbolic execution on the monadic interpreter

Runs `Imperative.stepInterp` symbolically. In reading order:

* `SymExec` (this file): symbols, the symbolic evaluator (`symEval`, `symLang`), the forking
  monad and its effects (`ForkM`, `forkEffects`), and the command stepper (`symStepCmd`);
* `PathExplorer`: the path explorer (`explore`) with its path tree and merge policies, and
  the entry points for a procedure and a program (`exploreProc`, `symExecProgram`);
* `SymExecTree`: the path tree as an obligation program (`Result.treeStmts`);
* `SymExecReplay`: the path a counterexample describes and the start of its replay
  (`PcTrie.pickW`, `CompletedModel.seedW`), which the explorer's counterexample back-link reads
  (`Core.symExecCexLink`).

The proofs are in `SymExecProps` (this file: symbols, the evaluator, the forking monad and the
stepper) and `PathExplorerProps` (the explorer's merge).
-/

namespace Core.SymExec

open Imperative Lambda

@[expose] public section

/-! ## Symbols -/

/-- Location of the expressions symbolic execution builds itself. -/
abbrev symExecLoc : ExprSourceLoc := ExprSourceLoc.synthesized "symexec"

/-- The default prefix of fresh symbols' names; `exploreProc` lengthens it until no name the
    procedure uses starts with it (`choosePrefix`). -/
def defaultSymPrefix : String := "$__sym"

/-- The default of `ExploreCfg.nameAbove`: an assigned value whose tree has more than this many
    nodes gets a name. A value that copies itself (`r := r + r`) then stays within about twice
    this size however often it is copied. Smaller values stay inline, where the evaluator can
    still fold them and the explorer can still decide guards over them syntactically
    (`pcContains`, `pcRefutes`). -/
def defaultNameAbove : Nat := 16

/-- Run configuration. -/
structure ExploreCfg where
  /-- Fuel for `LExpr.eval` (the simplification fuel, independent of the run fuel); by default
      the default of `Lambda.EvalConfig.fuel`. -/
  simpFuel : Nat := ({ factory := Lambda.FactoryG.default } : Lambda.EvalConfig CoreLParams).fuel
  /-- The symbol prefix: a name that starts with it is a symbol the run created, for an input,
      a havoc, or a value it named (`PathState.defs`); no program name starts with it
      (`exploreProc`, `choosePrefix_fresh`). -/
  pre : String := defaultSymPrefix
  /-- A bound on the paths of a run: once more than this many paths exist (finished, or still
      to be explored), the explorer explores no further and the paths left are `overPathLimit`
      (`explore`). `none` sets no bound. -/
  maxPaths : Option Nat := none
  /-- An assigned value whose tree has more than this many nodes is named by a fresh symbol
      (`nameValue`); by default `defaultNameAbove`. -/
  nameAbove : Nat := defaultNameAbove
  /-- Whether an obligation records each variable whose value at its check is a symbol
      (`Obl.varsAt`), which only the display of a counterexample reads. -/
  recordVarsAt : Bool := true

/-- Whether `x` is a symbol: its name starts with `pre`. Decided from the name alone, since the
    evaluator does not see the path state; `exploreProc` chooses `pre` so that no name the
    procedure uses starts with it (`choosePrefix_fresh`). -/
def isSymName (pre : String) (x : CoreIdent) : Bool := x.name.startsWith pre

/-- The `k`-th symbol, annotated with its type, for the variable `name` (`""` for none): named
    `pre ++ name ++ "_" ++ k`, or `pre ++ k` without a name, so a model names the input it
    gives a value to. The name stays unique: the text after `pre` ends in `k` (after the last
    `_` when there is a name, and is all of it otherwise), and the explorer never creates the same
    `k` twice. -/
def mkSym (pre : String) (k : Nat) (ty : LMonoTy) (name : String := "") : Expression.Expr :=
  .read symExecLoc
    ⟨if name.isEmpty then pre ++ toString k else pre ++ name ++ "_" ++ toString k, ()⟩ (some ty)

/-- The shortest extension of `base` (by default `defaultSymPrefix`) by underscores that no name
    in `names` starts with. The fuel, one more than the longest name's length, suffices: a name
    starts only with prefixes no longer than itself. -/
def choosePrefix (names : List String) (base : String := defaultSymPrefix) : String :=
  let maxLen := names.foldl (fun m n => max m n.length) 0
  let rec go : Nat → String → String
    | 0, p => p
    | n + 1, p => if names.any (·.startsWith p) then go n (p ++ "_") else p
  go (maxLen + 1) base

/-! ## The symbolic evaluator -/

/-- Evaluate `e` at the simplification fuel with the store as environment: stored values
    replace program variables, symbols stay, and built-in calls on values fold. The result is
    kept even if the fuel runs out. `none` if `e` mentions a program variable the store does
    not bind. -/
def symEval (cfg : ExploreCfg) (F : Lambda.Factory CoreLParams) (σ : RStore Expression)
    (e : Expression.Expr) : Option Expression.Expr :=
  -- Checked on the input, not the result: stored values mention only symbols
  -- (every stored value is built from `symEval` results, fresh symbols, merge `if`s and join
  -- symbols), so the result mentions a program variable only if `e` mentions one the store does
  -- not bind. This keeps the check proportional to `e` rather than to the (growing) stored
  -- terms.
  if (LExpr.freeVars e).all (fun p => isSymName cfg.pre p.1 || (σ p.1).isSome) then
    some (LExpr.eval cfg.simpFuel F σ e).1
  else none

/-- `symEval`, evaluating through `LExpr.evalShared`. -/
def symEvalShared (cfg : ExploreCfg) (F : Lambda.Factory CoreLParams) (σ : RStore Expression)
    (e : Expression.Expr) : Option Expression.Expr :=
  if (LExpr.freeVars e).all (fun p => isSymName cfg.pre p.1 || (σ p.1).isSome) then
    some (LExpr.evalShared cfg.simpFuel F σ e).1
  else none

/-- The compiled code of `symEval` is `symEvalShared`. -/
@[csimp] theorem symEval_eq_symEvalShared : @symEval = @symEvalShared := by
  funext cfg F σ e; simp only [symEval, symEvalShared, LExpr.evalShared_eq]

/-- The message for a `symEval` failure: the program variables of `e` that are neither symbols
    nor bound in the store. -/
def symEvalFailure (pre : String) (σ : RStore Expression) (e : Expression.Expr) : String :=
  let unbound := (LExpr.freeVars e).filterMap fun p =>
    if isSymName pre p.1 || (σ p.1).isSome then none else some p.1.name
  s!"unbound program variable(s): {", ".intercalate unbound.eraseDups}"

/-- Core's interpreter language data for symbolic runs: `boundedEval` is `symEval`, `isValue`
    accepts every term, and `hasType`/`sameType` always hold. `typeOf` (the type `x := *` draws
    at) is Core's, which reads type annotations; symbols are annotated (`mkSym`). Not an
    instance: pass it explicitly (`letI`). -/
@[reducible] def symLang (cfg : ExploreCfg) : InterpLang Expression :=
  { (inferInstance : InterpLang Expression) with
    -- No per-step type checks: Core's `hasType`/`sameType` type-check the whole value before
    -- and after the update, which for symbolic terms grows with the run (quadratic on
    -- straight-line code).
    -- The program is type-checked before VC generation (`typeAnnotated`), which already
    -- guarantees what these checks would.
    ops := { isValue := fun _ _ => true, hasType := fun _ _ _ => true,
             sameType := fun _ _ _ => true }
    boundedEval := fun _ => symEval cfg }

/-! ## The forking monad -/

/-- What an obligation checks. -/
inductive OblKind where
  | assert
  | cover
  deriving Repr, BEq, DecidableEq

/-- One entry in a path's record of choices: the fresh symbols its havocs (`x := *`) created,
    which replay uses to rebuild the run a model describes:
    * `sym x`: the symbol `x`, the answer to one `choose`;
    * `merge g t e`: a merge of two branches with guard `g`; `t` and `e` are the then- and
      else-branch's own entries, oldest first. Replay keeps the entries of the branch `g`
      takes under the model. -/
inductive Choice where
  | sym (x : Expression.Expr)
  | merge (guard : Expression.Expr) (thenChoices elseChoices : List Choice)

mutual
/-- Equality of choices is decidable. -/
def Choice.decEq : (a b : Choice) → Decidable (a = b)
  | .sym x, .sym y =>
    if h : x = y then isTrue (h ▸ rfl) else isFalse (fun e => by cases e; exact h rfl)
  | .sym _, .merge .. => isFalse (fun e => by cases e)
  | .merge .., .sym _ => isFalse (fun e => by cases e)
  | .merge g t e, .merge g' t' e' =>
    match (inferInstance : DecidableEq Expression.Expr) g g', Choice.decEqList t t',
      Choice.decEqList e e' with
    | isTrue h1, isTrue h2, isTrue h3 => isTrue (h1 ▸ h2 ▸ h3 ▸ rfl)
    | isFalse h1, _, _ => isFalse (fun h => by cases h; exact h1 rfl)
    | _, isFalse h2, _ => isFalse (fun h => by cases h; exact h2 rfl)
    | _, _, isFalse h3 => isFalse (fun h => by cases h; exact h3 rfl)
/-- Equality of lists of choices is decidable. -/
def Choice.decEqList : (a b : List Choice) → Decidable (a = b)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse (fun e => by cases e)
  | _ :: _, [] => isFalse (fun e => by cases e)
  | x :: xs, y :: ys =>
    match Choice.decEq x y, Choice.decEqList xs ys with
    | isTrue h1, isTrue h2 => isTrue (h1 ▸ h2 ▸ rfl)
    | isFalse h1, _ => isFalse (fun h => by cases h; exact h1 rfl)
    | _, isFalse h2 => isFalse (fun h => by cases h; exact h2 rfl)
end

instance : DecidableEq Choice := Choice.decEq

/-- The definition of a symbol that names an assigned value (`nameValue`) or a value merged at
    a join (`nameJoinValues`): `sym`, a fresh symbol of the run annotated with its type, stands
    for `value`, which mentions only inputs, havocs and the symbols of older definitions. -/
structure Def where
  sym : Expression.Expr
  value : Expression.Expr
  /-- The counter value (`PathState.next`) `sym` was numbered with. Along a path, a definition
      made after another has a larger one. -/
  idx : Nat
  deriving DecidableEq

/-- The name a definition's symbol binds, when the symbol is an annotated free variable. -/
def Def.symName? (d : Def) : Option CoreIdent :=
  match d.sym with
  | .read _ x (some _) => some x
  | _ => none

/-- The path's named values, for reuse (`nameValue`): by `LExpr.hashExpr` of the value (which
    ignores metadata), the type, value and symbol of each definition with that hash. -/
abbrev Memo : Type :=
  Std.TreeMap UInt64 (List (LMonoTy × Expression.Expr × Expression.Expr)) compare

/-- The symbol of type `ty` that `m` records for a value equal to `v` up to metadata
    (`LExpr.beqIgnoringMetadataFast`, the equality the evaluator folds `==` by), if any. -/
def Memo.find? (m : Memo) (ty : LMonoTy) (v : Expression.Expr) : Option Expression.Expr :=
  ((m.getD (LExpr.hashExpr v) []).find? fun (ty', v', _) =>
    ty' == ty && v'.beqIgnoringMetadataFast v).map (·.2.2)

/-- `m` recording the symbol `t` of type `ty` for the value `v`. -/
def Memo.insert (m : Memo) (ty : LMonoTy) (v t : Expression.Expr) : Memo :=
  let h := LExpr.hashExpr v
  Std.TreeMap.insert m h ((ty, v, t) :: m.getD h [])

/-- `Memo.find?`, hashing with the pointer-memoized `LExpr.hashExprCached`. -/
def Memo.findShared (m : Memo) (ty : LMonoTy) (v : Expression.Expr) : Option Expression.Expr :=
  ((m.getD (LExpr.hashExprCached v) []).find? fun (ty', v', _) =>
    ty' == ty && v'.beqIgnoringMetadataFast v).map (·.2.2)

/-- `Memo.insert`, hashing with the pointer-memoized `LExpr.hashExprCached`. -/
def Memo.insertShared (m : Memo) (ty : LMonoTy) (v t : Expression.Expr) : Memo :=
  let h := LExpr.hashExprCached v
  Std.TreeMap.insert m h ((ty, v, t) :: m.getD h [])

/-- The compiled code of `Memo.find?` is `Memo.findShared`. -/
@[csimp] theorem Memo.find?_eq_findShared : @Memo.find? = @Memo.findShared := by
  funext m ty v; simp only [Memo.find?, Memo.findShared, LExpr.hashExprCached_eq]

/-- The compiled code of `Memo.insert` is `Memo.insertShared`. -/
@[csimp] theorem Memo.insert_eq_insertShared : @Memo.insert = @Memo.insertShared := by
  funext m ty v t; simp only [Memo.insert, Memo.insertShared, LExpr.hashExprCached_eq]

/-- `m` recording the definition `d`, if its symbol carries a type annotation (as every symbol
    `mkSym` builds does). -/
def Memo.insertDef (m : Memo) (d : Def) : Memo :=
  match d.sym with
  | .read _ _ (some ty) => m.insert ty d.value d.sym
  | _ => m

/-- The symbol `m` records for a value equal to `v` up to metadata among the entries with hash
    `h`, whatever their type: values equal up to metadata have the same type, since the equality
    compares the type annotations of operators and free variables. -/
def Memo.findValue? (m : Memo) (h : UInt64) (v : Expression.Expr) : Option Expression.Expr :=
  ((m.getD h []).find? fun (_, v', _) => v'.beqIgnoringMetadataFast v).map (·.2.2)

/-- One node of `Memo.rewrite`: the node `e`, whose hash is `h`, and `e'`, the node over the
    rewritten children, whose hash is `h'` (`changed` when a child was rewritten). Returns the
    hashes of the original and of the result, the result, and whether it differs from `e`: the
    symbol the memo records for `e'`, else for `e`, else `e'`. -/
def Memo.rewriteAt (m : Memo) (h h' : UInt64) (e e' : Expression.Expr) (changed : Bool) :
    UInt64 × UInt64 × Expression.Expr × Bool :=
  match (if changed then m.findValue? h' e' else none) <|> m.findValue? h e with
  | some t => (h, LExpr.hashExpr t, t, true)
  | none => (h, h', if changed then e' else e, changed)

/-- The bottom-up pass of `Memo.rewrite`: the hash of `e` (`LExpr.hashExpr`), the hash of the
    result, the result, and whether it differs from `e` (otherwise it is `e` itself). Applications,
    `if`s and equations are rewritten below and looked up; other nodes (constants, variables,
    abstractions and quantifiers, whose bodies have bound variables no memo value has) are kept
    as they are. -/
def Memo.rewriteGo (m : Memo) : Expression.Expr → UInt64 × UInt64 × Expression.Expr × Bool
  | e@(.app md f a) =>
    let (hf, hf', f', cf) := m.rewriteGo f
    let (ha, ha', a', ca) := m.rewriteGo a
    m.rewriteAt (LExpr.hashApp hf ha) (LExpr.hashApp hf' ha') e (.app md f' a') (cf || ca)
  | e@(.ite md c t f) =>
    let (hc, hc', c', cc) := m.rewriteGo c
    let (ht, ht', t', ct) := m.rewriteGo t
    let (hf, hf', f', cf) := m.rewriteGo f
    m.rewriteAt (LExpr.hashIte hc ht hf) (LExpr.hashIte hc' ht' hf') e (.ite md c' t' f')
      (cc || ct || cf)
  | e@(.eq md x y) =>
    let (hx, hx', x', cx) := m.rewriteGo x
    let (hy, hy', y', cy) := m.rewriteGo y
    m.rewriteAt (LExpr.hashEqExpr hx hy) (LExpr.hashEqExpr hx' hy') e (.eq md x' y') (cx || cy)
  | e => let h := LExpr.hashExpr e; (h, h, e, false)

/-- `e` with each application, `if` or equation the memo `m` records a symbol for (up to
    metadata) replaced by that symbol, innermost first, so that a guard or assumption written
    over a value the path named reads its symbol, as the store does. Visits each node once. -/
def Memo.rewrite (m : Memo) (e : Expression.Expr) : Expression.Expr :=
  if m.isEmpty then e else (m.rewriteGo e).2.2.1

/-- A path-condition entry: its label, its condition, and the metadata of the `assume` it comes
    from (empty for a branch condition), which names the checks the assumption stands for
    (`MetaData.assumedChecks`). -/
abbrev PCEntry := String × Expression.Expr × MetaData Expression

/-- Equality of metadata, resolved once here so that comparing path conditions (`ptrFastEq` on
    `List PCEntry`) finds it directly. -/
instance : DecidableEq (MetaData Expression) := inferInstance

/-- An obligation from an `assert` or a `cover` (`kind`): its condition `cond` under the path
    condition `pc` (newest first) and the definitions `defs` (newest first). -/
structure Obl where
  kind : OblKind
  label : String
  pc : List PCEntry
  cond : Expression.Expr
  md : MetaData Expression
  /-- The path's definitions before the check (`PathState.defs`), newest first. -/
  defs : List Def := []
  /-- The path's record of choices before the check, newest first: the oracle a replay of this
      path consumes. -/
  choices : List Choice := []
  /-- Whether the path went through a merge (then it stands for several runs). -/
  merged : Bool := false
  /-- Each declared variable (`PathState.types`) whose value at the check is a symbol of the
      run's prefix, paired with that symbol. A model gives the value of such a variable unless
      the symbol is a defined one (`defs`), which the solver is not asked for. Empty unless the
      run records it (`ExploreCfg.recordVarsAt`). -/
  varsAt : List (CoreIdent × CoreIdent) := []

/-- The per-path state. -/
structure PathState where
  /-- The next fresh symbol index.  The explorer seeds it from its own counter before every step,
      so sibling paths never create the same name. -/
  next : Nat := 0
  /-- The path condition, newest first. -/
  pc : List PCEntry := []
  /-- Obligations recorded on this path since the explorer last flushed them, newest first. -/
  segment : List Obl := []
  /-- The path's record of choices, newest first. -/
  choices : List Choice := []
  /-- Whether the path went through a merge. -/
  merged : Bool := false
  /-- The declared type of each variable the path declared (a formal, or an `init`), as the
      path explorer records them (`ProcBodyShape.declares`); a join names a merged value with a
      symbol of its variable's type (`nameJoinValues`). An entry stays after its variable goes
      out of scope; a later declaration of the name replaces it.
      TODO: prove that in every path state the explorer reaches, each variable the store binds
      has its declared type here, and that both branches of a join agree on it, so naming
      never skips a value for want of a type (`Result.joinValuesUnnamed` is 0). -/
  types : Std.TreeMap CoreIdent LMonoTy identCmp := {}
  /-- The definitions of the symbols that name assigned values (`nameValue`) and merged values
      (`nameJoinValues`) on this path, newest first. Kept apart from the path condition: each
      defines a fresh symbol, so it constrains nothing else, and the obligation program
      declares each by an `init` (`SymExec.newEntries`). -/
  defs : List Def := []
  /-- The values of `defs` by hash, so that naming a value equal to one the path already named
      reuses its symbol (`nameValue`); every entry is the type, value and symbol of a definition
      in `defs`. -/
  memo : Memo := {}

/-- One outcome of a path. -/
inductive Out (α : Type) where
  | ok (a : α)
  /-- The path stopped (out of fuel, unsupported construct, program error). -/
  | stop (r : StopReason)

/-- The forking monad: each computation has a list of outcomes, each with its path state. -/
abbrev ForkM (α : Type) : Type := ExploreCfg → PathState → List (Out α × PathState)

instance : Monad ForkM where
  pure a := fun _ st => [(.ok a, st)]
  bind x f := fun cfg st => (x cfg st).flatMap fun (o, st') =>
    match o with
    | .ok a => f a cfg st'
    | .stop r => [(.stop r, st')]

instance : MonadExcept StopReason ForkM where
  throw r := fun _ st => [(.stop r, st)]
  tryCatch x h := fun cfg st => (x cfg st).flatMap fun (o, st') =>
    match o with
    | .stop r => h r cfg st'
    | o => [(o, st')]

/-- The negation of a guard, written `if c then false else true`; path conditions and
    obligations keep that shape. -/
def negate (c : Expression.Expr) : Expression.Expr := .ite symExecLoc c Core.false Core.true

/-- Whether the path condition `pc` contains `c`, up to source locations
    (`LExpr.beqIgnoringMetadata`).  Syntactic. -/
def pcContains (pc : List Expression.Expr) (c : Expression.Expr) : Bool :=
  pc.any (·.beqIgnoringMetadata c)

/-- Whether the path condition `pc` contains the negation of `c`, in either direction
    (`negate c ∈ pc`, or `c = negate d` for some `d ∈ pc`), up to source locations.
    Syntactic. -/
def pcRefutes (pc : List Expression.Expr) (c : Expression.Expr) : Bool :=
  pc.any fun d => d.beqIgnoringMetadata (negate c) || c.beqIgnoringMetadata (negate d)

/-- The conditions of a path condition, without their labels. -/
def pcExprs (pc : List PCEntry) : List Expression.Expr := pc.map (·.2.1)

/-- Add `c`, over the path's named values (`Memo.rewrite`), to the path condition under
    `label`, the `assume`'s label, with the `assume`'s metadata `md`, both of which the
    obligations keep. Literal `true` under a label that is not an abstraction marker
    (`Core.isAbstractionMarker`), and `c` already present under the same label, are not added
    (both up to source locations); `c` present under another label is added again under this
    one. Literal `false` is added too; the path explorer then ends the path as infeasible after
    the step (`infeasibleStatus`, `PathExplorer.lean`). -/
def assumeCond (label : String) (c : Expression.Expr) (md : MetaData Expression) :
    ForkM Unit := fun _ st =>
  let c := st.memo.rewrite c
  if (LExpr.isTrue _ c && !isAbstractionMarker label) ||
      st.pc.any (fun (l, d, _) => l == label && d.beqIgnoringMetadata c) then [(.ok (), st)]
  else [(.ok (), { st with pc := (label, c, md) :: st.pc })]

/-- Evaluate an event's condition at the configured simplification fuel. -/
def evalCond (arg : REventArg Expression (Lambda.Factory CoreLParams)) : ForkM Expression.Expr :=
  fun cfg st =>
  match symEval cfg arg.factory arg.store arg.expr with
  | some c => [(.ok c, st)]
  | none =>
    [(.stop (.interrupted (symEvalFailure cfg.pre arg.store arg.expr)), st)]

/-- Record an obligation on the current path. -/
def record (kind : OblKind) (arg : REventArg Expression (Lambda.Factory CoreLParams))
    (c : Expression.Expr) : ForkM Unit :=
  fun cfg st =>
    let varsAt := if !cfg.recordVarsAt then [] else
      st.types.keys.filterMap fun x => match arg.store x with
        | some (.read _ s _) => if isSymName cfg.pre s then some (x, s) else none
        | _ => none
    [(.ok (), { st with segment := { kind, label := arg.label, pc := st.pc, cond := c,
                                     md := arg.metadata, choices := st.choices,
                                     merged := st.merged, defs := st.defs,
                                     varsAt } :: st.segment })]

/-- `ForkM`'s effects, for the symbolic language data of configuration `c` (the effects interface
    is indexed by the language data). `choose` names its symbol after `name`, the variable it
    draws a value for (`""` for none: a nondeterministic guard). Pass explicitly (`letI`). -/
@[reducible] def forkEffects (c : ExploreCfg) (name : String := "") :
    @InterpEffects Expression (symLang c) ForkM :=
  letI := symLang c
  {
    choose _ _ ty := fun cfg st =>
      match ty.toMonoType? with
      | some mty =>
        let x := mkSym cfg.pre st.next mty name
        [(.ok x, { st with next := st.next + 1, choices := .sym x :: st.choices })]
      | none => [(.stop .illTypedValue, st)]
    emit ev := match ev with
      | .assume arg => do assumeCond arg.label (← evalCond arg) arg.metadata
      | .assert arg => do record .assert arg (← evalCond arg)
      -- A check-only assertion is an obligation like an assertion.
      | .check arg => do record .assert arg (← evalCond arg)
      | .cover arg => do record .cover arg (← evalCond arg)
    branch _ _ g := fun _ st =>
      -- Over the path's named values (`Memo.rewrite`), bound once: a merge checks the two
      -- entries by pointer (`isNegationOf`).
      let g := st.memo.rewrite g
      if pcContains (pcExprs st.pc) g then [(.ok true, st)]
      else if pcRefutes (pcExprs st.pc) g then [(.ok false, st)]
      else
        -- A fork gives one outcome the guard and the other its negation, as path-condition
        -- entries labeled `<label_ite_cond_true: g>` and `<label_ite_cond_false: !(g)>` over the
        -- evaluated guard; obligations keep these labels. Both outcomes copy the rest of the
        -- path state, which is safe because nothing has been recorded yet in this step: `if`
        -- and loops branch before anything else, and the explorer starts each step with an empty
        -- `segment`.
        let lt := toString f!"<label_ite_cond_true: {g.eraseTypes}>"
        let lf := toString f!"<label_ite_cond_false: !({g.eraseTypes})>"
        [(.ok true, { st with pc := (lt, g, #[]) :: st.pc }),
         (.ok false, { st with pc := (lf, negate g, #[]) :: st.pc })] }

/-! ## The command stepper -/

/-- The variable a base command draws a nondeterministic value for (`x := *`, or `var x` without
    a value), else `""`. -/
def havocName : Imperative.Cmd Expression → String
  | .init x _ .nondet _ | .set x .nondet _ => x.name
  | _ => ""

/-- Whether the tree of `e` has at most `n` nodes, counting every constructor (a quantifier's
    trigger too). Visits at most `n + 1` nodes, so it costs no more than `n` however large `e`
    is. -/
def sizeAtMost (n : Nat) (e : Expression.Expr) : Bool := (go e n).isSome
where
  /-- The budget left after counting the nodes of `e` against `b`, if they fit. -/
  go : Expression.Expr → Nat → Option Nat
    | _, 0 => none
    | .abs _ _ _ e, b + 1 => go e b
    | .quant _ _ _ _ tr e, b + 1 => go tr b >>= go e
    | .app _ f a, b + 1 => go f b >>= go a
    | .ite _ c t f, b + 1 => go c b >>= go t >>= go f
    | .eq _ x y, b + 1 => go x b >>= go y
    | _, b + 1 => some b

/-- The variable a base command assigns a deterministic value to (`x := e`, or `var x := e`), if
    any. -/
def detAssigned : Imperative.Cmd Expression → Option CoreIdent
  | .init x _ (.det _) _ | .set x (.det _) _ => some x
  | _ => none

/-- Name the value `v` just assigned to variable `x`, when its tree has more than
    `ExploreCfg.nameAbove` nodes and the path recorded `x`'s declared type `ty`
    (`PathState.types`), not a type containing a function type: return the symbol of type `ty`
    the path already defined as a value equal to `v` up to metadata (`PathState.memo`), if any,
    leaving the state as it is; else the fresh symbol `t := mkSym cfg.pre st.next ty x`, moving
    the counter on and adding the definition of `t` as `v` (`Def`) to the path's definitions
    and its memo. Otherwise return `v`. Every later expression that reads `x` then mentions the
    symbol, so a value that copies itself (`r := r + r`) stays small, as does its obligation,
    and two variables given equal values read one symbol, so a comparison of them folds. Leaves
    the path condition as it is. -/
-- TODO: prove that naming preserves meaning: every model of the path condition extends, giving
-- `t` its definition's value, to one under which the named store denotes what the unnamed one
-- does (the join case's debt, `nameJoinValues`).
def nameValue (x : CoreIdent) (v : Expression.Expr) : ForkM Expression.Expr := fun cfg st =>
  match st.types[x]? with
  | some ty =>
    if ty.containsArrow || sizeAtMost cfg.nameAbove v then [(.ok v, st)]
    else match st.memo.find? ty v with
    | some t => [(.ok t, st)]
    | none =>
      let t := mkSym cfg.pre st.next ty x.name
      [(.ok t, { st with next := st.next + 1,
                         defs := { sym := t, value := v, idx := st.next } :: st.defs,
                         memo := st.memo.insert ty v t })]
  | none => [(.ok v, st)]

/-- One base command through the engine's generic stepper, with `choose` naming its symbol
    after the variable the command havocs (`havocName`); then a deterministic assignment's value
    is named if it is large (`nameValue`). Naming is part of the step, so the explorer places
    the step's outcomes as they are. -/
def stepBase (cfg : ExploreCfg) (fuel : Nat) (env : @IEnv Expression (symLang cfg))
    (base : Imperative.Cmd Expression) : ForkM (@IStore Expression (symLang cfg)) :=
  letI := symLang cfg
  letI := forkEffects cfg (havocName base)
  do
    let store ← stepBaseCmdStore fuel env.factory env.store base
    match detAssigned base with
    | some x =>
      match store.get x with
      | some v => return store.update x (← nameValue x v)
      | none => return store
    | none => return store

/-- Steps Core commands under `symLang cfg`: base commands through the engine's generic stepper
    (`stepBase`). A call stops its path: the pipeline eliminates calls first
    (`symExecRequires`). -/
def symStepCmd (cfg : ExploreCfg) : @StepCmdM Expression (symLang cfg) Command ForkM :=
  letI := symLang cfg
  fun fuel env cmd =>
    match cmd with
    | .cmd base => do
      let store ← stepBase cfg fuel env base
      return .terminal { env with store }
    | .call _ _ _ _ => throw (.interrupted "call (eliminate calls first)")

end -- public section

end Core.SymExec
