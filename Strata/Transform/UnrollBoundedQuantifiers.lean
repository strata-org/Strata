/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.PipelinePhase
public import Strata.Languages.Core.Function
public import Strata.Languages.Core.Factory
import Strata.Transform.FoldConnectives
import all Strata.DL.Imperative.Stmt
import all Strata.DL.Lambda.LExprEval
import all Strata.DL.Lambda.IntBoolFactory
import all Strata.DL.Lambda.Factory

/-! # Unrolling of bounded index quantifiers

Runs after symbolic evaluation. A quantifier whose guard confines its binder to
the indices below a bound of known integer value becomes the conjunction (`∀`) or
disjunction (`∃`) of its instances over that range, each instance substituting
only the index and keeping the guard:

    ∀ i. (0 ≤ i < n) → body    ↦    ⋀_{k<n} (0 ≤ k < n) → body[i ↦ k]

A bound's value is read off the bound itself when it is a literal or evaluates to
one, and otherwise from an equation in scope pinning it. Instances are reduced
afterwards, which discharges the lower bound, resolves nested bounds and drops
branches that cannot hold; the rest of the body stays symbolic. A quantifier
whose bound has no known value is left in place.

The rewrite preserves models in every model of Core's factory. An element fact
resolves only the selector term it states, operator included: a fact about
`Sequence.select` does not resolve `Sequence.select!`, nor the reverse. The factory
equates the two at every argument, through the agreement axiom `Sequence.select`
carries, so a goal that needs the other selector is left to the solver, which can
derive it. In the default pipeline `seqTotalize` runs earlier and rewrites
`Sequence.select` to `Sequence.select!`, so only a custom pipeline that skips it
gives this pass the checked selector. -/

namespace Core.UnrollBoundedQuantifiers

open Lambda Imperative
open FoldConnectives (boolOpOf? conjuncts foldConnectives)

def selectName : String := seqSelectFunc.name.name
def selectBangName : String := seqSelectUnsafeFunc.name.name
def ltName : String := (intLtFunc (T := CoreLParams)).name.name
def leName : String := (intLeFunc (T := CoreLParams)).name.name
def geName : String := (intGeFunc (T := CoreLParams)).name.name
def gtName : String := (intGtFunc (T := CoreLParams)).name.name
def negName : String := (intNegFunc (T := CoreLParams)).name.name

/-- The function the op named `n` denotes in `F`: the one its factory entry is marked a copy of
    (`FuncAttr.monoCopyOf`), or `n` itself. Monomorphization copies `Sequence.select!` into the
    factory, so the selectors' copies are recognized through this; a user function named like
    a copy carries no mark and is read as written. The connectives are recognized by
    `FoldConnectives.boolOpOf?`. The integer comparisons and negation are monomorphic and never
    copied, so they are recognized by their exact names. -/
def baseName (F : @Lambda.Factory CoreLParams) (n : String) : String :=
  ((F[n]?).bind (Strata.DL.Util.FuncAttr.findMonoCopyOf ·.attr)).getD n

/-! ## Caps

Four numbers bound the term the pass emits. The values are arbitrary, and a program
may well state a count above one of them. Hitting a cap leaves that quantifier in
place, but the instances of the enclosing levels have been expanded and reduced by
then, so the work of reaching the cap is already spent. -/

/-- Skip any fold of more than this many instances of one quantifier. -/
def unrollBinderCap : Nat := 64

/-- Skip any fold whose running `∏Nᵢ` would exceed this: nested folds multiply,
    so narrow ranges can still combine into a term too large to emit. -/
def unrollProductCap : Nat := 65536

/-- Nesting depth budget for the fold; a self-referential element fact can cycle
    without changing `∏Nᵢ`. -/
def unrollDepthCap : Nat := 64

/-- Iteration cap for the term normalizer, which otherwise stops once the term
    stops changing. -/
def normIterCap : Nat := 64

/-! ## Value facts (`t == N`)

An equation pinning a term to an integer literal. A quantifier's bound is looked
up here: `length(s) == 3` in scope is what makes `i < length(s)` countable. -/

abbrev IntFactEnv := List (LExpr CoreLParams.mono × Nat)

/-- `(t, N)` if `e` equates the term `t` with the non-negative integer literal `N`. -/
def intFactOf? : LExpr CoreLParams.mono → Option (LExpr CoreLParams.mono × Nat)
  | .eq _ lhs (.const _ (.intConst n)) => if n ≥ 0 then some (lhs, n.toNat) else none
  | .eq _ (.const _ (.intConst n)) rhs => if n ≥ 0 then some (rhs, n.toNat) else none
  | _ => none

mutual
/-- The value facts `s` states unconditionally, so the ones that hold of every
    goal after `s` in its block. -/
def collectAssumeIntFacts (s : Statement) : IntFactEnv :=
  match s with
  | .cmd (.cmd (.assume _ e _)) => (intFactOf? e).elim [] (fun p => [p])
  | .cmd _ => []
  | .block _ ss _ => collectAssumeIntFactsBlock ss
  | .ite _ _ _ _ => []
  | .loop _ _ _ _ _ => []
  | .exit _ _ => []
  termination_by structural s

def collectAssumeIntFactsBlock (ss : List Statement) : IntFactEnv :=
  match ss with
  | [] => []
  | s :: rest => collectAssumeIntFacts s ++ collectAssumeIntFactsBlock rest
  termination_by structural ss
end

/-- The value facts the factory's axioms state, such as the `length(empty()) == 0`
    that `Sequence.empty` carries. Monomorphization has already instantiated these
    axioms at their concrete types in the copies it adds, so their subjects are the terms a
    program's own occurrences compare equal to. The axioms of the polymorphic originals it
    keeps hold at every instance, and match a program term only when a later pass writes the
    built-in itself. -/
def factoryIntFactEnv (F : @Lambda.Factory CoreLParams) : IntFactEnv :=
  F.toArray.toList.flatMap (fun f => f.axioms.filterMap intFactOf?)

/-- The value an assumption in scope pins for `t`, if one does. Terms are compared
    as written, ignoring source locations, so a term that only names its value
    after reduction has to be normalized first. -/
def resolveIntFact (env : IntFactEnv) (t : LExpr CoreLParams.mono) : Option Nat :=
  (env.find? (fun (t', _) => t'.beqIgnoringMetadata t)).map Prod.snd

/-! ## Element facts (`select!(s,k) == elem`)

An equation pinning the element at a literal index of a sequence. Substituting the
element in is what lets an instance of the fold reduce, and what reaches a length
stated of a nested sequence: `length(select!(s,k))` names no value until
`select!(s,k)` is replaced by the element it is pinned to. -/

/-- Element facts: a selector term at a literal index and the element it equals. -/
abbrev SelectEnv := List (LExpr CoreLParams.mono × LExpr CoreLParams.mono)

/-- Is `e` `select(s, literal k)` or `select!(s, literal k)` with `k ≥ 0`? -/
def isLiteralSelect (F : @Lambda.Factory CoreLParams) : LExpr CoreLParams.mono → Bool
  | .app _ (.app _ (.op _ o _) _) (.const _ (.intConst k)) =>
    let bn := baseName F o.name
    (bn == selectName || bn == selectBangName) && k ≥ 0
  | _ => false

/-- `(t, elem)` if `e` states that the selector term `t` equals `elem`, with either
    side of the equation carrying the selector. -/
def selectFactOf? (F : @Lambda.Factory CoreLParams) : LExpr CoreLParams.mono →
    Option (LExpr CoreLParams.mono × LExpr CoreLParams.mono)
  | .eq _ lhs rhs =>
    if isLiteralSelect F lhs then some (lhs, rhs)
    else if isLiteralSelect F rhs then some (rhs, lhs)
    else none
  | _ => none

mutual
/-- The element facts `s` states unconditionally. -/
def collectAssumeSelectFacts (F : @Lambda.Factory CoreLParams) (s : Statement) : SelectEnv :=
  match s with
  | .cmd (.cmd (.assume _ e _)) => (selectFactOf? F e).elim [] (fun p => [p])
  | .cmd _ => []
  | .block _ ss _ => collectAssumeSelectFactsBlock F ss
  | .ite _ _ _ _ => []
  | .loop _ _ _ _ _ => []
  | .exit _ _ => []
  termination_by structural s

def collectAssumeSelectFactsBlock (F : @Lambda.Factory CoreLParams) (ss : List Statement) :
    SelectEnv :=
  match ss with
  | [] => []
  | s :: rest => collectAssumeSelectFacts F s ++ collectAssumeSelectFactsBlock F rest
  termination_by structural ss
end

/-- The element an assumption in scope pins for the selector term `t`, if one does.
    Terms are compared ignoring source locations, but otherwise as written —
    operator and annotation included, so a fact about `select` does not resolve
    `select!`, nor the reverse. -/
def resolveSelect (env : SelectEnv) (t : LExpr CoreLParams.mono) :
    Option (LExpr CoreLParams.mono) :=
  (env.find? (fun (t', _) => t'.beqIgnoringMetadata t)).map Prod.snd

/-- Replace pinned `select[!](s, literal k)` by its element, top-down. The element
    substituted in is not rescanned, so a fact stating an element in terms of a
    selector on the same sequence cannot substitute without end. -/
def normalizeSelects (F : @Lambda.Factory CoreLParams) (env : SelectEnv) (e : LExpr CoreLParams.mono) :
    LExpr CoreLParams.mono :=
  if isLiteralSelect F e then
    match resolveSelect env e with
    | some elem => elem
    | none =>
      match e with
      | .app m f a => .app m (normalizeSelects F env f) (normalizeSelects F env a)
      | _ => e
  else
    match e with
    | .app m f a => .app m (normalizeSelects F env f) (normalizeSelects F env a)
    | .abs m n t b => .abs m n t (normalizeSelects F env b)
    | .quant m qk n t tr b => .quant m qk n t tr (normalizeSelects F env b)
    | .ite m c t f => .ite m (normalizeSelects F env c) (normalizeSelects F env t) (normalizeSelects F env f)
    | .eq m a b => .eq m (normalizeSelects F env a) (normalizeSelects F env b)
    | other => other

/-! ## Definitional reduction

`LExpr.eval`, with the program's datatype functions in the factory, does the
selector/tester/`=`/`ite` reduction. It is opaque on quantifiers: it stops at the
first binder it meets, so it is run per instance and handed the largest
quantifier-free subterms rather than the whole term. -/

/-- Fuel for one `eval` call. Searching for a fuel that reaches a value would
    diverge on an expression that never reduces to one. -/
def evalFuel : Nat := 200

def emptyEnv : Lambda.Env CoreLParams := Lambda.Env.mk (fun _ => none)

/-- Definitional reduction of `e`. Equivalence-preserving, so running out of fuel
    leaves a partly reduced term equal to `e` rather than a wrong one. -/
def evalTerm (F : @Lambda.Factory CoreLParams) (e : LExpr CoreLParams.mono) :
    LExpr CoreLParams.mono :=
  foldConnectives (Lambda.LExpr.eval evalFuel F emptyEnv e).fst

/-- The facts a goal may be rewritten with, and the factory reduction runs in. -/
structure UEnv where
  ints : IntFactEnv
  sel : SelectEnv
  F : @Lambda.Factory CoreLParams

/-- The scope in force after `s`, given the scope before it. What `s` states goes
    first, so between sibling statements the later fact wins the lookup, and within
    one nested block the earlier one does; which of two disagreeing facts wins does
    not matter, since a path stating both makes the obligation vacuous. -/
def extendUEnv (env : UEnv) (s : Statement) : UEnv :=
  { env with ints := collectAssumeIntFacts s ++ env.ints,
             sel := collectAssumeSelectFacts env.F s ++ env.sel }

/-! ## Term normalization -/

/-- Normalize a term for lookup: alternate element substitution with definitional
    reduction to a fixpoint. -/
def normTerm (env : UEnv) (fuel : Nat) (e : LExpr CoreLParams.mono) :
    LExpr CoreLParams.mono :=
  let e1 := evalTerm env.F (normalizeSelects env.F env.sel e)
  if e1.beqIgnoringMetadata e || fuel == 0 then e1 else normTerm env (fuel - 1) e1
  termination_by fuel
  decreasing_by
    rename_i hguard
    simp only [Bool.or_eq_true, Nat.beq_eq_true_eq, not_or] at hguard
    omega

/-! ## Counters

The traversal is pure, so it accumulates counters and the pipeline phase records
them once. They count what the traversal attempted rather than obligations, so one
declined obligation can report a cap per instance of the levels above it. -/

/-- The binder types `ineligible` is reported per. Only `int` is folded today; the
    rest say what a wider fold would have to reach, and `other` can be split — into
    maps or sequences, say — when it is. -/
inductive BinderKind where
  | int | bool | bitvec | other
  deriving DecidableEq

def BinderKind.all : List BinderKind := [.int, .bool, .bitvec, .other]

/-- The kind a binder's type falls under. -/
def BinderKind.ofTy : Option LMonoTy → BinderKind
  | some .int => .int
  | some .bool => .bool
  | some (.bitvec _) => .bitvec
  | _ => .other

instance : ToString BinderKind where
  toString
    | .int => "int"
    | .bool => "bool"
    | .bitvec => "bitvec"
    | .other => "other"

inductive Stats where
  /-- Bounded index quantifiers replaced by a `⋀/⋁_{k<N}` fold of their instances. -/
  | unrolled
  /-- Folds thrown away rather than emitted, either because a fold's instances still
      hold a quantifier or because the whole obligation was restored. -/
  | reverted
  /-- Bounded index quantifiers left in place because a bound's value is
      unknown. -/
  | unresolved
  /-- Quantifiers left in place because their guard states no range the pass
      recognizes, so no count was sought, reported per binder kind. -/
  | ineligible (k : BinderKind)
  /-- Folds declined because one quantifier's count exceeds `unrollBinderCap`, or
      because `∏Nᵢ` would exceed `unrollProductCap`. -/
  | capped
  /-- Folds declined because `unrollDepthCap` fuel ran out. -/
  | depthExhausted
  deriving DecidableEq

instance : ToString Stats where
  toString s :=
    let name := match s with
      | .unrolled => "unrolled"
      | .reverted => "reverted"
      | .unresolved => "unresolved"
      | .ineligible k => s!"ineligible.{k}"
      | .capped => "capped"
      | .depthExhausted => "depthExhausted"
    s!"UnrollBoundedQuantifiers.{name}"

/-- Every counter the pass reports. -/
def Stats.all : List Stats :=
  [.unrolled, .reverted, .unresolved, .capped, .depthExhausted]
    ++ BinderKind.all.map Stats.ineligible

/-- Counters for one run, zero everywhere by default. -/
structure Counts where
  get : Stats → Nat := fun _ => 0

instance : Add Counts where
  add c1 c2 := { get := fun s => c1.get s + c2.get s }

/-- One occurrence of `s`. -/
def Counts.one (s : Stats) : Counts :=
  { get := fun t => if t = s then 1 else 0 }

/-- Move a traversal's folds into `reverted`: its result is being thrown away. The
    counters for quantifiers left in place carry over, since throwing the result
    away restores exactly the quantifiers they describe. -/
def Counts.discardFolds (c : Counts) : Counts :=
  { get := fun s =>
      match s with
      | .unrolled => 0
      | .reverted => c.get .reverted + c.get .unrolled
      | s => c.get s }

/-- Split a traversal's `(result, counts)` pairs into the results and their sum. -/
def unzipCounts {α : Type} (rs : List (α × Counts)) : List α × Counts :=
  (rs.map Prod.fst, rs.foldl (fun acc r => acc + r.snd) {})

/-- The integer value of `t`: the literal it is, else the value a fact in `env`
    states of it, each tried on `t` as written and on its normal form. A term that
    mentions a bound variable has none: the facts are closed, and `eval` contracts a
    redex with `subst`, which does not lift bound variables. -/
def resolveIntValue (env : UEnv) (t : LExpr CoreLParams.mono) : Option Int :=
  let valueOf : LExpr CoreLParams.mono → Option Int := fun u =>
    match u with
    | .const _ (.intConst n) => some n
    | _ => (resolveIntFact env.ints u).map Int.ofNat
  if t.lcAt 0 then
    match valueOf t with
    | some n => some n
    | none => valueOf (normTerm env normIterCap t)
  else none

/-! ## Eligibility: which quantifiers range over `[0, n)`

Replacing `∀ i. body` by `⋀_{k<n} body[i ↦ k]` keeps the same models only when
every index outside `[0, n)` already makes the body true, and dually false for
`∃`. A guard conjunct `0 ≤ i` beside a conjunct `i < ub` establishes that. -/

/-- Operands of `e` when it applies the binary op named `name`. -/
def binOpArgs? (name : String) : LExpr CoreLParams.mono →
    Option (LExpr CoreLParams.mono × LExpr CoreLParams.mono)
  | .app _ (.app _ (.op _ o _) x) y =>
    if o.name == name then some (x, y) else none
  | _ => none

/-- Conjuncts of the antecedents along `e`'s implication chain, empty if `e` is
    not an implication. `G₁ → G₂ → R` restricts an index exactly as
    `G₁ ∧ G₂ → R` does. -/
def antecedentConjuncts : LExpr CoreLParams.mono → List (LExpr CoreLParams.mono)
  | .app _ (.app _ (.op _ o _) g) r =>
    if boolOpOf? o.name == some .Implies then
      conjuncts g ++ antecedentConjuncts r
    else []
  | _ => []

/-- Conjuncts of a quantifier body that can restrict its binder's range: for `∀`
    the antecedents of the body's implication chain, for `∃` the body's own
    conjuncts. Nothing here descends through `.quant` or `.abs`, so `.bvar 0` in a
    conjunct returned is the quantifier's own binder. -/
def guardConjuncts (qk : QuantifierKind) (body : LExpr CoreLParams.mono) :
    List (LExpr CoreLParams.mono) :=
  match qk with
  | .all => antecedentConjuncts body
  | .exist => conjuncts body

/-- The term bounding the binder above, if `e` is such a bound, and whether the
    bound is strict: `binder < ub` is, `binder ≤ ub` is not. -/
def upperBound? (e : LExpr CoreLParams.mono) :
    Option (LExpr CoreLParams.mono × Bool) :=
  match binOpArgs? ltName e with
  | some (.bvar _ 0, ub) => some (ub, true)
  | _ =>
    match binOpArgs? leName e with
    | some (.bvar _ 0, ub) => some (ub, false)
    | _ => none

/-- The integer `e` denotes, if it is a literal. A negative one is written
    `Int.Neg` of a literal, there being no negative literal in the surface syntax. -/
def intLiteral? : LExpr CoreLParams.mono → Option Int
  | .const _ (.intConst c) => some c
  | .app _ (.op _ o _) (.const _ (.intConst c)) =>
    if o.name == negName then some (-c) else none
  | _ => none

/-- Does `e` bound the binder below by a literal, admitting no negative index? The
    binder must be the subject: `0 ≤ length(s)` constrains no index, yet has the same
    shape. A strict bound admits from `c + 1`, so `-1` is the least literal it takes. -/
def isLowerBounded (e : LExpr CoreLParams.mono) : Bool :=
  match binOpArgs? leName e, binOpArgs? geName e,
        binOpArgs? ltName e, binOpArgs? gtName e with
  | some (lo, .bvar _ 0), _, _, _ => (intLiteral? lo).any (fun c => decide (0 ≤ c))
  | _, some (.bvar _ 0, lo), _, _ => (intLiteral? lo).any (fun c => decide (0 ≤ c))
  | _, _, some (lo, .bvar _ 0), _ => (intLiteral? lo).any (fun c => decide (-1 ≤ c))
  | _, _, _, some (.bvar _ 0, lo) => (intLiteral? lo).any (fun c => decide (-1 ≤ c))
  | _, _, _, _ => false

/-- The upper bounds a quantifier's guard places on its binder, in the order the
    guard states them, for a guard that also bounds the binder below by a
    non-negative literal; empty otherwise. -/
def rangeUBs (qk : QuantifierKind) (body : LExpr CoreLParams.mono) :
    List (LExpr CoreLParams.mono × Bool) :=
  let gs := guardConjuncts qk body
  if gs.any isLowerBounded then gs.filterMap upperBound? else []

/-- Does the pass attempt a fold on a quantifier of this kind and body? -/
def attemptsFold (qk : QuantifierKind) (body : LExpr CoreLParams.mono) : Bool :=
  !(rangeUBs qk body).isEmpty

/-- How many indices, counting from zero, a bound of this strictness admits:
    `[0, ub)` for a strict bound and `[0, ub]` for a non-strict one. -/
def indexCount (ub : Int) (strict : Bool) : Nat :=
  let hi := if strict then ub else ub + 1
  if hi ≤ 0 then 0 else hi.toNat

/-- The number of instances a quantifier bounded above by `ub` has, when `ub`'s
    value is known. The count can exceed the binder's true range, since a guard
    stating several upper bounds is read from whichever one resolves rather than
    from the least; that only costs term size, because every instance keeps the
    guard and so an instance outside the range holds vacuously. An undercount would
    instead drop instances and weaken the goal, so a count is only ever read off a
    bound whose value a fact states outright. -/
def resolveCount (env : UEnv) (ub : LExpr CoreLParams.mono) (strict : Bool) :
    Option Nat :=
  (resolveIntValue env ub).map (indexCount · strict)

/-- Whether `e` holds a quantifier anywhere, of any kind. -/
def containsQuant : LExpr CoreLParams.mono → Bool
  | .quant _ _ _ _ _ _ => true
  | .app _ f a => containsQuant f || containsQuant a
  | .abs _ _ _ b => containsQuant b
  | .ite _ c t f => containsQuant c || containsQuant t || containsQuant f
  | .eq _ a b => containsQuant a || containsQuant b
  | _ => false

/-- Does `e` reference any of the `depth` binders enclosing it? -/
def refsEnclosing (depth : Nat) (e : LExpr CoreLParams.mono) : Bool :=
  (List.range depth).any (fun i => LExpr.bvarUsed i e)

/-- Reduce the maximal subterms `eval` can act on: quantifier-free, and closed with
    respect to the enclosing binders, since `eval` contracts a redex with `subst`,
    which does not lift bound variables and would capture such a subterm. -/
def reduceUnderBinders (env : UEnv) (depth : Nat) (e : LExpr CoreLParams.mono) :
    LExpr CoreLParams.mono :=
  if !containsQuant e && !refsEnclosing depth e then evalTerm env.F e
  else
    match e with
    | .quant m k n t tr b => .quant m k n t tr (reduceUnderBinders env (depth + 1) b)
    | .abs m n t b => .abs m n t (reduceUnderBinders env (depth + 1) b)
    | .app m f a => .app m (reduceUnderBinders env depth f) (reduceUnderBinders env depth a)
    | .ite m c t f =>
      .ite m (reduceUnderBinders env depth c) (reduceUnderBinders env depth t)
        (reduceUnderBinders env depth f)
    | .eq m a b => .eq m (reduceUnderBinders env depth a) (reduceUnderBinders env depth b)
    | other => other

/-- Resolve the elements a literal index pins, then reduce. -/
def reduceInstance (env : UEnv) (depth : Nat) (e : LExpr CoreLParams.mono) :
    LExpr CoreLParams.mono :=
  foldConnectives (reduceUnderBinders env depth (normalizeSelects env.F env.sel e))

/-- Conjoin (`.all`) or disjoin (`.exist`) the instances. No instances leaves the
    connective's unit, which is the quantifier's value over an empty range. -/
def combineFold (qk : QuantifierKind) (ts : List (LExpr CoreLParams.mono)) :
    LExpr CoreLParams.mono :=
  match qk with
  | .all => ts.foldr (fun t acc =>
      .app coreLoc (.app coreLoc (boolAndFunc (T := CoreLParams)).opExpr t) acc)
      (.const coreLoc (.boolConst true))
  | .exist => ts.foldr (fun t acc =>
      .app coreLoc (.app coreLoc (boolOrFunc (T := CoreLParams)).opExpr t) acc)
      (.const coreLoc (.boolConst false))

/-- Replace each bounded index quantifier whose count resolves by `⋀/⋁_{k<n}` of
    the index-substituted body, recursing into the instances for nested
    quantifiers, and return the rewritten term with the counters accumulated. A
    quantifier stays in place where its count does not resolve or where a cap or
    `fuel` stops the fold. `depth` is the number of binders `e` sits under, which
    the per-instance reduction needs to recognize a bound variable of an enclosing
    quantifier.

    A quantifier that stays in place has its trigger rewritten along with its body,
    and one that is unrolled takes its trigger with it; a trigger is a pattern for
    instantiation, not part of what the formula says. -/
def unrollExpr (env : UEnv) (fuel : Nat) (prod : Nat) (depth : Nat)
    (e : LExpr CoreLParams.mono) : LExpr CoreLParams.mono × Counts :=
  match e with
  | .quant m qk n t tr body =>
    let keep : Unit → LExpr CoreLParams.mono × Counts := fun _ =>
      let (tr', ctr) := unrollExpr env fuel prod (depth + 1) tr
      let (body', cbody) := unrollExpr env fuel prod (depth + 1) body
      (.quant m qk n t tr' body', ctr + cbody)
    let ubs := rangeUBs qk body
    if ubs.isEmpty then
      let (kept, ckept) := keep ()
      (kept, ckept + Counts.one (.ineligible (BinderKind.ofTy t)))
    else
      match ubs.findSome? (fun (ub, strict) => resolveCount env ub strict) with
      | some cnt =>
        if cnt > unrollBinderCap || prod * cnt > unrollProductCap then
          (e, Counts.one .capped)
        else
          match fuel with
          | 0 => (e, Counts.one .depthExhausted)
          | fuel' + 1 =>
            -- `betaReduce` discharges this binder and lowers the enclosing ones,
            -- so an instance sits under the same `depth` binders as the quantifier.
            let (instances, cinst) := unzipCounts ((List.range cnt).map (fun k =>
              unrollExpr env fuel' (prod * cnt) depth
                (reduceInstance env depth
                  (LExpr.betaReduce (.const coreLoc (.intConst (Int.ofNat k))) body))))
            let folded := foldConnectives (combineFold qk instances)
            -- Stricter than the per-obligation rule: an instance copies what is inside it.
            if containsQuant folded then (e, cinst.discardFolds + Counts.one .reverted)
            else (folded, cinst + Counts.one .unrolled)
      | none =>
        let (kept, ckept) := keep ()
        (kept, ckept + Counts.one .unresolved)
  | .app m f a =>
    let (f', cf) := unrollExpr env fuel prod depth f
    let (a', ca) := unrollExpr env fuel prod depth a
    (.app m f' a', cf + ca)
  | .abs m n t b =>
    let (b', cb) := unrollExpr env fuel prod (depth + 1) b
    (.abs m n t b', cb)
  | .ite m c t f =>
    let (c', cc) := unrollExpr env fuel prod depth c
    let (t', ct) := unrollExpr env fuel prod depth t
    let (f', cf) := unrollExpr env fuel prod depth f
    (.ite m c' t' f', cc + ct + cf)
  | .eq m a b =>
    let (a', ca) := unrollExpr env fuel prod depth a
    let (b', cb) := unrollExpr env fuel prod depth b
    (.eq m a' b', ca + cb)
  | other => (other, {})
  -- The structural branches keep `fuel`, so the lexicographic pair is needed.
  termination_by (fuel, e)

/-- Is any quantifier the pass attempts a fold on still standing? This also covers
    the ones a cap declined, whose counts do resolve. -/
def hasBoundedQuant : LExpr CoreLParams.mono → Bool
  | .quant _ qk _ _ tr body =>
    attemptsFold qk body || hasBoundedQuant tr || hasBoundedQuant body
  | .app _ f a => hasBoundedQuant f || hasBoundedQuant a
  | .abs _ _ _ b => hasBoundedQuant b
  | .ite _ c t f => hasBoundedQuant c || hasBoundedQuant t || hasBoundedQuant f
  | .eq _ a b => hasBoundedQuant a || hasBoundedQuant b
  | _ => false

/-- All or nothing per obligation: the goal returned is either fully unrolled or the
    one that arrived. A quantifier the pass never attempted is no obstacle. Part fold
    and part quantifier can be harder to refute than either whole form, at the price
    of the folds of a resolvable quantifier beside an unresolvable one. -/
def processExpr (env : UEnv) (e : LExpr CoreLParams.mono) :
    LExpr CoreLParams.mono × Counts :=
  let (e', counts) := unrollExpr env unrollDepthCap 1 0 e
  if hasBoundedQuant e' then (e, counts.discardFolds) else (e', counts)

/-- Goals only: `assert` and `cover` are rewritten, and every other command is
    returned as it stands. Unrolling an `assume` would state it only of the range a
    resolved count covers rather than of every index. -/
def unrollCmd (env : UEnv) : Command → Command × Counts
  | .cmd (.assert l e md) =>
    let (e', c) := processExpr env e
    (.cmd (.assert l e' md), c)
  | .cmd (.cover l e md) =>
    let (e', c) := processExpr env e
    (.cmd (.cover l e' md), c)
  | c => (c, {})

/-! ## Program traversal

Symbolic evaluation packs each obligation into its own `.ite .nondet` branch beside
the assumptions it was generated under, so reaching the goals means descending into
those branches. An `.ite` contributes no facts of its own and both arms are
traversed in the scope in force before it, which keeps a fact assumed inside one
branch off the goals of every other. -/

mutual
def unrollStmt (env : UEnv) (s : Statement) : Statement × Counts :=
  match s with
  | .cmd c =>
    let (c', cc) := unrollCmd env c
    (.cmd c', cc)
  | .block l ss md =>
    let (ss', css) := unrollBlock env ss
    (.block l ss' md, css)
  | .ite c tss ess md =>
    let (tss', ctss) := unrollBlock env tss
    let (ess', cess) := unrollBlock env ess
    (.ite c tss' ess' md, ctss + cess)
  -- Left alone, along with CFG bodies below: the phase requires `noLoops` and
  -- `noCFGBodies`, so neither shape reaches this traversal.
  | .loop g measure inv body md => (.loop g measure inv body md, {})
  | .exit l md => (.exit l md, {})
  termination_by Imperative.Stmt.sizeOf s

def unrollBlock (env : UEnv) (ss : List Statement) : List Statement × Counts :=
  match ss with
  | [] => ([], {})
  | s :: rest =>
    let (s', cs) := unrollStmt env s
    let (rest', crest) := unrollBlock (extendUEnv env s) rest
    (s' :: rest', cs + crest)
  termination_by Imperative.Block.sizeOf ss
end

/-- `F` with the functions `Lambda.genBlockFactory` generates for the datatype block
    `b`, which the per-instance reduction needs to reduce a selector or a tester. Neither
    call fails on a program that reaches this phase: type checking makes the same two
    calls and rejects a block whose generated names collide. -/
def addBlockFactory (F : @Lambda.Factory CoreLParams) (b : List (LDatatype Unit)) :
    @Lambda.Factory CoreLParams :=
  match Lambda.genBlockFactory (T := CoreLParams) b with
  | .ok bf => (F.addFactory bf).toOption.getD F
  | .error _ => F

/-- What the declarations walked so far give the goals after them: the value and element
    facts of their axioms, newest first, and the factory with their datatype functions
    added. `factoryInts` holds the value facts of the base factory's axioms; the functions
    `genBlockFactory` generates carry no axioms, so adding a datatype block leaves it
    unchanged. -/
structure Scope where
  axiomInts : IntFactEnv
  sel : SelectEnv
  F : @Lambda.Factory CoreLParams
  factoryInts : IntFactEnv

/-- The scope of the first declaration, over the factory `F`. -/
def Scope.init (F : @Lambda.Factory CoreLParams) : Scope :=
  ⟨[], [], F, factoryIntFactEnv F⟩

/-- The facts a goal in scope `sc` is rewritten with. The factory's facts go first, so a
    builtin axiom outranks a program axiom naming the same term — such a program axiom
    contradicts the builtins and makes every goal vacuous. -/
def Scope.env (sc : Scope) : UEnv :=
  ⟨sc.factoryInts ++ sc.axiomInts, sc.sel, sc.F⟩

/-- The scope after `decl`, given the scope before it. -/
def Scope.extend (sc : Scope) (decl : Decl) : Scope :=
  match decl with
  | .ax a _ =>
    { sc with axiomInts := (intFactOf? a.e).elim sc.axiomInts (· :: sc.axiomInts),
              sel := (selectFactOf? sc.F a.e).elim sc.sel (· :: sc.sel) }
  | .type (.data b) _ =>
    { sc with F := addBlockFactory sc.F b }
  | _ => sc

/-- `decl` with its goals unrolled in scope `sc`: a lemma's formula, and the `assert`
    and `cover` conditions of a procedure's structured body, each in the scope of the
    assumptions reaching it. Every other declaration is returned as it stands. -/
def unrollDecl (sc : Scope) (decl : Decl) : Decl × Counts :=
  match decl with
  | .lemma l md =>
    let (e', c) := processExpr sc.env l.e
    (.lemma { l with e := e' } md, c)
  | .proc proc md =>
    match proc.body with
    | .structured ss o =>
      let (ss', css) := unrollBlock sc.env ss
      (.proc { proc with body := .structured ss' o } md, css)
    | .cfg _ _ | .abstract => (decl, {})
  | d => (d, {})

/-- Unroll the bounded index quantifiers of every declaration, over the factory `F`, in
    the scope of the declarations before it: those are the axioms a lemma is checked
    under and an entry of a procedure assumes, and the datatypes its goals may mention.
    Sums the counters over the program. -/
def unrollBoundedQuantifiersProgram (F : @Lambda.Factory CoreLParams) (p : Program) :
    Program × Counts :=
  let (_, rs) := p.decls.foldl (init := (Scope.init F, ([] : List (Decl × Counts))))
    fun (sc, acc) decl => (sc.extend decl, unrollDecl sc decl :: acc)
  let (decls, counts) := unzipCounts rs.reverse
  ({ p with decls := decls }, counts)

end Core.UnrollBoundedQuantifiers

public section

/-- Unroll every bounded index quantifier whose count resolves into `⋀/⋁_{k<n}` by
    pure index substitution. Runs after symbolic evaluation; model-preserving.

    The pass runs in a local copy of the factory with the datatype functions declared
    before each goal added, which the per-instance reduction needs to reduce a selector
    or a tester; the transform state's factory is left as it was.

    `staticSingleAssignment` is what keeps a count true where it is used: were its
    subject reassigned between the `assume` stating it and the goal, the fold would
    range over the old value and drop conjuncts. -/
def Core.unrollBoundedQuantifiersPipelinePhase : Core.PipelinePhase :=
  Core.modelPreservingPipelinePhase "unrollBoundedQuantifiers" (maintainsIdentPrefixes := true)
    -- `hasObligationForm` rules out `block` and `exit`. `collectAssumeIntFacts`
    -- reads an `assume` out of a `block`, which is unsound if an `exit` skips it.
    (requires := factSet![.noCFGBodies, .noLoops, .staticSingleAssignment,
                          .hasObligationForm, .typeAnnotated])
    -- `noBetaRedexes` survives because an instance is the body with a *constant* index
    -- substituted for the bound variable, which cannot put an abstraction in an
    -- application's head; the fold builds applications of operators; and the per-instance
    -- reduction only contracts redexes.
    (preserves := factSet![.noCFGBodies, .noCalls, .noLoops, .noLoopInvariants,
                         .noLoopMeasures, .staticSingleAssignment, .noBetaRedexes,
                         .noPrecondsFromFuncs, .noNondetGuards, .hasObligationForm,
                         .noProcedureContracts,
                         .noPolymorphicProcedures, .noPolymorphicLemmas,
                         .noPolymorphicFunctions, .typeAnnotated, .noInits,
                         .noCFGCycles, .onlySmtStrings, .closedFunctionBodies,
                         .groundFunctionBodies, .typesWellKindedAtDeclared, .opsCoreOrMonotyped,
                         .triggerOpsInTriggers])
    -- `closedFunctionBodies`, `groundFunctionBodies`, `typesWellKindedAtDeclared`,
    -- `opsCoreOrMonotyped` and `triggerOpsInTriggers`, which `stringsToSmt` requires after it,
    -- are declared, not proved, like every fact of this phase. Believed true: an instance is the
    -- quantifier's body with an integer constant for its bound variable, and the fold applies
    -- the Boolean connectives, so the types and operators are those of the body; a quantifier
    -- unrolled takes its trigger with it, and one kept keeps it in place.
    fun prog => do
      let F ← Core.Transform.getFactory
      let (prog', counts) := Core.UnrollBoundedQuantifiers.unrollBoundedQuantifiersProgram F prog
      for s in Core.UnrollBoundedQuantifiers.Stats.all do
        Core.Transform.incrementStat s!"{s}" (counts.get s)
      -- Over-approximates on an obligation whose folds were all reverted, since the
      -- goal is then returned as it arrived while `reverted` counts the attempts.
      return (counts.get .unrolled > 0 || counts.get .reverted > 0, prog')

end -- public section
