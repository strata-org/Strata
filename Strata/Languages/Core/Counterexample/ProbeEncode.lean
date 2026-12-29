/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Counterexample.Model
public import Strata.Languages.Core.Counterexample.Probes
public import Strata.Languages.Core.Counterexample.DivZero
public import Strata.Languages.Core.SMTEncoder
public import Strata.Util.PtrCache

/-! # Probes: asking the solver for the values of applications

A counterexample's replay needs the value of every application its factory cannot evaluate
(`Core.Counterexample.Probes`). A *probe* names one such application of the obligation: a
fresh constant, declared in the SMT-LIB input with one assertion equating it to the
application, and one fresh constant per argument that is not a literal, equated to that
argument. The solver reports their values with the obligation's variables, in the same
`get-value`; a fresh constant equated to a term does not change the satisfiability of the
query.

The applications probed (`probeCandidates`) are those of a function of the factory that is not
a constructor, has no body, and either has no concrete evaluator, or is partial: an integer
division or remainder (`Int.Div`, `Int.Mod`, `Int.DivT`, `Int.ModT` and their `Safe`
variants), a bitvector shift (`Bv<n>.Shl`, `UShr`, `SShr`), or a function evaluated only on
constructor arguments (`evalIfConstr`: datatype selectors and testers). An application is
probed only when it is fully applied at a monomorphic, annotated type with no function-typed
argument or result, and has no bound variable, outside quantifiers and lambdas. Each is
probed once, at most `maxProbes` per obligation, in the order of the obligation's goal, its
definitions and its assumptions. Applications of functions with a body are unfolded, to the depth
`probeUnfoldDepth`, so that an application reached only through a body is probed too.

The table holds the model's value of a probed integer division or remainder by zero too
(`probeTableOf`): the replay reads it there before Lean's (`extendModelDivZero`).
`mayDivideIntByZero` says whether evaluating some expressions may divide an integer by zero, so
that the lift replays without Lean's value only where that can happen.

Key definitions: `ProbeArg`, `Probe`, `ProbeCandidatesCache`, `probeCandidates`,
`probeAssertions`, `probeTableOf`.
-/

namespace Core
open Lambda Strata.SMT

public section

/-- The name prefix of every probe constant. -/
def probePrefix : String := "$__probe."

/-- Whether `name` is a probe constant's name. -/
def isProbeName (name : String) : Bool := name.startsWith probePrefix

/-- The most applications probed per obligation (`probeAssertions`). -/
def maxProbes : Nat := 128

/-- An argument of a probed application: a literal, compared as it is, or a probe constant
    of the argument's type. -/
inductive ProbeArg where
  | lit (e : Expression.Expr)
  | probe (name : String) (ty : LMonoTy) (e : Expression.Expr)

/-- One probed application: the function's name, the probe constant of the application, its
    type, the type annotation of the function at the application, the application, and its
    arguments. -/
structure Probe where
  fn : String
  name : String
  ty : LMonoTy
  opTy : LMonoTy
  app : Expression.Expr
  args : List ProbeArg

/-- The operator and arguments of an application spine. -/
def appSpine : Expression.Expr → Expression.Expr × List Expression.Expr
  | .app _ f a => let (h, as) := appSpine f; (h, as ++ [a])
  | e => (e, [])

/-- Whether an application of the function named `name` of `F` may have no value under the
    replay's factory: `name` is a function of `F` that is not a constructor, has no body, and
    has no concrete evaluator or a partial one (integer division or remainder, a bitvector
    shift, or evaluation on constructor arguments only). -/
def probeable (F : @Lambda.Factory CoreLParams) (name : String) : Bool :=
  match F[name]? with
  | some f =>
    !f.isConstr && f.body.isNone &&
      (f.concreteEval.isNone ||
        ["Int.Div", "Int.Mod", "Int.DivT", "Int.ModT", "Int.SafeDiv", "Int.SafeMod",
          "Int.SafeDivT", "Int.SafeModT"].contains name ||
        (match CoreOp.ofString name with
          | .bv ⟨_, .Shl⟩ | .bv ⟨_, .UShr⟩ | .bv ⟨_, .SShr⟩ => true
          | _ => false) ||
        f.attr.any (· matches .evalIfConstr _))
  | none => false

/-- The probe candidate `e` is, when it is one: an application of a `probeable` function
    of `F`, fully applied at its monomorphic annotation, with no function-typed argument or
    result and no bound variable; the function's name, its annotation, the result type and the
    argument types. -/
def probeCandidate? (F : @Lambda.Factory CoreLParams) (e : Expression.Expr) :
    Option (String × LMonoTy × LMonoTy × List LMonoTy) :=
  match appSpine e with
  | (.op _ o (some ty), args) =>
    let tys := ty.destructArrow
    if probeable F o.name && ty.freeVars.isEmpty && tys.length == args.length + 1 &&
        !tys.any (·.isArrow.isSome) && !args.any (·.hasBVar) then
      some (o.name, ty, tys.getLast!, tys.dropLast)
    else none
  | _ => none

/-- The most candidates collected per obligation (`probeCandidates`). -/
def maxProbeCandidates : Nat := 1024

/-- Probe candidates being collected: in order, each with its function's name, annotation,
    result type and argument types, and an index of the collected applications by hash
    (`probeKey`). -/
structure ProbeCandidates where
  cands : Array (String × LMonoTy × LMonoTy × List LMonoTy × Expression.Expr) := #[]
  seen : Std.HashMap UInt64 (List Expression.Expr) := {}

/-- `cs` with `e` added, when `e` is a candidate (`probeCandidate?`) not yet collected (up to
    metadata and type annotations) and fewer than `maxProbeCandidates` are. -/
def ProbeCandidates.add (F : @Lambda.Factory CoreLParams) (cs : ProbeCandidates)
    (e : Expression.Expr) : ProbeCandidates :=
  if cs.cands.size ≥ maxProbeCandidates then cs else
  match probeCandidate? F e with
  | some (fn, opTy, ty, tys) =>
    let h := LExpr.hashExpr (probeKey e)
    let same := cs.seen.getD h []
    if same.any (probeKey · == probeKey e) then cs
    else { cands := cs.cands.push (fn, opTy, ty, tys, e), seen := cs.seen.insert h (e :: same) }
  | none => cs

/-- The depth to which `probeCandidatesOf` unfolds applications of functions with a body. -/
def probeUnfoldDepth : Nat := 3

/-- The body of the function `e` applies, with its inputs replaced by the arguments, when `e`
    applies a function of `F` with a body to as many arguments, none with a bound variable. -/
def unfoldApp? (F : @Lambda.Factory CoreLParams) (e : Expression.Expr) : Option Expression.Expr :=
  match appSpine e with
  | (.op _ o _, args) => do
    let f ← F[o.name]?
    let body ← f.body
    if f.inputs.length == args.length && !args.any (·.hasBVar) then
      some (body.substFvars (f.inputs.keys.zip args))
    else none
  | _ => none

/-- The probe candidates of `e` and its subexpressions outside binders, outermost first, added
    to `cs`, and those of the bodies of the functions it applies (`unfoldApp?`), to the depth
    `depth`. It returns as soon as `cs` holds `maxProbeCandidates` candidates, before walking
    or unfolding further. -/
partial def probeCandidatesOf (F : @Lambda.Factory CoreLParams) (e : Expression.Expr)
    (cs : ProbeCandidates) (depth : Nat := probeUnfoldDepth) : ProbeCandidates :=
  if cs.cands.size ≥ maxProbeCandidates then cs else
  let go (e : Expression.Expr) (cs : ProbeCandidates) := probeCandidatesOf F e cs depth
  let cs := cs.add F e
  match e with
  | .app .. | .op .. =>
    let (h, args) := appSpine e
    let cs := args.foldl (fun cs a => go a cs) (if args.isEmpty then cs else go h cs)
    match depth, unfoldApp? F e with
    | d + 1, some b => probeCandidatesOf F b cs d
    | _, _ => cs
  | .ite _ c t f => go f (go t (go c cs))
  | .eq _ a b => go b (go a cs)
  | _ => cs

/-- The probe candidates of `e` alone (`probeCandidatesOf`), each with the hash of its
    application up to metadata and type annotations. -/
def exprProbeCandidates (F : @Lambda.Factory CoreLParams) (e : Expression.Expr) :
    Array ((String × LMonoTy × LMonoTy × List LMonoTy × Expression.Expr) × UInt64) :=
  (probeCandidatesOf F e {}).cands.map fun c => (c, LExpr.hashExpr (probeKey c.2.2.2.2))

/-- `exprProbeCandidates`, memoized by the expression's address (see `Strata.PtrCache`), so the
    expressions the obligations of a run share are walked once. -/
abbrev ProbeCandidatesCache (F : @Lambda.Factory CoreLParams) :=
  Strata.PtrCache.PtrCache (exprProbeCandidates F)

/-- `cs` with the candidates `cands` of one expression added, in order: each one not yet
    collected (up to metadata and type annotations), while fewer than `maxProbeCandidates`
    are. -/
def ProbeCandidates.addAll (cs : ProbeCandidates)
    (cands : Array ((String × LMonoTy × LMonoTy × List LMonoTy × Expression.Expr) × UInt64)) :
    ProbeCandidates :=
  cands.foldl (fun cs (c, h) =>
    if cs.cands.size ≥ maxProbeCandidates then cs else
    let same := cs.seen.getD h []
    if same.any (probeKey · == probeKey c.2.2.2.2) then cs
    else { cands := cs.cands.push c, seen := cs.seen.insert h (c.2.2.2.2 :: same) }) cs

/-- The probes of the expressions `es`: each candidate (`exprProbeCandidates`, read through
    the cache), in order, as a `Probe` named `$__probe.i`, its non-literal arguments named
    `$__probe.i.j`. -/
def probeCandidates (F : @Lambda.Factory CoreLParams) (es : List Expression.Expr) :
    StateM (ProbeCandidatesCache F) (List Probe) := do
  let mut cs : ProbeCandidates := {}
  for e in es do
    if cs.cands.size ≥ maxProbeCandidates then break
    let k : Strata.PtrCache.PtrCacheM (exprProbeCandidates F) e :=
      fun c => (⟨exprProbeCandidates F e, rfl⟩, c)
    cs := cs.addAll (← Strata.PtrCache.evalPtrCache e k).output
  return cs.cands.toList.zipIdx.map fun ((fn, opTy, ty, tys, e), i) =>
    let name := s!"{probePrefix}{i}"
    let args := ((appSpine e).2.zip tys).zipIdx.map fun ((a, aty), j) =>
      match a with
      | .const .. => ProbeArg.lit a
      | _ => ProbeArg.probe s!"{name}.{j}" aty a
    { fn, name, ty, opTy, app := e, args }

/-- The constants of a probe: the application's, then its arguments', each with its type and
    the expression it is defined equal to. -/
def Probe.constants (p : Probe) : List (String × LMonoTy × Expression.Expr) :=
  (p.name, p.ty, p.app) :: p.args.filterMap fun
    | .probe n ty e => some (n, ty, e)
    | .lit _ => none

/-- The variables of a probe's constants, as a counterexample model reports them. -/
def Probe.vars (p : Probe) : List (Expression.Ident × LTy) :=
  p.constants.map fun (n, ty, _) => (⟨n, ()⟩, .forAll [] ty)

/-- The most nodes an expression of a probe may have once its definitions are inlined
    (`inlineDefs`). -/
def maxProbeNodes : Nat := 4096

/-- `e` with each free variable that `defs` defines and `declared` does not name replaced by
    its definition, itself rewritten so, to the depth `fuel`; `none` when the result would have
    more nodes than the budget the state holds, which each node of the result spends, so the
    work is bounded by the budget even where definitions share subterms. -/
partial def inlineDefs (defs : Std.HashMap String Expression.Expr) (declared : Std.HashSet String)
    (fuel : Nat) (e : Expression.Expr) : StateT Nat Option Expression.Expr := do
  let budget ← get
  if budget = 0 then failure
  set (budget - 1)
  let go := inlineDefs defs declared fuel
  match e with
  | .read _ x _ =>
    match fuel, defs[x.name]? with
    | n + 1, some d => if declared.contains x.name then pure e else inlineDefs defs declared n d
    | _, _ => pure e
  | .app m f a => return .app m (← go f) (← go a)
  | .ite m c t f => return .ite m (← go c) (← go t) (← go f)
  | .eq m a b => return .eq m (← go a) (← go b)
  | .abs m n ty b => return .abs m n ty (← go b)
  | .quant m k n ty tr b => return .quant m k n ty (← go tr) (← go b)
  | _ => pure e

/-- The functions the expressions `es` apply, and those the bodies of these functions in `F`
    apply, transitively: the functions whose interpretation an axiom over `es` constrains. -/
partial def constrainedFunctions (F : @Lambda.Factory CoreLParams) (es : List Expression.Expr) :
    Std.HashSet String :=
  go (es.flatMap fun e => e.getOps.map (·.name)) {}
where
  go : List String → Std.HashSet String → Std.HashSet String
    | [], acc => acc
    | name :: rest, acc =>
      if acc.contains name then go rest acc else
      let body := ((F[name]?).bind (·.body)).map (·.getOps.map (·.name))
      go (body.getD [] ++ rest) (acc.insert name)

/-- Whether `name` is one of Core's total operators, which every interpretation gives the same
    value at every argument: integer `+`, `-`, `*`, negation and comparisons, the Boolean
    connectives, real `+`, `-`, `*`, negation and comparisons (given their SMT-LIB meaning,
    `Core.RealsAsReal`; real division is partial), string length and concatenation, and the
    bitvector operators other than division, remainder and shifts. -/
def isTotalOperator (name : String) : Bool :=
  ["Int.Add", "Int.Sub", "Int.Mul", "Int.Neg", "Int.Lt", "Int.Le", "Int.Gt", "Int.Ge",
    "Bool.And", "Bool.Or", "Bool.Not", "Bool.Implies", "Bool.Equiv", "Real.Add", "Real.Sub",
    "Real.Mul", "Real.Neg", "Real.Lt", "Real.Le", "Real.Gt", "Real.Ge", "Str.Length",
    "Str.Concat"].contains name ||
  match CoreOp.ofString name with
  | .bv ⟨_, op⟩ => [.Neg, .Add, .Sub, .Mul, .Not, .And, .Or, .Xor, .ULt, .ULe, .UGt, .UGe, .SLt,
      .SLe, .SGt, .SGe, .Concat].contains op
  | .bvExtract .. => true
  | _ => false

/-- The labels of the axioms `axioms` (label, expression) that can constrain one of the functions
    `fns`: the least set of axioms such that an axiom is in it when the operators it constrains
    (`constrainedFunctions`), other than Core's total operators (`isTotalOperator`), meet `fns` or
    those of an axiom already in it. So no axiom left out shares an operator whose value an
    interpretation may choose, through bodies, with `fns` or with an axiom kept. Every operator
    but the total ones links axioms: an uninterpreted function, a partial one (a division, a
    selector, a sequence or map operation), or one absent from `F`. The probed query re-adds
    these axioms so that its model satisfies them; it is not what keeps a probe table from
    violating a pruned axiom: with a fact pruned, a failure is confirmed only when the model
    satisfies the whole extracted obligation (`liftConfirmsOf`), so re-adding fewer
    loses recoveries, not soundness. -/
partial def readdedAxioms (F : @Lambda.Factory CoreLParams) (fns : Std.HashSet String)
    (axioms : List (String × Expression.Expr)) : Std.HashSet String :=
  let withFns := axioms.map fun (l, e) =>
    (l, (constrainedFunctions F [e]).filter (!isTotalOperator ·))
  go withFns fns {}
where
  go (axioms : List (String × Std.HashSet String)) (fns : Std.HashSet String)
      (added : Std.HashSet String) : Std.HashSet String :=
    let new := axioms.filter fun (l, cs) => !added.contains l && cs.toList.any fns.contains
    if new.isEmpty then added
    else go axioms (new.foldl (fun s (_, cs) => cs.fold (·.insert ·) s) fns)
      (new.foldl (fun s (l, _) => s.insert l) added)

/-- The SMT-LIB assertions defining the probes' constants, encoded against `ctx` (each the
    equality of a constant with its expression, in which every variable `defs` defines and
    `ctx` does not declare is replaced by its definition, `inlineDefs`, within `maxProbeNodes`
    nodes), the context with what
    they declare added, the probes kept, and the variables a counterexample model reports for
    them. A probe is kept when each of its equalities encodes with no pending definition and adds
    no defined function, no uninterpreted function with arguments and no axiom to the context: it
    may declare its constants, variables, sorts and datatypes the query does not mention, but
    every function it applies is one the query already declares, with the axioms the query keeps
    for it. A probe whose constant is named like a variable the query declares is dropped
    too. -/
def probeAssertions (F : @Lambda.Factory CoreLParams) (ctx : SMT.Context)
    (defs : Std.HashMap String Expression.Expr) (probes : List Probe) :
    List Term × SMT.Context × List Probe × List (Expression.Ident × LTy) :=
  let declared : Std.HashSet String :=
    ctx.ufs.toArray.foldl (fun acc uf => if uf.args.isEmpty then acc.insert uf.id else acc) {}
  let functions (c : SMT.Context) : Nat := (c.ufs.toArray.filter (!·.args.isEmpty)).size
  let addsNoDefinition (c c' : SMT.Context) : Bool :=
    c'.ifs.toArray.size == c.ifs.toArray.size && c'.axms.toArray.size == c.axms.toArray.size &&
      functions c' == functions c
  let encode (c : SMT.Context) (k : String × LMonoTy × Expression.Expr) :
      Option (Term × SMT.Context) :=
    let (n, ty, e) := k
    -- A constant named like a variable of the query would constrain that variable.
    if declared.contains n then none else
    match (inlineDefs defs declared defs.size e).run maxProbeNodes with
    | none => none
    | some (e, _) =>
    let (e, c) := c.filterTriggers F e
    match toSMTTerm F [] (.eq default (.read default ⟨n, ()⟩ (some ty)) e) c {} with
    | .ok (t, c', pending) =>
      if pending.toList.isEmpty && addsNoDefinition c c' then some (t, c') else none
    | .error _ => none
  probes.foldl (fun (terms, c, kept, vars) p =>
    if kept.length ≥ maxProbes then (terms, c, kept, vars) else
    let r := p.constants.foldlM (fun (ts, c) k => (encode c k).map fun (t, c') => (ts ++ [t], c'))
      ([], c)
    match r with
    | some (ts, c') =>
      (terms ++ ts, c', kept ++ [p], vars ++ p.vars)
    | none => (terms, c, kept, vars)) ([], ctx, [], [])

/-- The probe table a lifted model gives `probes`: for each probe whose constants the model
    binds to values, the entry of its function at its annotation and its arguments' values with
    the application's value, each value annotated at its type (`annotateConstrValue`) and kept
    only when it is then a value of `F` (`LExpr.isValue`). -/
def probeTableOf (F : @Lambda.Factory CoreLParams) (probes : List Probe)
    (model : FlaggedLExprModel) : ProbeTable :=
  let G := ModelMapFactories.of F
  let value (n : String) (ty : LMonoTy) : Option Expression.Expr :=
    (model.find? (·.1.name == n)).bind fun (_, v, _) =>
      let v := annotateConstrValue F G ty v
      if Lambda.LExpr.isValue F v then some v else none
  probes.filterMap fun p => do
    let v ← value p.name p.ty
    let args ← p.args.mapM fun
      | .lit e => some e
      | .probe n ty _ => value n ty
    some { fn := p.fn, ty := p.opTy, args, value := v }

/-- Whether evaluating the expressions `es` may divide an integer by zero: one applies an integer
    division or remainder operator (`intDivNames`) to a divisor other than a non-zero integer
    literal, or applies a function of `F` whose body may, transitively. Each function's body is
    walked once. -/
partial def mayDivideIntByZero (F : @Lambda.Factory CoreLParams) (es : List Expression.Expr) :
    Bool :=
  (es.anyM go |>.run' {}).run
where
  go (e : Expression.Expr) : StateM (Std.HashSet String) Bool := do
    match e with
    | .app .. =>
      let (hd, args) := appSpine e
      let here := match hd, args with
        | .op _ o _, [_, d] => intDivNames.contains o.name &&
            !(d matches .const _ (.intConst (.ofNat (_ + 1)))) &&
            !(d matches .const _ (.intConst (.negSucc _)))
        | _, _ => false
      if here then return true
      if ← go hd then return true
      args.anyM go
    | .op _ o _ =>
      if (← get).contains o.name then return false
      modify (·.insert o.name)
      match (F[o.name]?).bind (·.body) with
      | some b => go b
      | none => return false
    | .ite _ c t f => [c, t, f].anyM go
    | .eq _ a b => [a, b].anyM go
    | .abs _ _ _ b => go b
    | .quant _ _ _ _ tr b => [tr, b].anyM go
    | _ => return false

end -- public section
end Core
