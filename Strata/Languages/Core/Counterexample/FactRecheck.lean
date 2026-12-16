/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Std.Data.HashMap
public import Strata.Util.Name
public import Strata.Languages.Core.Env
public import Strata.Languages.Core.SMTEncoder
public import Strata.Languages.Core.Options
public import Strata.Languages.Core.InterpreterEval
public import Strata.Languages.Core.Counterexample.ModelAnonymous
public import Strata.Languages.Core.Counterexample.ValuationToRun
public import Strata.Languages.Core.Counterexample.Probes
public import Strata.Languages.Core.Counterexample.DivZero
public import Strata.Languages.Core.Counterexample.ProbeEncode

/-! # The query of the fact recheck

The replay of a counterexample reads none of the program's axioms and `distinct` facts, so a
`Fail` outcome whose gate (`VCResult.liftConfirmsOf`) cannot rule them out leaves the
counterexample unconfirmed. Under `CELMode.gating`, such a result is checked once more by the
solver (`VCResult.factRecheck`, in `Strata.Languages.Core.Verifier`): the whole extracted
obligation the lift replays, with every value the replay read fixed to the value it read. Its
facts are those the failing check's solver query contains: the axioms and `distinct` facts
declared before the check's declaration (`ProofObligation.factsIn`). A fact declared later is
not in the query, so it never keeps a failure unconfirmed. A `sat` answer confirms the
counterexample (`VCResult.confirmByRecheck`).

The end-to-end theorems cover the replay. That the obligation's facts hold for the replayed values
is checked by the solver, not proved, and relies on the facts being encoded exactly: a function
the query leaves without its definition (a recursive function encoded without `define-fun-rec`)
lets the solver pick a value its body rules out. The recheck therefore confirms only a query
that encodes every symbol the obligation and its facts use exactly as Core interprets it
(`factRecheckEncodesExactly`). The lift the recheck confirms replays without Lean's value at an
integer zero divisor (`extendDivZero (ints := false)`), so every value it reads at one is the
model's, a probed application's, which the query pins.

This module builds that query (`factRecheckFixes`, `factRecheckObligation`), decides whether
the encoded query is exact (`factRecheckEncodesExactly`), and fixes the recheck's
limits (`factRecheckTimeout`, `factRecheckMaxUndecided`). -/

namespace Core

open Imperative Lambda
open Std (ToFormat Format format)

public section

/-- The time limit, in seconds, of the fact recheck (`VCResult.factRecheck`) under the solver
    time limit `t`: a fifth of `t`, at least 2 s and at most `t`. A run with no limit (`t = 0`)
    takes the default solver time limit for `t`, so the recheck always stops, as the cvc5 retry
    does (`cvc5RetryFlags`). -/
def factRecheckTimeout (t : Nat) : Nat :=
  let t := if t = 0 then VerifyOptions.default.solverTimeout else t
  min t (max 2 (t / 5))

/-- The wall-clock limit, in milliseconds, of the fact recheck's solver run under the solver time
    limit `t` (`VerifyOptions.solverWallClockLimit`): one second more than `factRecheckTimeout t`.
    It bounds the recheck whatever the solver's name; a solver whose flags set the time limit
    (`z3`, `cvc5`) stops at its own limit first. -/
def factRecheckWallClockMs (t : Nat) : Nat :=
  (factRecheckTimeout t + 1) * 1000

/-- The values the replay of the extracted obligation `lob` with the back-link `link` reads from
    `valuation`, as `valuationToEnv` reads them, with their types: each input of the obligation's
    unit (`PassiveUnit.forObligation`), and each target of a nondeterministic write, each its
    value in `valuation` or else the default value of its type in `F` (`defaultValueIn`), each
    variable once, at its first occurrence. A write target's type is its expected type when
    monomorphic, else its type in `lob`. `none` when one of them has neither a value nor a
    default, or a write target has no known type. -/
def factRecheckFixes (F : @Lambda.Factory CoreLParams) (lob : ProofObligation Expression)
    (link : ObligationExtraction.ExtractBackLink) (valuation : RStore Expression) :
    Option (List (CoreIdent × Lambda.LMonoTy × Expression.Expr)) := do
  let unit := PassiveUnit.forObligation link lob
  let vars := Core.ProofObligation.getVars lob
  let inputs ← unit.inputs.mapM fun (x, ty) =>
    ((valuation x).orElse fun _ => defaultValueIn F ty).map (x, ty, ·)
  let writes ← link.events.filterMapM fun
    | .nondetWrite x expected => do
      let ty ← (expected.bind Lambda.LTy.toMonoType?).orElse fun _ =>
        (vars.find? (·.1 == x)).bind (·.2)
      let v ← (valuation x).orElse fun _ => defaultValueIn F ty
      pure (some (x, ty, v))
    | .branch _ => pure none
  let (_, fixes) := (inputs ++ writes).foldl (init := ((∅ : Std.HashSet CoreIdent), []))
    fun (seen, acc) f => if seen.contains f.1 then (seen, acc) else (seen.insert f.1, f :: acc)
  pure fixes.reverse

/-- What `replaceAnonValues` has replaced so far. -/
structure AnonValues where
  /-- Each anonymous value replaced, newest first, with its variable and sort. -/
  anons : List (String × Expression.Ident × Lambda.LMonoTy) := []
  /-- The variable of each anonymous value replaced. -/
  vars : Std.HashMap String Expression.Ident := {}
  /-- The names a new variable avoids: those given at the start and every variable of `anons`. -/
  taken : Std.HashSet String

/-- `e` with every anonymous value (`isSolverElementName`, from `extendAnon`) replaced by a
    variable: the one `AnonValues.vars` already gives it, else a new variable named by
    `Strata.Name.freshName` from `$__cel_anon_<n>`, avoiding `AnonValues.taken`, and recorded
    with its sort. -/
def replaceAnonValues : Expression.Expr → StateM AnonValues Expression.Expr
  | .op m o (some ty) => do
    if !isSolverElementName o.name then return .op m o (some ty)
    let st ← get
    match st.vars[o.name]? with
    | some x => return .read m x (some ty)
    | none =>
      let name := Strata.Name.freshName st.taken s!"$__cel_anon_{st.vars.size}"
      let x : Expression.Ident := ⟨name, ()⟩
      set { anons := (o.name, x, ty) :: st.anons, vars := st.vars.insert o.name x,
            taken := st.taken.insert name : AnonValues }
      return .read m x (some ty)
  | .app m f a => return .app m (← replaceAnonValues f) (← replaceAnonValues a)
  | .ite m c t e => do
    return .ite m (← replaceAnonValues c) (← replaceAnonValues t) (← replaceAnonValues e)
  | .eq m a b => return .eq m (← replaceAnonValues a) (← replaceAnonValues b)
  | .abs m n ty e => return .abs m n ty (← replaceAnonValues e)
  | .quant m k n ty tr e => return .quant m k n ty (← replaceAnonValues tr) (← replaceAnonValues e)
  | e => return e

/-- The application a probe-table entry (`ProbeEntry`) gives a value: its function, at the
    entry's type annotation, applied to its arguments. -/
def ProbeEntry.application (e : ProbeEntry) : Expression.Expr :=
  let md : ExpressionMetadata := default
  e.args.foldl (fun f a => .app md f a) (.op md ⟨e.fn, ()⟩ (some e.ty))

/-- The names of the functions the expressions of the obligation `d` apply, each once, each
    expression walked with its shared subterms visited once (`Expression.opNames`). -/
private def obligationOpNames (d : ProofObligation Expression) : List String :=
  ((Core.ProofObligation.exprs d).foldl
    (fun acc e => (Expression.opNames e).fold (init := acc) fun s n => s.insert n)
    ({} : Std.HashSet String)).toList

/-- The obligation of the fact recheck: `lob` with one more, newest, path condition fixing each
    variable of `fixes` to its value (`x == v`, labelled `cel_fact_recheck_<i>`) and each
    application of the probe table `probes` to the value it gives (`f(args) == v`, labelled
    `cel_fact_recheck_probe_<i>`), as the replay read them. Each anonymous value in a fixed
    value or a probed application is a fresh variable of its sort (`replaceAnonValues`), and
    those of one sort are pairwise distinct (a `distinct` fact), as the replay's anonymous
    values are. The fresh variables avoid every name the encoding of `lob` uses: its variables
    (`ProofObligation.getVars`) and the functions and constants it applies
    (`obligationOpNames`). -/
def factRecheckObligation (lob : ProofObligation Expression)
    (fixes : List (CoreIdent × Lambda.LMonoTy × Expression.Expr)) (probes : ProbeTable := []) :
    ProofObligation Expression :=
  let taken : Std.HashSet String := Std.HashSet.ofList
    ((Core.ProofObligation.getVars lob).map (·.1.name) ++ obligationOpNames lob)
  let md : ExpressionMetadata := default
  let ((eqs, probeEqs), st) := (do
      let eqs ← fixes.mapM fun (x, ty, v) => do
        let v ← replaceAnonValues v
        pure (Lambda.LExpr.eq md (.read md x (some ty)) v : Expression.Expr)
      let probeEqs ← probes.mapM fun e => do
        let a ← replaceAnonValues e.application
        let v ← replaceAnonValues e.value
        pure (Lambda.LExpr.eq md a v : Expression.Expr)
      pure (eqs, probeEqs) : StateM AnonValues _).run { taken }
  let anons := st.anons.reverse
  let sorts : List Lambda.LMonoTy :=
    (anons.foldl (fun acc (_, _, ty) => if acc.contains ty then acc else ty :: acc) []).reverse
  let distincts : List (PathConditionEntry Expression) := sorts.filterMap fun ty =>
    match anons.filter (fun (_, _, t) => t == ty) with
    | xs@(_ :: _ :: _) => some (.distinct s!"cel_fact_recheck_distinct_{Std.format ty}"
        (xs.map fun (_, x, _) =>
          (.read (default : ExpressionMetadata) x (some ty) : Expression.Expr)))
    | _ => none
  let assumes : List (PathConditionEntry Expression) :=
    eqs.zipIdx.map (fun (e, i) => .assumption s!"cel_fact_recheck_{i}" e #[]) ++
    probeEqs.zipIdx.map fun (e, i) => .assumption s!"cel_fact_recheck_probe_{i}" e #[]
  { lob with assumptions := (distincts ++ assumes) :: lob.assumptions }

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

/-- The first symbol the encoded recheck query declares without interpreting it exactly as
    Core does, if any: the negation of `factRecheckEncodesExactly`. The query is the SMT context
    `ctx` the encoding of the obligation `ob` produced under the encoding factory `encF` (the
    obligation program's functions); Core's interpretation of a function is its body or
    concrete evaluator in `encF` and in the lift factory `F` (the factory the replay evaluates
    with). Every declared uninterpreted symbol (`SMT.Context.ufs`) is checked, so a symbol a
    later encoding declares without its meaning fails the check by default:
    - a free variable of `ob` (`ProofObligation.getVars`): exact, since the obligation's own
      assumptions are all in the query and the replay's values are fixed;
    - a function value `$__fn#f` (`functionValueToSMT`): exact, since an axiom makes it agree
      with `f` at every argument;
    - a function of `encF` with neither a body nor a concrete evaluator, in `encF` and, under
      the name it specializes (`SMT.encodedOpName`), in `F`: exact, since Core leaves it
      uninterpreted too, constrained only by the facts the query holds;
    - anything else is inexact. In particular a function Core gives a body or an evaluator but
      the query declares uninterpreted: a recursive function encoded without `define-fun-rec`,
      constrained only by axioms or by nothing (`decreases` measures, `@[cases]` axioms), a
      function whose definition the obligation program no longer carries, and the opaque
      value of a function-typed variable (`$value`).
    Operators the query encodes natively (SMT theories, datatype constructors, testers and
    selectors) and functions it defines (`SMT.Context.ifs`) are not declared uninterpreted. A
    native partial operator agrees with the replay wherever the replay reads it: at a point the
    probe table gives a value (an integer division or modulo by zero, a wide shift, a selector of
    another constructor), the query pins that value (`factRecheckObligation`); elsewhere the
    lift's evaluators give those points, and out-of-range sequence accesses, no value, so the
    replay stops there; and they give bitvector division by zero SMT-LIB's value
    (`extendDivZero`). `F` is the lift factory without the probe table, since the query pins
    the table's values. -/
def factRecheckInexactSymbol? (F encF : @Lambda.Factory CoreLParams) (ctx : SMT.Context)
    (ob : ProofObligation Expression) : Option String :=
  let vars : Std.HashSet String := (Core.ProofObligation.getVars ob).foldl
    (fun s (x, _) => (s.insert x.name).insert (toString (format x))) {}
  let interpreted (G : @Lambda.Factory CoreLParams) (n : String) : Bool :=
    match G[n]? with
    | some f => f.body.isSome || f.concreteEval.isSome
    | none => false
  ctx.ufs.toList.findSome? fun u =>
    if vars.contains u.id then none
    else if u.id.startsWith s!"{Core.NameMangling.fnValuePrefix}{Core.NameMangling.monoDelim}" then
      none
    else match encF[u.id]? with
      | none => some s!"{u.id}: not a variable or function of the obligation"
      | some _ =>
        if interpreted encF u.id || interpreted F (SMT.encodedOpName encF ⟨u.id, ()⟩) then
          some s!"{u.id}: Core interprets it, but the query declares it uninterpreted"
        else none

/-- The predicate the fact recheck confirms under: the encoded recheck query (`ctx`, from the
    obligation `ob` under `encF`) encodes every symbol the obligation and its facts use exactly
    as Core interprets it (`factRecheckInexactSymbol?` finds none). A query that fails it can
    be `sat` by a value Core rules out, so it confirms nothing. -/
def factRecheckEncodesExactly (F encF : @Lambda.Factory CoreLParams) (ctx : SMT.Context)
    (ob : ProofObligation Expression) : Bool :=
  (factRecheckInexactSymbol? F encF ctx ob).isNone

/-- The answer of a fact recheck (`VCResult.factRecheck`). -/
inductive FactRecheckAnswer where
  /-- The solver answered `sat`: the counterexample is confirmed. -/
  | confirmed
  /-- The solver answered `unsat`: some fact rules the model out. -/
  | refuted
  /-- The solver answered `unknown`, ran out of time or failed. -/
  | undecided
  /-- The query could not be built or encoded, so no solver ran. -/
  | notRun
  deriving DecidableEq, Repr

/-- The number of undecided fact rechecks (`FactRecheckAnswer.undecided`) after which a run
    checks no further result: the facts of one program are what makes a recheck hard, and every
    recheck of the run holds all of them. -/
def factRecheckMaxUndecided : Nat := 2

/-- The diagnostic of a run that stopped its fact rechecks after `factRecheckMaxUndecided`
    undecided answers, leaving `n` results unconfirmed with some or all of their rechecks not
    run. -/
def factRecheckSkippedMessage (n : Nat) : String :=
  s!"the fact recheck stopped after {factRecheckMaxUndecided} undecided answers; {n} \
    unconfirmed failing result(s) were not fully rechecked and stay unknown"

end -- public section

end Core
