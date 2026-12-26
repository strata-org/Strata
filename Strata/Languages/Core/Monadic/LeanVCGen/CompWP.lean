/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Semantics.Monadic.VCGen.Tactic
public import Strata.Languages.Core.Monadic.LeanVCGen.Closers
public import Strata.Languages.Core.Monadic.LeanVCGen.Annotations
public import Strata.Languages.Core.Monadic.LeanVCGen.CommitClosers
public import Strata.Languages.Core.Monadic.LeanVCGen.CallContracts
public import Strata.Languages.Core.Monadic.LeanVCGen.OpaqueCalls
public import Strata.Languages.Core.Monadic.LeanVCGen.Instantiate
public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Elab.Tactic.ElabTerm
public meta import Strata.DL.Semantics.Monadic.VCGen.Tactic
public meta import Strata.Languages.Core.Monadic.LeanVCGen.Closers
public meta import Strata.Languages.Core.ToExpr
public meta import Lean.Meta.Eval

/-! # The generic VC generator on the compositional semantics of Core

`lean_wp_comp` proves a `lean-comp` certificate statement `CompCert p q a` with the generic VC
generator `wp_vcgen` of the monadic framework, which reaches the compositional semantics
(`cverifyProcedure`, `cdenote`, `cstmt`, `ccfg`, `callMeaning`, …) only by unfolding definitions.
Its per-program inputs are annotations of the `iter` occurrences:

- a structured loop `s`, iterated by `loopStep Ref (.stmt scope s) g body`, is read through its
  invariant `invOf F s` (the `invariant` clauses of `s`), at every head visit; a loop of an
  inlined callee, whose iteration also carries the callee's pending events, is read through
  `calleeLoopAnn`: the invariant, the runtime factory, the acceptance of the pending assertions
  (`AllAcc`), the values of the variables the loop does not modify, and the stored types of the
  `int` and `bool` variables it modifies and does not define (`programTypedVars`);
- a CFG body `g`, iterated by the step function of `ccfg`, is read through its cut points (the
  targets of the back edges of a depth-first search from the entry, `cutPoints g`) with the
  conditions of the `assert` commands that start each cut block as invariant (`cfgInvOf F g`),
  and the stored types of the `int` and `bool` variables it mentions and does not bind.

Calls are unfolded through `callMeaning`, which inlines the callee bodies; a call of an opaque
callee runs `opaqueCall`, at which the generator stops (`opaqueStuck`) for `wp_opaqueCall` to
read it through the havoc of the outputs (`havocsTo`) and the write-back, and resumes. A call of a
polymorphic callee looks the callee up at the call's type arguments; the generator stops at that
lookup (`polyStuck`), which `readPoly` replaces by the literal instance
(`typeInstantiatedCallee_eq_L`), and resumes. The events of an
inlined callee are committed at its end (`commit`); when they are not a literal list, the
generator stops there (`VCGenCfg.stopAt`), `wp_commit_of_allAcc` reduces the commit to the
acceptance of the events, and the generator resumes (`runWithCommits`). The entry tactic
introduces the entry environment and its facts, generalizes the factory declared before `q` to a
variable `F`, and runs the generator with the state-forgetting rules (`havoc`). Every hypothesis
the generator introduces is simplified on the spot with the closers' simp set (`vcHyps`), which
closes infeasible branches; the leaves go to `lean_vc_loop` and `lean_vc_close`.

A recursive callee cannot be inlined: `lean_wp_comp_calls` reads every call of the callee closure
through the callees' Core contracts (`compCert_of_contracts`) and proves each callee's body
against its contract with the same generator.

Key definitions: `lean_wp_comp`, `lean_wp_comp_calls`, `lean_wp_run`, `calleeLoopAnn`, `cfgAnn`,
`runWithCommits`.
-/

namespace Core.Monadic.LeanVCGen

public section

open Lean Meta Elab Tactic Strata.Semantics.Monadic

attribute [lean_wp] Imperative.Monadic.allAcc_nil Imperative.Monadic.allAcc_cons
  Imperative.Monadic.allAcc_append Imperative.Monadic.REnv.mk.injEq CallEntryFacts CallExitFacts
  ContractPre ContractPost Imperative.Monadic.callEntryO Imperative.Monadic.callExitO
  Imperative.Monadic.evalExprsO Imperative.Monadic.readValuesO Imperative.Monadic.initStatesO
  Imperative.Monadic.updateStatesO Imperative.Monadic.havocsTo Imperative.Monadic.assumeEventsR

/-- The cut-point annotation of a CFG iteration whose step function reads the blocks of `g`:
    `IterKind.keyed` with the literal cut points of `g` and, as invariant, `cfgInvOf F g` and the
    stored types of the variables of `tvars` (declared with type `int` or `bool`) that `g`
    mentions and does not bind by `init` (each holds what `EntryVal` says for its type), so that
    a variable the cut invariant does not mention keeps its type across the cut. -/
meta def cfgAnn (F : Expr) (tvars : Array (Expr × Expr)) (f : Expr) : MetaM (Option Expr) := do
  let isBlocks (e : Expr) : Bool := !e.hasLooseBVars &&
    (e.isAppOfArity ``Imperative.CFG.blocks 3 ||
      (match e with | .proj n _ _ => n == ``Imperative.CFG | _ => false))
  let some gb := f.find? isBlocks | return none
  let g := match gb with | .proj _ _ x => x | _ => gb.getArg! 2
  let keys ← Meta.reduce (← mkAppM ``Imperative.Monadic.cutPoints #[g])
  let annTy ← instantiateMVars (← mkAppOptM ``IterAnn #[none, none, none, none, none, f])
  let args := annTy.getAppArgs
  let gv ← whnfD g
  let bound ← IO.mkRef (#[] : Array Expr)
  gv.forEach fun s => do
    if s.isAppOfArity ``Imperative.Cmd.init 5 then bound.modify (·.push (s.getArg! 1))
  let bound ← bound.get
  let typed ← tvars.filterM fun t => do
    return (gv.find? (· == t.1)).isSome && !(← bound.anyM (isDefEq t.1 ·))
  let pairTy ← mkAppM ``Prod #[mkConst ``Core.CoreIdent, mkConst ``Lambda.LMonoTy]
  let ts ← mkListLit pairTy (← typed.toList.mapM fun t => mkAppM ``Prod.mk #[t.1, t.2])
  let J ← withLocalDeclD `x args[3]! fun x => withLocalDeclD `s args[0]! fun s => do
    let x2 ← mkAppM ``Prod.snd #[x]
    let ρ ← mkAppM ``Prod.fst #[x2]
    let inv ← mkAppM ``cfgInvOf #[F, g, ← mkAppM ``Prod.fst #[x], ρ, ← mkAppM ``Prod.snd #[x2]]
    let tyFacts ← Term.TermElabM.run' do
      let ρS ← Term.exprToSyntax ρ
      let TS ← Term.exprToSyntax ts
      let e ← Term.elabTerm (← `(∀ yt ∈ $TS, EntryVal ($ρS).factory ($ρS).store yt.1 yt.2)) none
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e
    mkLambdaFVars #[x, s] (mkAnd inv tyFacts)
  let kind ← mkAppOptM ``IterKind.keyed #[args[0]!, none, none, none, keys, J]
  return some (← mkAppOptM ``IterAnn.mk
    #[args[0]!, args[1]!, args[2]!, args[3]!, args[4]!, f, kind])

/-- The hypothesis hook of the generator: simplifies the new hypothesis `h` (and what it
    implies) with the closers' simp set. -/
meta def coreOnHyp (g : MVarId) (h : FVarId) : MetaM (List MVarId) := do
  vcHyps ((Std.HashSet.ofArray (← g.getDecl).lctx.getFVarIds).erase h) g

/-- Whether `e` is a list given element by element, through `[]`, `::` and `++`. -/
meta partial def literalList (e : Expr) : MetaM Bool := do
  let e ← whnfD e
  if e.isAppOfArity ``List.nil 1 then return true
  if e.isAppOfArity ``List.cons 3 then return ← literalList (e.getArg! 2)
  if e.isAppOfArity ``HAppend.hAppend 6 then
    return (← literalList (e.getArg! 4)) && (← literalList (e.getArg! 5))
  return false

/-- Whether the target `t` is a `wp` goal whose program commits an event list that is not a
    literal list: the generator leaves such a commit to `wp_commit_of_allAcc`. -/
meta def commitStuck (t : Expr) : MetaM Bool := do
  let some c := wpProg? t | return false
  let c := c.headBeta
  unless c.isAppOfArity ``Imperative.Monadic.commit 4 do return false
  return !(← literalList (c.getArg! 3))

/-- Whether the target `t` is a `wp` goal of the havoc and write-back of a call of an opaque callee
    (`opaqueCall`), which the closers read with `wp_opaqueCall`. -/
meta def opaqueStuck (t : Expr) : MetaM Bool := do
  let some c := wpProg? t | return false
  return c.headBeta.isAppOf ``Imperative.Monadic.opaqueCall

/-- The lookup `Calls.typeInstantiatedCallee π n (some tys)` of a callee at type arguments `tys`
    that are not empty, if it is a discriminant of the matcher the program of the target `t` is:
    the lookup of a polymorphic callee, which `readStuck` evaluates. -/
meta def polyDiscr? (t : Expr) : MetaM (Option Expr) := do
  let some c := wpProg? t | return none
  let some mi ← matchMatcherApp? c.headBeta | return none
  for d in mi.discrs do
    if d.isAppOf ``Imperative.Calls.typeInstantiatedCallee then
      let tys ← whnfR d.appArg!
      if tys.isAppOfArity ``Option.some 2 && (← whnfR tys.appArg!).isAppOf ``List.cons then
        return some d
  return none

/-- Whether the program of the target `t` is a matcher on the lookup of a polymorphic callee
    (`polyDiscr?`). -/
meta def polyStuck (t : Expr) : MetaM Bool := do
  return (← polyDiscr? t).isSome

/-- Whether the target `t` is a goal the generator leaves to the closers that read it and resume:
    a commit (`commitStuck`), the havoc of an opaque callee (`opaqueStuck`) or the lookup of a
    polymorphic callee (`polyStuck`). -/
meta def closerStuck (t : Expr) : MetaM Bool := do
  return (← commitStuck t) || (← opaqueStuck t) || (← polyStuck t)

/-- Evaluates the closed term `e : Option Core.Procedure`. -/
meta unsafe def evalCalleeUnsafe (e : Expr) : MetaM (Option Core.Procedure) :=
  Meta.evalExpr (Option Core.Procedure) (mkApp (mkConst ``Option [.zero]) (mkConst ``Core.Procedure)) e

/-- Evaluates the closed term `e : Option Core.Procedure` (`evalCalleeUnsafe`). -/
@[implemented_by evalCalleeUnsafe]
meta opaque evalCallee (e : Expr) : MetaM (Option Core.Procedure)

/-- The value of the lookup `Calls.typeInstantiatedCallee π n tyArgs`, as a literal procedure
    `lit`, with a proof of `Calls.typeInstantiatedCallee π n tyArgs = some lit`: the lookup is its
    `instantiateTypesL` form (`typeInstantiatedCallee_eq_L`), which the code evaluates and quotes
    (`Strata.Languages.Core.ToExpr`), and the kernel checks that the literal is its value by
    reducing that form.
    Fails when the lookup gives no procedure. -/
meta def calleeLit (π n tyArgs : Expr) : MetaM (Expr × Expr) := do
  let eqL ← mkAppM ``typeInstantiatedCallee_eq_L #[π, n, tyArgs]
  let some (_, _, rhs) := (← inferType eqL).eq? | throwError "calleeLit: not an equation"
  let some proc ← evalCallee (← instantiateMVars rhs)
    | throwError "calleeLit: the callee does not instantiate"
  let lit := toExpr proc
  let pf ← mkEqTrans eqL
    (← mkExpectedTypeHint (← mkEqRefl rhs) (← mkEq rhs (← mkAppM ``Option.some #[lit])))
  return (lit, pf)

/-- Replaces, in the target of `g`, the lookup `Calls.typeInstantiatedCallee π n tyArgs` of a
    polymorphic callee (`polyDiscr?`) by its value, a literal procedure (`calleeLit`). -/
meta def readPoly (g : MVarId) : MetaM MVarId := g.withContext do
  let t := (← instantiateMVars (← g.getType)).headBeta
  let some d ← polyDiscr? t | throwError "readPoly: no lookup of a polymorphic callee"
  let args := d.getAppArgs
  let (lit, pf) ← calleeLit args[args.size - 3]! args[args.size - 2]! args[args.size - 1]!
  let body ← kabstract t d
  let motive := Lean.mkLambda `x .default (← inferType d) body
  g.replaceTargetEq (body.instantiate1 (← mkAppM ``Option.some #[lit])) (← mkCongrArg motive pf)

/-- Reads a goal at which the generator stopped (`closerStuck`): the lookup of a polymorphic
    callee with `readPoly`, a commit with `wp_commit_of_allAcc`, the havoc of an opaque callee
    with `wp_opaqueCall`, whose side goal that `stuck` is accepted is closed by `noFail_stuck`
    when the exception postcondition is `EPost.noFail`. Returns the new goals. -/
meta def readStuck (g : MVarId) : MetaM (List MVarId) := do
  let t := (← instantiateMVars (← g.getType)).headBeta
  if ← g.withContext (polyStuck t) then return [← readPoly g]
  if ← g.withContext (commitStuck t) then
    return ← applyRule g (← mkConstWithFreshMVarLevels ``Imperative.Monadic.wp_commit_of_allAcc)
  let gs ← applyRule g (← mkConstWithFreshMVarLevels ``Imperative.Monadic.wp_opaqueCall)
  gs.filterM fun g' => do
    if ← g'.isAssigned then return false
    return (← tryApply g' (← mkConstWithFreshMVarLevels ``Imperative.Monadic.noFail_stuck)).isNone

/-- Runs the generator with `cfg` on `gs`, reading every goal it leaves at a commit or at the havoc
    of an opaque callee (`closerStuck`, `readStuck`) and running the generator again on what
    remains. -/
meta partial def runWithCommits (cfg : VCGenCfg) (gs : List MVarId) : MetaM (List MVarId) := do
  let mut out := []
  for g in gs do
    for g' in ← runWPVCGen cfg g do
      let t ← instantiateMVars (← g'.getType)
      if ← g'.withContext (closerStuck t.headBeta) then
        out := out ++ (← runWithCommits cfg (← readStuck g'))
      else out := out ++ [g']
  return out

/-- The runtime factory of the run: the factory of the entry environment, or of the caller
    environment of a callee's entry. -/
meta def runFactory? : MetaM (Option Expr) := do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← whnfR (← instantiateMVars d.type)
    if ty.isAppOf ``Imperative.Env then return some (← mkAppM ``Imperative.Env.factory #[d.toExpr])
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← whnfR (← instantiateMVars d.type)
    if ty.isAppOf ``Imperative.Monadic.REnv then
      return some (← mkAppM ``Imperative.Monadic.REnv.factory #[d.toExpr])
  return none

/-- The elements of a literal list. -/
meta partial def listElems (e : Expr) : Array Expr :=
  if e.isAppOfArity ``List.cons 3 then #[e.getArg! 1] ++ listElems (e.getArg! 2) else #[]

/-- The distinct identifier literals `⟨"x", ()⟩` of a program variable in `e`, names of operators
    (which contain a dot) excluded. -/
meta def programVars (e : Expr) : MetaM (Array Expr) := do
  let r ← IO.mkRef (#[] : Array Expr)
  e.forEach fun s => do
    if s.isAppOfArity ``Lambda.Identifier.mk 3 && !s.hasLooseBVars then
      if let .lit (.strVal n) := s.getArg! 1 then
        unless n.contains '.' do
          unless (← r.get).contains s do r.modify (·.push s)
  r.get

/-- The variables of the program declared with type `int` or `bool` in `e`, with that type: the
    pairs `(⟨"x", ()⟩, ty)` of the procedure headers and the variables of the `init` commands with
    a value at a monomorphic type. A variable declared at two different types, or declared by an
    `init` without a value (whose value is arbitrary), is left out. -/
meta def programTypedVars (e : Expr) : MetaM (Array (Expr × Expr)) := do
  let r ← IO.mkRef (#[] : Array (Expr × Expr))
  let nondet ← IO.mkRef (#[] : Array Expr)
  let isVar (x : Expr) : Bool := x.isAppOfArity ``Lambda.Identifier.mk 3 && !x.hasLooseBVars
  e.forEach fun s => do
    if s.isAppOfArity ``Prod.mk 4 && isVar (s.getArg! 2) then
      r.modify (·.push (s.getArg! 2, s.getArg! 3))
    else if s.isAppOfArity ``Imperative.Cmd.init 5 && isVar (s.getArg! 1) then
      let ty := s.getArg! 2
      if !(s.getArg! 3).isAppOf ``Imperative.ExprOrNondet.det then
        nondet.modify (·.push (s.getArg! 1))
      else if ty.isAppOfArity ``Lambda.LTy.forAll 2 then
        r.modify (·.push (s.getArg! 1, ty.getArg! 1))
  let monoTy := mkConst ``Lambda.LMonoTy
  let nil ← mkListLit monoTy []
  let base ← ["int", "bool"].mapM fun n => mkAppM ``Lambda.LMonoTy.tcons #[mkStrLit n, nil]
  let isBase (ty : Expr) : MetaM Bool := do
    if ty.hasLooseBVars || !(← isDefEq (← inferType ty) monoTy) then return false
    base.anyM (isDefEq ty ·)
  let all ← (← r.get).filterM fun p => isBase p.2
  let mut out := #[]
  let nondet ← nondet.get
  for (x, ty) in all do
    if ← out.anyM fun q => isDefEq q.1 x then continue
    if ← nondet.anyM (isDefEq x ·) then continue
    if ← all.allM fun q => return !(← isDefEq q.1 x) || (← isDefEq q.2 ty) then
      out := out.push (x, ty)
  return out

/-- The annotation of a structured loop `s`, iterated by `loopStep Ref (.stmt scope s) g body` from
    the start `a`: at every head visit, the invariant clauses of `s` hold (`invOf F s`), the
    environment has the runtime factory `fac` of the run, the assertions among the pending events
    are accepted by the check reading `chk` (inside a callee its events are pending until it
    returns), every variable of the program among `vars` that the loop neither modifies nor
    defines holds its value at the start, and so does every other variable the loop neither
    modifies nor defines, so that a callee read through its contract keeps the variables outside
    its outputs; and every variable of `tvars` (declared with type `int` or `bool`) that the loop
    modifies and does not define holds what `EntryVal` says for its type, so that the stored-type checks
    of the body's assignments and calls hold for a variable the invariant does not mention. -/
meta def calleeLoopAnn (F chk fac : Expr) (vars : Array Expr) (tvars : Array (Expr × Expr))
    (f a : Expr) : MetaM (Option Expr) := do
  unless f.isAppOf ``Imperative.Monadic.loopStep do return none
  let some site := f.find? (·.isAppOfArity ``Imperative.Monadic.Site.stmt 3) | return none
  let s := site.getArg! 2
  let annTy ← instantiateMVars (← mkAppOptM ``IterAnn #[none, none, none, none, none, f])
  let args := annTy.getAppArgs
  let I ← Term.TermElabM.run' do
    let αS ← Term.exprToSyntax args[3]!
    let σS ← Term.exprToSyntax args[0]!
    let FS ← Term.exprToSyntax F
    let sS ← Term.exprToSyntax s
    let chkS ← Term.exprToSyntax chk
    let facS ← Term.exprToSyntax fac
    let aS ← Term.exprToSyntax a
    let L ← Meta.reduce (← Term.elabTerm (← `(Imperative.Stmt.modifiedOrDefinedVars $sS false)) none)
    let written := listElems L
    let kept ← vars.filterM fun v => return !(← written.anyM fun w => isDefEq v w)
    let ty ← inferType (vars[0]?.getD (mkConst ``Unit.unit))
    let KS ← Term.exprToSyntax (← mkListLit ty kept.toList)
    let WS ← Term.exprToSyntax L
    let M ← Meta.reduce (← Term.elabTerm (← `(Imperative.Stmt.modifiedVars $sS)) none)
    let D ← Meta.reduce (← Term.elabTerm (← `(Imperative.Stmt.definedVars $sS false)) none)
    let typed ← tvars.filterM fun t => do
      return (← (listElems M).anyM (isDefEq t.1 ·)) && !(← (listElems D).anyM (isDefEq t.1 ·))
    let pairTy ← mkAppM ``Prod #[mkConst ``Core.CoreIdent, mkConst ``Lambda.LMonoTy]
    let TS ← Term.exprToSyntax
      (← mkListLit pairTy (← typed.toList.mapM fun t => mkAppM ``Prod.mk #[t.1, t.2]))
    let stx ← `(fun (x : $αS) (_ : $σS) => invOf $FS $sS x.1 x.2 ∧
      (∃ σ, x.1 = Imperative.Monadic.REnv.mk σ $facS) ∧
      Imperative.Monadic.AllAcc Core.Monadic.Ref $chkS x.2 ∧
      (∀ y ∈ $KS, x.1.store y = ($aS).1.store y) ∧
      (∀ y, y ∉ $WS → x.1.store y = ($aS).1.store y) ∧
      ∀ yt ∈ $TS, EntryVal x.1.factory x.1.store yt.1 yt.2)
    let e ← Term.elabTerm stx none
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e
  let kind ← mkAppOptM ``IterKind.inv #[args[0]!, args[3]!, I]
  return some (← mkAppOptM ``IterAnn.mk
    #[args[0]!, args[1]!, args[2]!, args[3]!, args[4]!, f, kind])

/-- Runs the generic VC generator on the main goal with the Core annotations: the state-forgetting
    rules, the hypothesis hook `coreOnHyp`, the CFG annotation `cfgAnn F` and the loop annotation
    `calleeLoopAnn` for the factory variable `F`, the check reading of the goal and the runtime
    factory of the context, the commits of event lists that are not literal lists read by
    `wp_commit_of_allAcc`, and the havocs of opaque callees read by `wp_opaqueCall`. -/
elab "lean_wp_run" : tactic => withMainContext do
  let F ← (do pure (some (← getLocalDeclFromUserName `F).toExpr)) <|> pure none
  let chk? := ((← instantiateMVars (← getMainTarget)).find?
      fun e => e.isAppOf ``Imperative.Monadic.chkKeep && e.getAppNumArgs ≥ 4).map
    fun e => mkAppN e.getAppFn (e.getAppArgs.extract 0 4)
  let fac? ← runFactory?
  let vars ← programVars (← instantiateMVars (← getMainTarget))
  let tvars ← programTypedVars (← instantiateMVars (← getMainTarget))
  let annF : Expr → MetaM (Option Expr) := fun f => do
    match F with
    | some F => cfgAnn F tvars f
    | none => pure none
  let annL : Expr → Expr → MetaM (Option Expr) := fun f a => do
    match F, chk?, fac? with
    | some F, some chk, some fac => calleeLoopAnn F chk fac vars tvars f a
    | _, _, _ => pure none
  let cfg : VCGenCfg := { havoc := true, onHyp := coreOnHyp, annFor := annF }
  let cfg := { cfg with annForAt := annL, stopAt := closerStuck }
  replaceMainGoal (← runWithCommits cfg [← getMainGoal])

/-- Reads the entry facts of a certificate goal after `intro proc hp params ρ₀ wd ω h`, `h` the
    entry hypothesis and `hp` the lookup of the entry procedure: the inputs, outputs, `old`
    snapshots and preconditions hold their entry values (`entry_inputs`, `entry_outputs`,
    `entry_olds`, `entry_preconditions`) and the factory resolves Core's operators (`entry_ops`,
    as `hopsF`). Then generalizes the factory (`lean_vc_gen_factory`), runs `mid`, and processes
    the entry facts (`lean_vc_prep`). -/
syntax "lean_vc_entry " ident ident (" then " tacticSeq)? : tactic

macro_rules
  | `(tactic| lean_vc_entry $h $hp) => `(tactic| lean_vc_entry $h $hp then skip)
  | `(tactic| lean_vc_entry $h $hp then $mid) => `(tactic| (
    obtain rfl := Option.some.inj (($hp).symm.trans (rfl : _ = some _))
    have hF := ($h).2.2
    have hops := entry_ops hF
    have hi := entry_inputs $h
    have ho := entry_outputs $h
    have hold := entry_olds $h
    have hpre := entry_preconditions $h
    clear $h
    lean_vc_gen_factory
    have hopsF := hF ▸ hops
    ($mid)
    lean_vc_prep [hi, ho, hold, hpre]))

/-- Simplifies the failure readings `EPost.noFail` and `EPost.partial`, and the definitions `ds`,
    in every goal the generator leaves, and reduces each to leaf goals (`lean_vc_loop`). -/
syntax "lean_vc_finish" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| lean_vc_finish) => `(tactic| lean_vc_finish [])
  | `(tactic| lean_vc_finish [$ds,*]) => `(tactic| (
    all_goals (try simp only [EPost.noFail, EPost.partial, $ds,*])
    all_goals lean_vc_loop))

/-- Proves a certificate statement `CompCert p q a` with the generic VC generator. -/
macro "lean_wp_comp" : tactic => `(tactic| lean_vc_timed (
  intro proc hp params ρ₀ wd ω h
  lean_vc_entry h hp
  lean_wp_run
  lean_vc_finish))

/-- Adds the fact `hopsF` that the factory declared before the procedure, over the default base
    `Core.Factory`, resolves Core's operators (`coreOpsResolve_factoryBeforeProcedure`), then
    generalizes that factory to a variable `F` in the goal and every hypothesis. -/
elab "lean_vc_gen_factory_ops" : tactic => withMainContext do
  let g ← getMainGoal
  let some e := (← instantiateMVars (← g.getType)).find? (fun x =>
      x.isAppOfArity ``Core.Program.factoryBeforeProcedure 3 && x.appArg!.isConstOf ``Core.Factory)
    | throwError "lean_vc_gen_factory_ops: the goal names no Program.factoryBeforeProcedure \
        over Core.Factory"
  let pf := mkApp2 (mkConst ``coreOpsResolve_factoryBeforeProcedure) e.appFn!.appFn!.appArg!
    e.appFn!.appArg!
  let (_, g1) ← (← g.assert `hopsF (← inferType pf) pf).intro1
  let (_, _, g2) ← g1.withContext do
    g1.generalizeHyp #[{ expr := e, xName? := `F }] (← getLCtx).getFVarIds
  replaceMainGoal [g2]

/-- Splits the hypothesis `h : n = n₁ ∨ …` on the goal `g` into one goal per disjunct, with `n`
    replaced by the name. -/
meta partial def splitEqs (g : MVarId) (h : FVarId) : MetaM (List MVarId) := g.withContext do
  let ty ← instantiateMVars (← h.getType)
  if ty.isAppOfArity ``Or 2 then
    let gs ← g.cases h
    let mut out := []
    for sg in gs do
      let h' := sg.fields[0]!.fvarId!
      out := out ++ (← splitEqs sg.mvarId h')
    return out
  return [← subst g h]

/-- Splits the hypothesis `h : n ∈ [n₁, …]` into one goal per name, with `n` replaced by it. -/
elab "lean_wp_split_mem " h:ident : tactic => withMainContext do
  evalTactic (← `(tactic| simp only [List.mem_cons, List.not_mem_nil, or_false] at $h:ident))
  if (← getGoals).isEmpty then return
  withMainContext do
    let d ← getLocalDeclFromUserName h.getId
    replaceMainGoal (← splitEqs (← getMainGoal) d.fvarId)

/-- The calls `(name, type arguments)` in the expression `e`, read from its `CmdExt.call`
    literals. -/
meta partial def callKeysIn (e : Expr) (acc : Array (Expr × Expr) := #[]) : Array (Expr × Expr) :=
  if e.isAppOfArity ``Imperative.CmdExt.call 5 then acc.push (e.getArg! 1, e.getArg! 2)
  else match e with
    | .app f x => callKeysIn x (callKeysIn f acc)
    | .mdata _ b => callKeysIn b acc
    | _ => acc

/-- The bound on the number of instances `contractKeys` visits. -/
meta def contractKeysBound : Nat := 64

/-- The keys `(name, type arguments)` of the calls of the procedures `ns` that runs of the entry
    procedure `q` of the quoted program `pv` make: the calls in `q`'s body and, through every
    call, in the body of the instance of the callee it runs (`calleeLit`), the instance of an
    opaque callee excluded, whose call runs its contract. Fails beyond `contractKeysBound`
    instances. -/
meta def contractKeys (pv : Expr) (q : String) (ns : List String) : MetaM (Array Expr) := do
  let π ← mkAppM ``Core.Program.findProcByString? #[pv]
  let some entry ← evalCallee (mkApp π (mkStrLit q)) | throwError "contractKeys: no procedure {q}"
  let mut todo := callKeysIn (toExpr entry)
  let mut seen : Array (Expr × Expr) := #[]
  while h : todo.size > 0 do
    let (n, tys) := todo[todo.size - 1]
    todo := todo.pop
    if ← seen.anyM fun (m, us) => return (← isDefEq m n) && (← isDefEq us tys) then continue
    seen := seen.push (n, tys)
    if seen.size > contractKeysBound then
      throwError "contractKeys: more than {contractKeysBound} instances of callees"
    let (lit, _) ← calleeLit π n tys
    let body ← mkAppM ``Imperative.Procedure.body #[lit]
    let opq ← whnfD (← mkAppM ``Imperative.Body.isOpaque #[body])
    unless opq.isConstOf ``Bool.true do todo := callKeysIn lit todo
  let keys ← seen.filterM fun (n, _) => do
    let .lit (.strVal s) ← whnfD n | return false
    return ns.contains s
  keys.mapM fun (n, tys) => mkAppM ``Prod.mk #[n, tys]

/-- Refines a certificate statement by the theorem `thm` (`compCert_of_contracts` or
    `stepCert_of_contracts`) at the keys of the calls of the procedures `n₁, …` that runs of the
    entry procedure make (`contractKeys`). -/
elab "lean_wp_refine_contracts " thm:ident " [" ns:str,* "]" : tactic => withMainContext do
  let t ← whnfR (← instantiateMVars (← getMainTarget))
  let args := t.getAppArgs
  unless args.size == 3 do throwError "lean_wp_refine_contracts: not a certificate statement"
  let .lit (.strVal q) ← whnfD args[1]! | throwError "lean_wp_refine_contracts: no entry name"
  let keys ← contractKeys (← whnfD args[0]!) q (ns.getElems.toList.map (·.getString))
  let S ← mkListLit (mkConst ``CallKey) keys.toList
  evalTactic (← `(tactic| refine $thm $(← Term.exprToSyntax S) ?_ ?_))

/-- Adds, for each key `(n, tyArgs)` of `S`, the spec of the calls of `n` at `tyArgs` through the
    procedure environment that `h : MeetsContracts p F chk S D` describes, the instance of the
    callee read as a literal procedure (`calleeLit`). -/
elab "lean_wp_contract_specs " h:ident : tactic => withMainContext do
  let ty ← whnfR (← instantiateMVars (← getLocalDeclFromUserName h.getId).type)
  let args := ty.getAppArgs
  let π ← mkAppM ``Core.Program.findProcByString? #[args[0]!]
  for k in listElems (← whnfR args[3]!) do
    let k ← whnfR k
    let (n, tys) := (k.getArg! 2, k.getArg! 3)
    let (lit, pf) ← calleeLit π n tys
    evalTactic (← `(tactic| have := fun args md ρ post s =>
      wp_of_meetsContracts_proc (n := $(← Term.exprToSyntax n))
        (tyArgs := $(← Term.exprToSyntax tys)) (proc := $(← Term.exprToSyntax lit)) (args := args) (md := md) (ρ := ρ) (post := post)
        (s := s) $h (by simp) $(← Term.exprToSyntax pf)))

/-- Adds the hypothesis `h : Calls.typeInstantiatedCallee π n tyArgs = some lit` for the
    unfolding `callStep … (n, tyArgs) …` of the target, `lit` the literal instance of the callee
    (`calleeLit`), and refines the target by `wp_callStep_of_body h`. -/
elab "lean_wp_callStep_body " hπ:ident : tactic => withMainContext do
  let some c := wpProg? (← instantiateMVars (← getMainTarget)) | throwError "lean_wp_callStep_body"
  let c := c.headBeta
  unless c.isAppOf ``Imperative.Monadic.callStep do throwError "lean_wp_callStep_body: no callStep"
  let args := c.getAppArgs
  let key ← whnfR args[args.size - 4]!
  let (_, pf) ← calleeLit args[args.size - 8]! (key.getArg! 2) (key.getArg! 3)
  let hty ← inferType pf
  evalTactic (← `(tactic| have $hπ:ident : $(← Term.exprToSyntax hty) := $(← Term.exprToSyntax pf)))
  evalTactic (← `(tactic| refine wp_callStep_of_body $hπ ?_))

/-- Proves the contracts goal of `compCert_of_contracts` and `stepCert_of_contracts` at the keys
    `S` of `hD : MeetsContracts p F chk S D`: one goal per key, the body of the callee's instance
    from every entry store satisfying its `requires`, with nested calls read through the
    contracts, reduced by the generic VC generator on the compositional semantics and closed by
    `lean_vc_loop` and `lean_vc_close`, or, for a leaf of the divergence reading, of the `stuck`
    reading or of a variable the entry store does not define, which a body's local variables leave
    after the projection of its final store, by `trivial`, `noFail_stuck` or
    `Option.not_isSome_iff_eq_none`. -/
macro "lean_wp_contract_bodies" : tactic => `(tactic| (
  intro wd D hD
  lean_vc_gen_factory_ops
  lean_wp_contract_specs hD
  clear hD
  intro k hk args md ρ s hpre
  lean_wp_split_mem hk
  all_goals
    lean_wp_callStep_body hπ
    intro σAO he s'
    obtain ⟨hfac, hentry⟩ := hpre
    have hfacts := hentry _ hπ σAO he
    clear hentry hπ
    obtain ⟨hin, hout, hold, hpr⟩ := hfacts
    lean_vc_prep [hin, hout, hold, hpr, hfac]
    lean_wp_run
  all_goals (try simp only [EPost.noFail, EPost.partial])
  all_goals lean_vc_loop
  all_goals first
    | lean_vc_close
    | exact trivial
    | exact noFail_stuck _
    | exact (Option.not_isSome_iff_eq_none.1 ‹_›).symm))

/-- Proves a certificate statement `CompCert p q a` whose entry procedure calls the procedures
    `n₁, …` (its callee closure) by reading every call of them through the callees' Core
    contracts (`compCert_of_contracts`), at the keys of the calls runs of `q` make
    (`lean_wp_refine_contracts`): one goal per key (`lean_wp_contract_bodies`), and the entry
    procedure's run, with calls read through the contracts. Each goal is reduced by the generic
    VC generator and closed by `lean_vc_loop` and `lean_vc_close`. -/
macro "lean_wp_comp_calls" " [" ns:str,* "]" : tactic => `(tactic| lean_vc_timed (
  lean_wp_refine_contracts compCert_of_contracts [$ns,*]
  · lean_wp_contract_bodies
  · intro proc hp params ρ₀ wd ω h hCM
    lean_vc_entry h hp then
      lean_wp_contract_specs hCM
      clear hCM
    lean_wp_run
    lean_vc_finish
    all_goals lean_vc_close))

end -- public section

end Core.Monadic.LeanVCGen
