/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Monadic.LeanVCGen.Claims
public import Strata.Languages.Core.Monadic.LeanVCGen.Closers
public import Strata.Languages.Core.Monadic.LeanVCGen.Annotations
public import Strata.Languages.Core.Monadic.LeanVCGen.StepLoops
public import Strata.Languages.Core.Monadic.LeanVCGen.StepCalls
public import Strata.Languages.Core.Monadic.LeanVCGen.CompWP
public import Strata.Languages.Core.CallGraph
public import Strata.DL.Semantics.Monadic.VCGen.Tactic
public meta import Lean.Elab.Tactic
public meta import Lean.Meta.Tactic.Unfold
public meta import Strata.DL.Semantics.Monadic.VCGen.Tactic
public meta import Strata.Languages.Core.Monadic.LeanVCGen.Closers
public meta import Strata.Languages.Core.Monadic.LeanVCGen.CompWP

/-! # The generic VC generator on the machine semantics (`lean-step`)

`lean_wp_step [l₁, …]` proves a certificate statement `StepCert p q a` with the generic generator
`wp_vcgen` (`runWPVCGen`) on the machine run `verifyProcedure`, whose body is
`iter (Machine.step …)`. The generator unfolds `verifyProcedure`, `denote` and the machine's step;
the only per-program input is the annotation of the machine's iteration:

- for a CFG entry body `g`, cut points at the labels `l₁, …` (the caller passes `cutPoints g`): a
  configuration is a cut when it has no call frames, belongs to `q` and enters the block of a cut
  label (`machineCut`); the cut configurations are the members of `machineShapes`, and the
  invariant at one is `cfgInvOf` of its block, with its CFG pinned to `g`, and the stored types
  of the procedure's parameters declared `int` or `bool` (`TyEqs`; `machineJ`, `machineAnn`);
- for a structured entry body, cuts at its loops, at any depth (`loopAnnD` over the sites
  `sitesBodyD`): the invariant at a loop is its `invariant` clauses, with the entry store of the
  body's outer block pinned to the entry store (`loopJ`), the variables that the store of the
  loop's environment and the entry stores of the enclosing blocks define, read from the body's
  syntax, and the types of the variables of the loop's environment declared `int` or `bool`, read
  from the procedure's parameters and the body's syntax (`domJ`). Every iteration puts the loop
  under one more wrapper `.seq _ []`, so a cut obligation the generator reaches mentions a symbolic number of wrappers
  (`plugCtx`, at which the generator stops); `lean_wp_step_run` closes it by
  `wpUntil_loop_unpadD`, which removes the wrappers, and runs the generator again;
- for a structured entry body without a loop, no annotation: the generator unfolds the iteration
  step by step, without deciding a cut test at every step.

Two loops with the same context and statement have the same cut configurations; the invariant
holds the defined-variable facts of each as a disjunct (`domJs`). The hypothesis hook splits a cut
invariant into one goal per disjunct (`stepOnHyp`), and `lean_wp_step_close` proves the invariant
at the arrival at a cut by one of its disjuncts.

`lean_wp_step` inlines calls: the generator steps the pushed frame of the callee. A call of an
opaque callee runs its contract inside the machine's step (`opaqueCall`), at which the generator
stops for `wp_opaqueCall` to read it (`readStuck`) and resumes; at the lookup of a polymorphic
callee it stops for `readPoly` to evaluate the instance, and resumes. It refuses,
before running the generator, a callee that is recursive or has a loop (`stepRefusal?`, read from
the quoted program): the machine runs a callee loop under a call frame, with a symbolic list of
pending events. `lean_wp_step_calls`
reads the calls of such callees, and of the procedures they call, through their Core contracts
(`stepCert_of_contracts`): it proves each callee's body against its contract on the compositional
semantics (`lean_wp_contract_bodies`), and runs the generator on the machine run of the entry
procedure, stopping at a state whose active command calls one of them (`callStop`) to read the call
through the procedures' meaning (`wp_mrun_call`), the contracts' specs and the commit of its events
(`wp_commit_of_allAcc`). The iteration of an entry procedure without a loop is unannotated. The
iteration of an entry procedure with a loop is read through the cut points of `lean_wp_step` with
divergence allowed (`wp_spec_iter_untilCuts`): a contract does not say that a call ends, so every
run from a cut is read as the run up to the next cut (`iterUntil`), whose obligation constrains
only the runs that end. The generator steps it by `wp_spec_iterUntil` and `wp_spec_stepUntil`,
reads a contracted call in it by `wp_until_call`, and a cut obligation at a structured loop under
wrappers by `wp_stepUntil_loop_unpadD`; no machine state with call frames is a cut
(`machineCut_frames`, `loopCut_frames`).

Key definitions: `machineCut`, `machineJ`, `machineShapes`, `machineAnn`,
`lean_wp_step`, `lean_wp_step_calls`; `loopAnnD` and `wpUntil_loop_unpadD` are in `StepLoops`,
`wp_mrun_call`, `wp_until_call` and `stepCert_of_contracts` in `StepCalls`. Key theorems:
`machineCut_cover`, `machineCut_frames`.
-/

namespace Core.Monadic.LeanVCGen

open Imperative.Monadic Strata.Semantics.Monadic

public section

/-- The machine configurations of Core's runs. -/
abbrev CMachine := Machine Core.Expression Core.Monadic.Ref Core.Procedure.Header

/-- The cut test of the machine: no call frames, the procedure `q`, and the entry into a block
    whose label is in `cuts`. -/
@[expose] def machineCut (q : String) (cuts : List String) : CMachine → Bool
  | ⟨[], q', .cfg (.atBlock _ l _)⟩ => q' == q && cuts.contains l
  | _ => false

/-- The invariant at a cut configuration: its CFG is `g`, the invariant `cfgInvOf` of its
    block's label holds of its environment, and so do the stored types of the typed variables
    `ts` (`TyEqs`), so that a variable the invariant does not mention keeps its type across the
    cut. -/
@[expose] def machineJ (F : Lambda.Factory Core.CoreLParams) (g : Core.DetCFG)
    (ts : List (Expression.Ident × Lambda.LMonoTy)) :
    CMachine → MState Core.Expression Core.Monadic.Ref → Prop
  | ⟨_, _, .cfg (.atBlock g' l ρ)⟩, _ => g' = g ∧ cfgInvOf F g l ρ [] ∧ TyEqs ρ ts
  | _, _ => False

/-- The cut configurations of the labels `cuts` of `q`, with their CFG and environment open. -/
@[expose] def machineShapes (q : String) (cuts : List String) :
    List (Core.DetCFG × REnv Core.Expression Core.Monadic.Ref → CMachine) :=
  cuts.map fun l θ => ⟨[], q, .cfg (.atBlock θ.1 l θ.2)⟩

/-- Every configuration that `machineCut q cuts` accepts is a member of `machineShapes q cuts`. -/
theorem machineCut_cover (q : String) (cuts : List String) (m : CMachine)
    (h : machineCut q cuts m = true) : ∃ sh ∈ machineShapes q cuts, ∃ θ, m = sh θ := by
  match m, h with
  | ⟨[], q', .cfg (.atBlock g l ρ)⟩, h =>
    simp only [machineCut, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
    exact ⟨_, List.mem_map.2 ⟨l, h.2, rfl⟩, (g, ρ), by rw [h.1]⟩
  | ⟨[], _, .stmt _⟩, h | ⟨[], _, .cfg (.inBlock ..)⟩, h | ⟨[], _, .cfg (.terminal _)⟩, h
  | ⟨_ :: _, _, _⟩, h => simp [machineCut] at h

/-- No machine state with call frames is a cut of `machineCut`. -/
theorem machineCut_frames (q : String) (cuts : List String) (m : CMachine) (h : m.frames ≠ []) :
    machineCut q cuts m = false := by
  obtain ⟨_ | _, _, _⟩ := m
  · exact absurd rfl h
  · rfl

/-- The annotation of the machine's iteration for the CFG entry body `g` of `q`, with cut points
    at the labels `cuts`, the invariants of their blocks over the factory `F` and the stored types
    of the typed variables `ts`. -/
@[expose, instance_reducible] def machineAnn (F : Lambda.Factory Core.CoreLParams)
    (g : Core.DetCFG) (ts : List (Expression.Ident × Lambda.LMonoTy)) (q : String)
    (cuts : List String) (π : String → Option Core.Procedure) (mode : CallMode)
    (chk : Imperative.Event Core.Expression → Bool) :
    IterAnn (Machine.step Core.Monadic.Ref π mode chk) :=
  ⟨.cuts (machineCut q cuts) (machineJ F g ts) _ (machineShapes q cuts)
    (machineCut_cover q cuts)⟩

/-! The definitions the closers unfold on the leaves of `lean_wp_step`: the cut invariants, the
block and the loop place they read, the cut configurations, and the final environment of a body,
whose postcondition events the run commits. -/
attribute [lean_wp] machineJ cfgInvOf headAsserts blockAt Imperative.Body.finalEnv
  Imperative.projectStore Option.elim_some Option.elim_none loopJ MConfig.leaf? leaf?_plugCtx
  leaf?_padN toCfg outerStore? outerStore?_padN plugCtx List.headD_cons List.tail_cons
  loopJD domJ domJs DomEqs DomEq TyEqs blockStores DSite.sites isSome_update isSome_project erase
  erase_padN


/-- Evaluates a site match `matchB K L c` to a Boolean when it reduces: the context `K`, the loop
    `L` and the structure of `c` are literals, its stores and environments are not read. -/
dsimproc reduceMatchB (matchB _ _ _) := fun e => do
  let r ← Lean.Meta.withTransparency .default <| Lean.Meta.whnf e
  if r.isConstOf ``Bool.true || r.isConstOf ``Bool.false then return .done r
  return .continue

end -- public section

open Lean Meta Elab Tactic

/-- The program, the entry procedure's name and its literal, from the hypothesis
    `p.findProcByString? q = some proc`. -/
meta def entryProc? : TacticM (Option (Expr × Expr × Expr)) := withMainContext do
  for d in ← getLCtx do
    let ty ← instantiateMVars d.type
    let some (_, lhs, rhs) := ty.eq? | continue
    if lhs.isAppOfArity ``Core.Program.findProcByString? 2 && rhs.isAppOfArity ``Option.some 2 then
      return some (lhs.appFn!.appArg!, lhs.appArg!, rhs.appArg!)
  return none

/-- The hypothesis hook of `lean_wp_step`: unfolds `machineJ`, then simplifies as `vcHyps`; the
    invariant `loopJD` of a cut is split into one goal per site it may be (`domJs`). -/
meta def stepOnHyp (g : MVarId) (h : FVarId) : MetaM (List MVarId) := do
  let ty ← g.withContext do instantiateMVars (← h.getType)
  let g ← g.withContext do
    if ty.isAppOf ``machineJ then unfoldLocalDecl g h ``machineJ else pure g
  let old := (Std.HashSet.ofArray (← g.getDecl).lctx.getFVarIds).erase h
  let gs ← vcHyps old g
  unless ty.isAppOf ``loopJD do return gs
  let mut out := []
  for g' in gs do
    let split ← g'.casesRec fun d => do
      return !old.contains d.fvarId && (← instantiateMVars d.type).isAppOfArity ``Or 2
    if split.length == 1 then out := out ++ split
    else for g'' in split do out := out ++ (← vcHyps old g'')
  return out

/-- The first string literal inside `e`. -/
meta def firstStr? (e : Expr) : Option String :=
  match e.find? fun x => x matches .lit (.strVal _) with
  | some (.lit (.strVal s)) => some s
  | _ => none

/-- The procedure literals of a quoted program, by name. -/
meta def procLits (pv : Expr) : Array (String × Expr) :=
  let rec go (e : Expr) (acc : Array (String × Expr)) : Array (String × Expr) :=
    if e.isAppOfArity ``Imperative.Procedure.mk 8 then
      match firstStr? (e.getArg! 5) with
      | some n => acc.push (n, e.getArg! 7)
      | none => acc
    else match e with
      | .app f x => go x (go f acc)
      | _ => acc
  go pv #[]

/-- The names of the procedures called in a body literal. -/
meta def callsIn (body : Expr) : List String :=
  let rec go (e : Expr) (acc : List String) : List String :=
    if e.isAppOf ``Imperative.CmdExt.call then
      match firstStr? e with
      | some n => if acc.contains n then acc else acc ++ [n]
      | none => acc
    else match e with
      | .app f x => go x (go f acc)
      | _ => acc
  go body []

/-- Whether a body literal is opaque (`Body.isOpaque`): a call of it runs its contract
(`opaqueCall`), not its body. -/
meta def litOpaque (body : Expr) : MetaM Bool := do
  return (← whnfD (← mkAppM ``Imperative.Body.isOpaque #[body])).isConstOf ``Bool.true

/-- Whether a body literal has a loop: a structured loop, or a cut point of a CFG body (a CFG
body whose cut points do not reduce counts as having one). -/
meta def litHasLoop (body : Expr) : MetaM Bool := do
  if body.isAppOf ``Imperative.Body.cfg then
    let cs ← whnfD (← mkAppM ``cutPoints #[(body.getArg! 2)])
    return !cs.isAppOf ``List.nil
  return (body.find? (·.isAppOf ``Imperative.Stmt.loop)).isSome

/-- Why `lean_wp_step` refuses the entry procedure `q` of the quoted program `pv`, if it does: a
callee whose body its calls run that is missing, recursive or has a loop. A call of an opaque
callee runs its contract, not its body, so the search does not enter it. Read from the literal,
evaluating only `Body.isOpaque`. -/
meta def stepRefusal? (pv : Expr) (q : String) : MetaM (Option String) := do
  let procs := procLits pv
  let some _ := procs.find? (·.1 == q) | return some s!"no procedure {q}"
  -- depth-first over the callees, with the path for recursion
  let rec visit (fuel : Nat) (path : List String) (n : String) : MetaM (Option String) := do
    match fuel with
    | 0 => return some "call graph too deep"
    | fuel + 1 =>
      if path.contains n then return some s!"recursive callee {n}"
      let some (_, b) := procs.find? (·.1 == n) | return some s!"no procedure {n}"
      if !path.isEmpty && (← litOpaque b) then return none
      if !path.isEmpty && (← litHasLoop b) then return some s!"loop in the callee {n}"
      for m in callsIn b do
        if let some why ← visit fuel (n :: path) m then return some why
      return none
  visit (procs.size + 1) [] q

/-- The inputs and outputs of the procedure literal `lit`, with their declared types. -/
meta def procParams (lit : Expr) : MetaM Expr := do
  let hdr ← mkAppM ``Imperative.Procedure.header #[lit]
  mkAppM ``HAppend.hAppend
    #[← mkAppM ``ListMap.toList #[← mkAppM ``Core.Procedure.Header.inputs #[hdr]],
      ← mkAppM ``ListMap.toList #[← mkAppM ``Core.Procedure.Header.outputs #[hdr]]]

/-- The inputs and outputs of the procedure literal `lit` declared `int` or `bool`, with their
    types (`baseTyped`), reduced to a literal: the typed variables of the cut invariant of a CFG
    body (`machineJ`). -/
meta def cfgTyped (lit : Expr) : MetaM Expr := do
  Meta.reduce (← mkAppM ``baseTyped #[← procParams lit])

/-- The loop sites of the structured body `ss` of the procedure literal `lit`, with the
    procedure's inputs and outputs as the parameters whose types the sites carry (`sitesBodyD`),
    reduced to a literal. -/
meta def bodySites (lit ss : Expr) : MetaM Expr := do
  Meta.reduce (← mkAppM ``sitesBodyD #[← procParams lit, ss])

/-- The bound on the rule applications of one generator run in `lean_wp_step_run` and
    `lean_wp_step_run_calls`; a run that exceeds it fails with `vcgenBoundMessage`, which the
    driver reports as the reason `steps`. Each machine step the generator takes unfolds
    `Machine.step` and, at an active configuration, the `Machine.advance` its last case calls, so
    a run on the machine semantics takes more rule applications than the same program on the
    compositional semantics; the bound leaves room above the largest run of the tests and the
    examples. -/
meta def stepVCGenBound : Nat := 40000

/-- Whether the target `t` is a cut obligation `wpUntil` whose configuration is wrapped by
    `plugCtx`: the goals the generator leaves to `lean_wp_step_run`. -/
meta def plugStuck (t : Expr) : MetaM Bool :=
  pure (t.isAppOfArity ``Strata.Semantics.Monadic.wpUntil 12 &&
    ((t.getArg! 10).find? (·.isConstOf ``plugCtx)).isSome)

/-- Refuses programs outside the fragment, adds the annotation of the machine's iteration (for a
CFG entry body with the cut labels `cs`, or for the loops of a structured entry body that has
some), and runs the generator, removing the wrappers of the cut obligations it stops at
(`wpUntil_loop_unpadD`) and running it again on them. -/
elab "lean_wp_step_run" " [" cs:str,* "]" : tactic => withMainContext do
  let some (p, q, lit) ← entryProc? | throwError "lean_wp_step: no entry procedure"
  let some qs := firstStr? q | throwError "lean_wp_step: the entry name is not a literal"
  if let some why ← stepRefusal? (← whnfD p) qs then
    throwError "lean_wp_step: unsupported: {why}"
  let body ← whnfD (← mkAppM ``Imperative.Procedure.body #[lit])
  if body.isAppOf ``Imperative.Body.cfg then
    let cuts ← mkListLit (mkConst ``String) (cs.getElems.toList.map fun s => mkStrLit s.getString)
    let F ← getLocalDeclFromUserName `F
    let ty ← Term.elabType (← `(∀ (π : String → Option Core.Procedure)
      (mode : Imperative.Monadic.CallMode) (chk : Imperative.Event Core.Expression → Bool),
      Strata.Semantics.Monadic.IterAnn
        (Imperative.Monadic.Machine.step Core.Monadic.Ref π mode chk)))
    let val ← mkAppM ``machineAnn #[F.toExpr, (body.getArg! 2), ← cfgTyped lit, q, cuts]
    let full ← forallTelescope ty fun xs _ => do mkLambdaFVars xs (mkAppN val xs)
    let (_, gl) ← (← (← getMainGoal).define `ann ty full).intro1P
    replaceMainGoal [gl]
  let sites ← if body.isAppOf ``Imperative.Body.structured then
      bodySites lit (body.getArg! 2)
    else pure (mkConst ``List.nil)
  if body.isAppOf ``Imperative.Body.structured && !sites.isAppOf ``List.nil then
    let F ← getLocalDeclFromUserName `F
    let ty ← Term.elabType (← `(∀ (π : String → Option Core.Procedure)
      (mode : Imperative.Monadic.CallMode) (chk : Imperative.Event Core.Expression → Bool),
      Strata.Semantics.Monadic.IterAnn
        (Imperative.Monadic.Machine.step Core.Monadic.Ref π mode chk)))
    let some ρ₀ := (← getLCtx).findDecl? fun d =>
        if d.type.isAppOfArity ``Imperative.Env 1 then some d.toExpr else none
      | throwError "lean_wp_step: no entry environment"
    let σ₀ ← mkAppM ``Imperative.Monadic.REnv.store
      #[← mkAppM ``Imperative.Monadic.REnv.ofEnv #[ρ₀]]
    let val ← mkAppM ``loopAnnD #[F.toExpr, σ₀, q, sites]
    let full ← forallTelescope ty fun xs _ => do mkLambdaFVars xs (mkAppN val xs)
    let (_, gl) ← (← (← getMainGoal).define `ann ty full).intro1P
    replaceMainGoal [gl]
  withMainContext do
    let stop : Expr → MetaM Bool := fun t => do
      return (← plugStuck t) || (← opaqueStuck t.headBeta) || (← polyStuck t.headBeta)
    let cfg : VCGenCfg :=
      { havoc := true, bound := stepVCGenBound, onHyp := stepOnHyp, stopAt := stop }
    let mut todo ← runWPVCGen cfg (← getMainGoal)
    let mut leaves : Array MVarId := #[]
    let mut rounds := 0
    while !todo.isEmpty do
      rounds := rounds + 1
      if rounds > 1000 then throwError "lean_wp_step: too many unpadding rounds"
      let mut next := []
      for g in todo do
        let t ← g.withContext do instantiateMVars (← g.getType)
        if ← g.withContext do return (← opaqueStuck t.headBeta) || (← polyStuck t.headBeta) then
          for g' in ← readStuck g do
            next := next ++ (← runWPVCGen cfg g')
        else if ← plugStuck t then
          let gs ← applyRule g (← mkConstWithFreshMVarLevels ``wpUntil_loop_unpadD)
          for g' in gs do
            if ← g'.isAssigned then continue
            setGoals [g']
            evalTactic (← `(tactic| simp only [toCfg, strip, plugCtx, List.nil_append]))
            for g'' in ← getGoals do
              next := next ++ (← runWPVCGen cfg g'')
        else leaves := leaves.push g
      todo := next
    replaceMainGoal leaves.toList

/-- The name of the procedure that the active command of the configuration `c` calls, if it is a
    call: through `seq` and `block` contexts, or the first command of a CFG block. Read up to
    reducible unfolding, beta and projections only (`whnfR`). -/
meta partial def activeCall? (c : Expr) : MetaM (Option String) := do
  let c ← whnfR c
  if c.isAppOfArity ``Imperative.Monadic.MAnyConfig.stmt 4 then go c.appArg!
  else if c.isAppOfArity ``Imperative.Monadic.MAnyConfig.cfg 4 then
    let b ← whnfR c.appArg!
    unless b.isAppOfArity ``Imperative.Monadic.MCFGConfig.inBlock 8 do return none
    let cs ← whnfR (b.getArg! 5)
    if cs.isAppOfArity ``List.cons 3 then callee (cs.getArg! 1) else return none
  else return none
where
  go (c : Expr) : MetaM (Option String) := do
    let c ← whnfR c
    if c.isAppOfArity ``Imperative.Monadic.MConfig.stmt 5 then
      let st ← whnfR (c.getArg! 3)
      if st.isAppOfArity ``Imperative.Stmt.cmd 3 then callee st.appArg! else return none
    else if c.isAppOfArity ``Imperative.Monadic.MConfig.seq 5 then go (c.getArg! 3)
    else if c.isAppOfArity ``Imperative.Monadic.MConfig.block 6 then go c.appArg!
    else return none
  callee (cmd : Expr) : MetaM (Option String) := do
    let cmd ← whnfR cmd
    unless cmd.isAppOfArity ``Imperative.CmdExt.call 5 do return none
    match ← whnfR (cmd.getArg! 1) with
    | .lit (.strVal n) => return some n
    | _ => return none

/-- Whether the target `t` is a `wp` goal of the machine run from a state whose active command is
    a call of one of the procedures `ns`: the calls `lean_wp_step_run_calls` reads through the
    procedures' meaning (`wp_mrun_call`). -/
meta def callStop (ns : List String) (t : Expr) : MetaM Bool := do
  let some c := wpProg? t | return false
  let c := c.headBeta
  unless c.isAppOf ``Strata.Semantics.Monadic.iter && c.getAppNumArgs == 7 do return false
  let m ← whnfR c.appArg!
  unless m.isAppOfArity ``Imperative.Monadic.Machine.mk 8 do return false
  match ← activeCall? m.appArg! with
  | some n => return ns.contains n
  | none => return false

/-- Whether the target `t` is a `wp` goal of the machine run from a state, unannotated: the
    iteration of the entry body that `lean_wp_step_run_calls` reads through cut points. -/
meta def machIterStop (t : Expr) : MetaM Bool := do
  let some c := wpProg? t | return false
  let c := c.headBeta
  return c.isAppOf ``Strata.Semantics.Monadic.iter && c.getAppNumArgs == 7 &&
    (c.getArg! 5).getAppFn.isConstOf ``Imperative.Monadic.Machine.step

/-- The program of a `wp` goal of a run up to the next cut, `iterUntil` or `stepUntil`, if `t` is
    one. -/
meta def untilProg? (t : Expr) : Option Expr := do
  let c := (← wpProg? t).headBeta
  if (c.isAppOf ``Strata.Semantics.Monadic.iterUntil ||
      c.isAppOf ``Strata.Semantics.Monadic.stepUntil) && c.getAppNumArgs == 8 then some c
  else none

/-- The cut test, the invariant, the families of cut configurations and their cover, and the proof
that no machine state with call frames is a cut, of the entry procedure `q` with the body `body`:
the cut points `cs` of a CFG body (`machineCut`, `machineJ`), or the loops of a structured body
(`loopCut`, `loopJD`). -/
meta def untilAnn (q lit body : Expr) (cs : List String) :
    TacticM (Expr × Expr × Expr × Expr × Expr) := withMainContext do
  let F := (← getLocalDeclFromUserName `F).toExpr
  if body.isAppOf ``Imperative.Body.cfg then
    let cuts ← mkListLit (mkConst ``String) (cs.map mkStrLit)
    return (← mkAppM ``machineCut #[q, cuts],
      ← mkAppM ``machineJ #[F, (body.getArg! 2), ← cfgTyped lit],
      ← mkAppM ``machineShapes #[q, cuts], ← mkAppM ``machineCut_cover #[q, cuts],
      ← mkAppM ``machineCut_frames #[q, cuts])
  let sites ← bodySites lit (body.getArg! 2)
  let some ρ₀ := (← getLCtx).findDecl? fun d =>
      if d.type.isAppOfArity ``Imperative.Env 1 then some d.toExpr else none
    | throwError "lean_wp_step: no entry environment"
  let σ₀ ← mkAppM ``Imperative.Monadic.REnv.store #[← mkAppM ``Imperative.Monadic.REnv.ofEnv #[ρ₀]]
  let ss ← mkAppM ``DSite.sites #[sites]
  return (← mkAppM ``loopCut #[q, ss], ← mkAppM ``loopJD #[F, σ₀, sites],
    ← mkAppM ``loopShapes #[q, ss], ← mkAppM ``loopCut_cover #[q, ss],
    ← mkAppM ``loopCut_frames #[q, ss])

/-- Closes a side goal of a rule of `lean_wp_step_run_calls` that is not a `wp` goal: an equation
    by reflexivity, `True`, or the unfinished statement configuration of a loop. -/
meta def closeSide (g : MVarId) : TacticM Unit := do
  if ← g.isAssigned then return
  let ty ← instantiateMVars (← g.getType)
  if ty.isAppOfArity ``Eq 3 then g.refl; return
  if ← isDefEq ty (mkConst ``True) then g.assign (mkConst ``True.intro); return
  if ty.isAppOf ``Imperative.Monadic.MConfig.NonFinal then
    g.assign (← mkAppM ``Imperative.Monadic.MConfig.nonFinal_stmt #[ty.appArg!.appFn!.appArg!,
      ty.appArg!.appArg!])
    return
  throwError "lean_wp_step: unexpected side goal {ty}"

/-- Runs the generator on the machine run of the entry body, reading the calls of the procedures
`n₁, …` through the procedures' meaning, and a commit of an event list that is not a literal list
by `wp_commit_of_allAcc`.

For an entry body without a loop, the machine's iteration is unannotated: at a machine state whose
active command is such a call (`callStop`), `wp_mrun_call` replaces the machine run by the call's
meaning, which the local specs of the contracts read, followed by the delivery of its events and
the machine run from the caller.

For an entry body with a loop, the machine's iteration is read through cut points with divergence
allowed (`wp_spec_iter_untilCuts`), at the cut points `l₁, …` of a CFG body or at the loops of a
structured body (`untilAnn`): every run between two cuts is a run up to the next cut,
`iterUntil` or `stepUntil`, stepped by `wp_spec_iterUntil` and `wp_spec_stepUntil`; a call read
through the procedures' meaning is read by `wp_until_call`, and a cut obligation at a loop under
wrappers by `wp_stepUntil_loop_unpadD`. -/
elab "lean_wp_step_run_calls" " [" ns:str,* "]" " [" cs:str,* "]" : tactic => withMainContext do
  let names := ns.getElems.toList.map (·.getString)
  let some (_, q, lit) ← entryProc? | throwError "lean_wp_step: no entry procedure"
  let body ← whnfD (← mkAppM ``Imperative.Procedure.body #[lit])
  let loops ← litHasLoop body
  let ann ← if loops then some <$> untilAnn q lit body (cs.getElems.toList.map (·.getString))
    else pure none
  let stop : Expr → MetaM Bool := fun t => do
    return (← closerStuck t.headBeta) || (← callStop names t) ||
      (loops && ((← machIterStop t) || (untilProg? t).isSome))
  let cfg : VCGenCfg :=
    { havoc := true, bound := stepVCGenBound, onHyp := stepOnHyp, stopAt := stop }
  let mut todo ← runWPVCGen cfg (← getMainGoal)
  let mut leaves : Array MVarId := #[]
  let mut rounds := 0
  while !todo.isEmpty do
    rounds := rounds + 1
    if rounds > 1000 then throwError "lean_wp_step: too many call rounds"
    let mut next := []
    for g in todo do
      let t ← g.withContext do instantiateMVars (← g.getType)
      let mut gs : List MVarId := []
      if ← g.withContext (closerStuck t.headBeta) then
        for g' in ← readStuck g do
          next := next ++ (← runWPVCGen cfg g')
      else if ← g.withContext (callStop names t) then
        gs ← applyRule g (← mkConstWithFreshMVarLevels ``wp_mrun_call)
      else if let some (cut, J, shapes, cover, frames) := ann then
        if ← g.withContext (machIterStop t) then
          let f := ((wpProg? t).get!.headBeta.getArg! 5)
          gs ← applyRule g (← mkAppOptM ``wp_spec_iter_untilCuts
            #[none, none, none, none, none, f, cut, J, none, shapes, cover])
        else if let some c := untilProg? t then
          let m := c.appArg!
          if c.isAppOf ``Strata.Semantics.Monadic.stepUntil then
            if (m.find? (·.isConstOf ``plugCtx)).isSome then
              for g' in ← applyRule g (← mkConstWithFreshMVarLevels ``wp_stepUntil_loop_unpadD) do
                if ← g'.isAssigned then continue
                if (← instantiateMVars (← g'.getType)).isAppOf ``Strata.Semantics.Monadic.wp then
                  setGoals [g']
                  evalTactic (← `(tactic| simp only [toCfg, strip, plugCtx, List.nil_append]))
                  gs := gs ++ (← getGoals)
                else closeSide g'
            else gs ← applyRule g (← mkConstWithFreshMVarLevels ``wp_spec_stepUntil)
          else
            let mw ← whnfR m
            let call ← if mw.isAppOfArity ``Imperative.Monadic.Machine.mk 8 then
                activeCall? mw.appArg! else pure none
            if call.any names.contains then
              gs ← applyRule g (mkAppN (← mkConstWithFreshMVarLevels ``wp_until_call)
                #[← mkFreshExprMVar none, ← mkFreshExprMVar none, cut, frames])
            else gs ← applyRule g (← mkConstWithFreshMVarLevels ``wp_spec_iterUntil)
        else leaves := leaves.push g
      else leaves := leaves.push g
      for g' in gs do
        if ← g'.isAssigned then continue
        if (← instantiateMVars (← g'.getType)).isAppOf ``Strata.Semantics.Monadic.wp then
          next := next ++ (← runWPVCGen cfg g')
        else if (← instantiateMVars (← g'.getType)).isForall ||
            (← instantiateMVars (← g'.getType)).isAppOf ``ite then
          next := next ++ (← runWPVCGen cfg g')
        else closeSide g'
    todo := next
  replaceMainGoal leaves.toList

/-- Closes a leaf of `lean_wp_step_vcgen` by `lean_vc_close`, or a disjunction, the facts of one of
the sites with the same context and loop (`domJs`), by one of its disjuncts. -/
syntax "lean_wp_step_close" : tactic

macro_rules
  | `(tactic| lean_wp_step_close) => `(tactic| first
    | lean_vc_close
    | (refine Or.inl ?_; lean_vc_loop; all_goals lean_wp_step_close)
    | (refine Or.inr ?_; lean_vc_loop; all_goals lean_wp_step_close))

/-- Proves `StepCert p q a` for an entry procedure `q` whose callee closure has a callee that is
recursive or has a loop, reading the calls of the procedures `n₁, …` (closed under callees) through
their Core contracts (`stepCert_of_contracts`) at the type arguments of the calls runs of `q` make
(`lean_wp_refine_contracts`): one goal per such instance, its body on the compositional semantics
(`lean_wp_contract_bodies`), and the machine run of `q`, with those calls
read through the procedures' meaning (`lean_wp_step_run_calls`) and the other calls inlined.
`l₁, …` are the cut points of a CFG entry body. -/
macro "lean_wp_step_calls" " [" ns:str,* "]" " [" cs:str,* "]" : tactic =>
  `(tactic| lean_vc_timed (
  lean_wp_refine_contracts stepCert_of_contracts [$ns,*]
  · lean_wp_contract_bodies
  · intro proc hp params ρ₀ wd ω h hCM
    lean_vc_entry h hp then
      lean_wp_contract_specs hCM
      clear hCM
    lean_wp_step_run_calls [$ns,*] [$cs,*]
    lean_vc_finish [machineJ]
    all_goals lean_wp_step_close))

/-- `lean_wp_step_calls [n₁, …] []`. -/
macro "lean_wp_step_calls" " [" ns:str,* "]" : tactic =>
  `(tactic| lean_wp_step_calls [$ns,*] [])

/-- Reduces `StepCert p q a`, for an entry procedure `q` inside the fragment of
`stepRefusal?`, to leaf goals: reads the entry facts, generalizes the factory declared before `q`,
runs the generic generator on the machine run, and simplifies the leaves with the simp set
`lean_vc`. `l₁, …` are the cut points of a CFG entry body. -/
macro "lean_wp_step_vcgen" " [" cs:str,* "]" : tactic => `(tactic| lean_vc_timed
  intro proc hp params ρ₀ wd ω h
  lean_vc_entry h hp
  lean_wp_step_run [$cs,*]
  lean_vc_finish [machineJ])

/-- Proves `StepCert p q a` by `lean_wp_step_vcgen`, closing the leaf goals by
`lean_wp_step_close`. -/
macro "lean_wp_step" " [" cs:str,* "]" : tactic =>
  `(tactic| (lean_wp_step_vcgen [$cs,*]; all_goals lean_wp_step_close))

end Core.Monadic.LeanVCGen
