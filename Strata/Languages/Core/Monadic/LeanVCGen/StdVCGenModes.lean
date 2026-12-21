/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Monadic.StdVCGenStep
public import Strata.Languages.Core.Monadic.LeanVCGen.CompWP
public import Strata.Languages.Core.Monadic.LeanVCGen.StepWP
public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Elab.Tactic.ElabTerm
public meta import Strata.Languages.Core.Monadic.LeanVCGen.CompWP

/-! # Certificates of the Lean modes by Lean's built-in `vcgen`

`lean_vcgen_comp` proves a `lean-comp` certificate statement `CompCert p q a`, and
`lean_vcgen_step` a `lean-step` certificate statement `StepCert p q a`, with Lean's `vcgen` over
`Std.WP` as VC generator in place of `wp_vcgen`. Both run the entry steps of `lean_wp_comp`
(`lean_vc_entry`), reduce the procedure lookup and the entry configuration, and run `vcgen`
(`lean_vcgen_comp_run`, `lean_vcgen_step_run`). The invariant goals `IterInv f a` that `vcgen`
returns for the structured loops of the compositional semantics are assigned the loops'
annotations (`calleeLoopAnn`). Each leaf is read back from `Std.WP`'s lattice connectives to
propositions (`stdLeafNorm`), then processed as `wp_vcgen`'s leaves are (`vcHyps`, `vcLoop`), and
goes to the closers.

Key definitions: `lean_vcgen_comp`, `lean_vcgen_step`, `stdLeafNorm`, `assignIterInv`.
-/

namespace Core.Monadic.LeanVCGen.StdVCGen

public section

open Lean Meta Elab Tactic Strata.Semantics.Monadic Lean.Order

/-- The lemmas of `stdLeafNorm`. -/
meta def leafLemmas : Array Name :=
  #[``CompleteLattice.ofProp_apply, ``ofProp_prop_eq, ``meet_apply, ``himp_apply,
    ``meet_prop_eq_and, ``himp_prop_eq_imp, ``iInf_apply, ``iInf_prop_eq_forall,
    ``List.forall_mem_cons, ``List.forall_mem_nil, ``List.not_mem_nil, ``implies_true,
    ``and_true, ``true_and, ``exists_false, ``not_false_eq_true,
    ``Imperative.Monadic.Outcome.normal.injEq, ``Imperative.Monadic.Outcome.exiting.injEq,
    ``Exit.failed.injEq]

/-- The definitions that `stdLeafNorm` unfolds. -/
meta def leafUnfolds : Array Name :=
  #[``binderNameHint, ``EPost.toStd, ``EPost.noFail, ``EPost.partial, ``Core.Monadic.StdVCGen.AssertsAcc]

/-- The simp context of `stdLeafNorm`. -/
meta def leafSimpCtx : MetaM Simp.Context := do
  let mut st : SimpTheorems := {}
  for n in leafLemmas do st ← st.addConst n
  for n in leafUnfolds do st ← st.addDeclToUnfold n
  Simp.mkContext { failIfUnchanged := false } (simpTheorems := #[st])
    (congrTheorems := ← getSimpCongrTheorems)

/-- Introduces the binders of a leaf `g` of `vcgen` and simplifies its target and its hypotheses
    outside `old`: the lattice connectives of `Std.WP` applied to a state read as propositions,
    the framework's exception postconditions in their `Std.WP` reading as their components. -/
meta def stdLeafNorm (old : Std.HashSet FVarId) (g : MVarId) : MetaM (List MVarId) := do
  if ← g.isAssigned then return []
  let (_, g) ← g.intros
  g.withContext do
    let hs ← hypsOutside old g
    let (r, _) ← simpGoal g (← leafSimpCtx) #[← Simp.getSimprocs] (fvarIdsToSimp := hs)
    return match r with
      | none => []
      | some (_, g') => [g']

/-- What the leaf processing reads from the entry goal: its hypotheses, the factory variable, the
    check reading, the runtime factory, and the program variables. -/
structure Ctx where
  /-- The hypotheses of the entry context. -/
  old : Std.HashSet FVarId
  /-- The factory variable. -/
  F? : Option Expr
  /-- The check reading of the goal. -/
  chk? : Option Expr
  /-- The runtime factory of the context. -/
  fac? : Option Expr
  /-- The program variables. -/
  vars : Array Expr
  /-- The program variables declared with type `int` or `bool`, with their types. -/
  tvars : Array (Expr × Expr)

/-- The context of the main goal. -/
meta def mainCtx : TacticM Ctx := withMainContext do
  let tgt ← instantiateMVars (← getMainTarget)
  return {
    old := Std.HashSet.ofArray (← getLCtx).getFVarIds
    F? := ← (do pure (some (← getLocalDeclFromUserName `F).toExpr)) <|> pure none
    chk? := (tgt.find? fun e => e.isAppOf ``Imperative.Monadic.chkKeep &&
      e.getAppNumArgs ≥ 4).map fun e => mkAppN e.getAppFn (e.getAppArgs.extract 0 4)
    fac? := ← runFactory?
    vars := ← programVars tgt
    tvars := ← programTypedVars tgt }

/-- Assigns an invariant goal `IterInv f a` of `vcgen` the invariant of the structured loop that
    `f` iterates (`calleeLoopAnn`); `false` when `g` is not an invariant goal. -/
meta def assignIterInv (c : Ctx) (g : MVarId) : MetaM Bool := do
  let ty ← instantiateMVars (← g.getType)
  unless ty.isAppOf ``IterInv do return false
  let args := ty.getAppArgs
  let (f, a) := (args[args.size - 2]!, args[args.size - 1]!)
  let some ann ← g.withContext do
      match c.F?, c.chk?, c.fac? with
      | some F, some chk, some fac => calleeLoopAnn F chk fac c.vars c.tvars f a
      | _, _, _ => pure none
    | throwError "lean_vcgen: no invariant for the iteration {f}"
  let kind := ann.appArg!
  unless kind.isAppOf ``IterKind.inv do
    throwError "lean_vcgen: the iteration {f} has no invariant annotation"
  g.assign kind.appArg!
  return true

/-- Processes the goals `vcgen` left: assigns the invariant goals, then reads each leaf
    (`stdLeafNorm`), its new hypotheses (`vcHyps`) and its target (`vcLoop`), for at most 3
    rounds, since `vcLoop` introduces hypotheses that `stdLeafNorm` reads. A leaf whose target is
    still a `Std.WP.wp` goal goes back to `cont`, while `fuel` lasts: a program inside a
    precondition `vcgen` produced (the continuation of a commit), or a program with no spec,
    whose arguments `vcgen` did not reduce and `cont` simplifies (`lean_wp`) before running
    `vcgen` again. -/
meta partial def processLeaves (c : Ctx) (cont : Syntax) (fuel : Nat) (gs : List MVarId) :
    TacticM (List MVarId) := do
  let mut rest := []
  for g in gs do
    unless ← assignIterInv c g do rest := rest ++ [g]
  let mut out := []
  for g in rest do
    if ← g.isAssigned then continue
    out := out ++ (← go 3 g)
  return out
where
  go (rounds : Nat) (g : MVarId) : TacticM (List MVarId) := do
    let mut out := []
    for g1 in ← stdLeafNorm c.old g do
      let t ← g1.withContext do whnfR (← instantiateMVars (← g1.getType))
      if t.isAppOf ``Std.WP.WP.wp && fuel > 0 then
        let gs ← evalTacticAt cont g1
        out := out ++ (← processLeaves c cont (fuel - 1) gs)
        continue
      for g2 in ← vcHyps c.old g1 do
        for g3 in ← vcLoop g2 do
          if rounds ≤ 1 || g3 == g then out := out ++ [g3]
          else out := out ++ (← go (rounds - 1) g3)
    return out

/-- Runs `tac` (a `vcgen` run) on the main goal and processes the goals it leaves
    (`processLeaves`), running `cont` on the leaves that are `Std.WP.wp` goals. -/
elab "lean_vcgen_leaves " tac:tactic " then " cont:tactic : tactic => do
  let c ← mainCtx
  evalTactic tac
  replaceMainGoal (← processLeaves c cont 6 (← getGoals))

/-- The program of a `Std.WP.wp` goal, if the target is one. -/
meta def wpProgram? (g : MVarId) : MetaM (Option Expr) := g.withContext do
  let t ← whnfR (← instantiateMVars (← g.getType))
  return if t.isAppOf ``Std.WP.WP.wp && t.getAppNumArgs > 7 then some (t.getArg! 7) else none

/-- Runs `tac` on the main goal, and fails when one of the goals it leaves is a `Std.WP.wp` goal of
    the main goal's program: `vcgen` found no spec for it. -/
elab "lean_vcgen_progress " tac:tactic : tactic => do
  let g ← getMainGoal
  let some c ← wpProgram? g | evalTactic tac
  evalTactic tac
  for g' in ← getGoals do
    if let some c' ← wpProgram? g' then
      if ← g'.withContext (isDefEq c c') then throwError "lean_vcgen_progress: no progress"

/-- Simplifies a `Std.WP.wp` leaf that `vcgen` left with no spec: the closers' simp set `lean_wp`
    and the definitions of the semantics that recurse on lists of arguments or outputs, whose
    arguments `vcgen` did not reduce. -/
macro "lean_vcgen_unstick" : tactic => `(tactic| (
  try simp only [lean_wp, Imperative.Monadic.evalExprs, Imperative.Monadic.readValues,
    Imperative.Monadic.initStates, Imperative.Monadic.updateStates,
    Imperative.Monadic.contractCall, Imperative.Monadic.callEntry, Imperative.Monadic.callExit,
    Imperative.Monadic.opaqueCall, Imperative.Monadic.havocWith, Imperative.Monadic.opaqueStores]
  lean_vcgen_norm
  open Std.Internal.Order in lean_vcgen_reinst))

/-- Unfolds the procedure run `run` (`cverifyProcedure` or `verifyProcedure`) in the main goal and
    reduces its procedure lookup, to the procedure
    of the hypothesis `p.findProcByString? q = some proc` of the context by evaluation, and its
    entry configuration; clears that hypothesis. -/
elab "lean_vcgen_entry " run:ident : tactic => withMainContext do
  let some (rhs, hId) ← (← getLCtx).findDeclM? fun d => do
      if d.isImplementationDetail then return none
      let ty ← instantiateMVars d.type
      let some (_, lhs, rhs) := ty.eq? | return none
      return if lhs.isAppOf ``Core.Program.findProcByString? then some (rhs, d.fvarId) else none
    | throwError "lean_vcgen_entry: no procedure lookup in the context"
  evalTactic (← `(tactic| unfold $run))
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let some occ := t.find? (·.isAppOf ``Core.Program.findProcByString?)
    | throwError "lean_vcgen_entry: the goal looks up no procedure"
  let heq ← mkExpectedTypeHint (← mkEqRefl rhs) (← mkEq occ rhs)
  let r ← g.rewrite t heq
  let g ← (← g.replaceTargetEq r.eNew r.eqProof).tryClear hId
  replaceMainGoal (g :: r.mvarIds)
  evalTactic (← `(tactic| simp only [Imperative.Monadic.MAnyConfig.ofConfig,
    Imperative.Body.startConfig, Imperative.Monadic.MConfig.ofConfig]))

/-- Proves a certificate statement `CompCert p q a` with Lean's `vcgen`: the entry steps of
    `lean_wp_comp`, the reduction of the procedure lookup, then `lean_vcgen_comp_run` with its
    leaves processed. -/
macro "lean_vcgen_comp" : tactic => `(tactic| lean_vc_timed (
  intro proc hp params ρ₀ wd ω h
  lean_vc_entry h hp
  lean_vcgen_entry Core.Monadic.cverifyProcedure
  lean_vcgen_leaves lean_vcgen_comp_run then (first
    | lean_vcgen_progress lean_vcgen_comp_vcgen
    | (lean_vcgen_unstick; lean_vcgen_comp_vcgen))))

/-- Proves a certificate statement `StepCert p q a` with Lean's `vcgen`: the entry steps of
    `lean_wp_step`, the reduction of the procedure lookup, then `lean_vcgen_step_run` with at most
    `n` machine iterations unrolled and its leaves processed. -/
macro "lean_vcgen_step " n:num : tactic => `(tactic| lean_vc_timed (
  intro proc hp params ρ₀ wd ω h
  lean_vc_entry h hp
  lean_vcgen_entry Core.Monadic.verifyProcedure
  lean_vcgen_leaves (lean_vcgen_step_run $n) then (first
    | lean_vcgen_progress (lean_vcgen_step_rounds $n)
    | (lean_vcgen_unstick; lean_vcgen_step_rounds $n))))

end -- public section

end Core.Monadic.LeanVCGen.StdVCGen
