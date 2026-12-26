/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core.Monadic.Compositional
public import Strata.DL.Semantics.Monadic.StdWP
public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Elab.Tactic.ElabTerm

/-! # Lean's built-in `vcgen` on Core's compositional semantics

`lean_vcgen_comp_run` runs Lean's `vcgen` on a goal `wp c post E s` whose program `c` is a run of
Core's compositional semantics: it writes the goal's event type in the form the semantics uses
(`lean_vcgen_norm`), reads the framework's `wp` as `Std.WP.wp` (`wp_eq_stdWP`), and runs `vcgen`
with the framework's spec lemmas, the equations of this file, and the definitions of the
compositional semantics as unfold lemmas.

`vcgen` matches programs and spec lemmas up to reducible definitional equality. Two forms of the
reference runtime `Runtime.ofPure P` are equal only after unfolding `Runtime.ofPure`: the event type
`Imperative.Event P` and `(Runtime.ofPure P).Event`, and the kind of an event built by
`(Runtime.ofPure P).event`. `lean_vcgen_norm` rewrites the first in the goal, and the equations
`checkEvent_ofPure_assert`, `checkEvent_ofPure_check`, `checkEvent_ofPure_assume`,
`checkEvent_ofPure_cover` and
`emit_true`, `emit_false` read the matches and conditionals that `vcgen` would otherwise split.

Key definitions: `lean_vcgen_norm`, `lean_vcgen_comp_run`, `compUnfolds`.
-/

namespace Core.Monadic.StdVCGen

public section

open Lean Meta Elab Tactic
open Imperative Imperative.Monadic Strata.Semantics.Monadic
open Std.Internal.Order

section
universe u v
variable {P : PureExpr.{u}}

/-- `emit` at top level commits the events and returns the pending events. -/
theorem emit_true {R : Runtime.{u, v} P} (chk : R.Event → Bool) (evs pend : List R.Event) :
    emit R chk true evs pend = (do commit R chk evs; pure pend) := rfl

/-- `emit` inside a callee appends the events to the pending events. -/
theorem emit_false {R : Runtime.{u, v} P} (chk : R.Event → Bool) (evs pend : List R.Event) :
    emit R chk false evs pend = pure (pend ++ evs) := rfl

/-- Mapping a configuration step result, read as a match on the result, so that `vcgen` reduces it
    when the result is a constructor: `vcgen` does not reduce `CfgStep.map g r` in a match
    discriminant. -/
theorem map_cfgStep_map {R : Runtime.{u, v} P} {C D : Type v} (g : C → D)
    (x : MachM R (CfgStep P R C)) :
    CfgStep.map R g <$> x = (x >>= fun r => match r with
      | .next c evs => pure (.next (g c) evs)
      | .call n tyArgs args md ρ => pure (.call n tyArgs args md ρ)) := by
  rw [map_eq_pure_bind]
  congr
  funext r
  cases r <;> rfl

/-- A command step result as a configuration step result, read as a match on the result
    (`map_cfgStep_map`). -/
theorem map_cmdStep_toCfg {R : Runtime.{u, v} P} {C : Type v} (ρ : REnv P R) (g : REnv P R → C)
    (x : MachM R (CmdStep P R)) :
    CmdStep.toCfg R ρ g <$> x = (x >>= fun r => match r with
      | .done σ' evs => pure (.next (g { ρ with store := σ' }) evs)
      | .call n tyArgs args md ρ' => pure (.call n tyArgs args md ρ')) := by
  rw [map_eq_pure_bind]
  congr
  funext r
  cases r <;> rfl

/-- The events of `evs` that are assertions or check-only assertions are accepted by `chk`. -/
@[expose] def AssertsAcc {R : Runtime.{u, v} P} (chk : R.Event → Bool) (evs : List R.Event) : Prop :=
  ∀ e ∈ evs, R.kind e = .assert ∨ R.kind e = .check → chk e = true

/-- Committing events whose assertions `chk` accepts ends normally in some state, or is blocked by
    a rejected assumption: it meets `post` when `post` holds in every state and every `blocked`
    exit is allowed. Low priority, so that `vcgen` reads a commit of a literal event list by the
    equations of `commit` and only the other commits by this rule. -/
@[spec low] theorem StdSpec.commit_acc {R : Runtime.{u, v} P} (chk : R.Event → Bool)
    (evs : List R.Event) {post : PUnit → MState P R → Prop}
    {E : (Exit PEmpty.{v + 1} R.Event → MState P R → Prop) × (Unit → Prop)} :
    Std.WP.Triple (commit R chk evs)
      (fun _ => AssertsAcc chk evs ∧ (∀ e s', E.1 (.blocked e) s') ∧ ∀ s', post ⟨⟩ s')
      post E := by
  refine Std.WP.Triple.iff.mpr fun s h => ?_
  obtain ⟨hacc, hbl, hpost⟩ := h
  have hE : E = EPost.toStd (E.1, fun _ => E.2 ()) := rfl
  rw [hE, ← wp_eq_stdWP]
  induction evs generalizing s with
  | nil => exact hpost s
  | cons e es ih =>
    simp only [commit, wp_bind]
    refine wp_spec_modify_havoc fun s' => ?_
    unfold checkEvent
    have he := hacc e (List.mem_cons_self ..)
    have hes : AssertsAcc chk es := fun e' h => hacc e' (List.mem_cons_of_mem _ h)
    split
    · next hk =>
      rw [wp_bind, wp_check, he (.inl hk)]
      exact ih _ hes
    · next hk =>
      rw [wp_bind, wp_check, he (.inr hk)]
      exact ih _ hes
    · rw [wp_bind, wp_assume]
      split
      · exact ih _ hes
      · exact hbl _ _
    · rw [wp_bind, wp_pure]
      exact ih _ hes

variable [HasBool P]

/-- Checking an assertion event of the reference runtime is `M.check`. -/
theorem checkEvent_ofPure_assert (chk : (Runtime.ofPure P).Event → Bool) (l : String)
    (e : P.Expr) (md : MetaData P) (f : P.Factory) (σ : P.Ident → Option P.Val) :
    checkEvent (Runtime.ofPure P) chk ((Runtime.ofPure P).event .assert l e md f σ) =
      M.check (chk ((Runtime.ofPure P).event .assert l e md f σ))
        ((Runtime.ofPure P).event .assert l e md f σ) := rfl

/-- Checking a check-only assertion event of the reference runtime is `M.check`. -/
theorem checkEvent_ofPure_check (chk : (Runtime.ofPure P).Event → Bool) (l : String)
    (e : P.Expr) (md : MetaData P) (f : P.Factory) (σ : P.Ident → Option P.Val) :
    checkEvent (Runtime.ofPure P) chk ((Runtime.ofPure P).event .check l e md f σ) =
      M.check (chk ((Runtime.ofPure P).event .check l e md f σ))
        ((Runtime.ofPure P).event .check l e md f σ) := rfl

/-- Checking an assumption event of the reference runtime is `M.assume`. -/
theorem checkEvent_ofPure_assume (chk : (Runtime.ofPure P).Event → Bool) (l : String)
    (e : P.Expr) (md : MetaData P) (f : P.Factory) (σ : P.Ident → Option P.Val) :
    checkEvent (Runtime.ofPure P) chk ((Runtime.ofPure P).event .assume l e md f σ) =
      M.assume (chk ((Runtime.ofPure P).event .assume l e md f σ))
        ((Runtime.ofPure P).event .assume l e md f σ) := rfl

/-- Checking a cover event of the reference runtime does nothing. -/
theorem checkEvent_ofPure_cover (chk : (Runtime.ofPure P).Event → Bool) (l : String)
    (e : P.Expr) (md : MetaData P) (f : P.Factory) (σ : P.Ident → Option P.Val) :
    checkEvent (Runtime.ofPure P) chk ((Runtime.ofPure P).event .cover l e md f σ) =
      pure ⟨⟩ := rfl

end

/-- Writes the event type `Imperative.Event Core.Expression` of the main goal as the runtime's
    event type `Core.Monadic.Ref.Event`, the form the definitions of the semantics use, after
    writing every closed `PureExpr` literal equal to `Core.Expression` as `Core.Expression`. -/
elab "lean_vcgen_norm" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let expr := mkConst ``Core.Expression
  let rev ← mkAppM ``Imperative.Monadic.Runtime.Event #[mkConst ``Core.Monadic.Ref]
  let lit ← whnfR expr
  let t' ← Meta.transform t (post := fun e => do
    if e.isAppOf ``Imperative.PureExpr.mk && e.getAppNumArgs == lit.getAppNumArgs &&
        e.getArg! 0 == lit.getArg! 0 && e.getArg! 2 == lit.getArg! 2 &&
        !e.hasLooseBVars && !e.hasFVar then
      if e == lit then return .done expr
      if ← isDefEq e expr then return .done expr
    if e.isAppOfArity ``Imperative.Event 1 && e.appArg! == expr then return .done rev
    return .continue)
  replaceMainGoal [← g.replaceTargetDefEq t']

/-- Rebuilds a main goal `Std.WP.wp c post E s` with the `WP` instance of the type `c` has after
    type inference and reducible unfolding, so that the instance and the program's monad agree up
    to reducible definitional equality (a rewrite of `c` can leave the goal's instance at another
    form of the same monad). -/
elab "lean_vcgen_reinst" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  unless t.isAppOf ``Std.WP.WP.wp do return
  let args := t.getAppArgs
  if args.size < 10 then return
  let c := args[7]!
  let w ← mkAppOptM ``Std.WP.WP.wp #[none, none, none, none, none, none, none, c, args[8]!,
    args[9]!]
  let t' := mkAppN w (args.extract 10 args.size)
  if ← isDefEq t t' then replaceMainGoal [← g.replaceTargetDefEq t']

/-- `vcgen` on a main goal `Std.WP.wp c post E s` over Core's compositional semantics, with the
    framework's spec lemmas, the state-forgetting rules for `set` and `modify`, the equations of
    this file, and the definitions of the compositional semantics. -/
macro "lean_vcgen_comp_vcgen" : tactic => `(tactic| set_option experimental.vcgen true in
  open Std.Internal.Order in (
  vcgen (errorOnMissingSpec := false) [map_eq_pure_bind, Strata.Semantics.Monadic.StdSpec.set_havoc, Strata.Semantics.Monadic.StdSpec.modify_havoc, Core.Monadic.StdVCGen.emit_true, Core.Monadic.StdVCGen.emit_false,
    Core.Monadic.StdVCGen.checkEvent_ofPure_assert, Core.Monadic.StdVCGen.checkEvent_ofPure_assume, Core.Monadic.StdVCGen.checkEvent_ofPure_cover,
    Core.Monadic.StdVCGen.checkEvent_ofPure_check,
    Imperative.Monadic.cconf, Imperative.Monadic.ccfgConf, Imperative.Monadic.cstmt, Imperative.Monadic.cstmts, Imperative.Monadic.ccmds, Imperative.Monadic.ctransfer, Imperative.Monadic.cblock, Imperative.Monadic.ccfg, Imperative.Monadic.cbody, Imperative.Monadic.cmdMean, Imperative.Monadic.cmdStep,
    Imperative.Monadic.baseStep, Imperative.Monadic.commit, Imperative.Monadic.require, Imperative.Monadic.pick, Imperative.Monadic.pickBranch, Imperative.Monadic.keepFallback, Imperative.Monadic.guardVal, Imperative.Monadic.evalBool, Imperative.Monadic.loopStep,
    Imperative.Monadic.Outcome.andThen, Imperative.Monadic.closeBlock, Imperative.Monadic.callMeaning, Imperative.Monadic.callStep, Imperative.Monadic.callEntry, Imperative.Monadic.callExit, Imperative.Monadic.evalExprs,
    Imperative.Monadic.readValues, Imperative.Monadic.initStates, Imperative.Monadic.updateStates, Imperative.Monadic.contractCall, Imperative.Monadic.assertThenAssumeEventsR, Imperative.Monadic.preEvents, Imperative.Monadic.postEvents,
    Imperative.Monadic.assumeEventsR, Imperative.Monadic.opaqueCall, Imperative.Monadic.havocWith, Imperative.Monadic.opaqueStores, Imperative.Monadic.havocCandidates]))

/-- Runs `vcgen` on a main goal `wp c post E s` over Core's compositional semantics, after
    `lean_vcgen_norm` and the bridge `wp_eq_stdWP` (`lean_vcgen_comp_vcgen`). Leaves the invariant
    goals and VCs of `vcgen`. -/
macro "lean_vcgen_comp_run" : tactic => `(tactic| open Std.Internal.Order in (
  lean_vcgen_norm
  rw [Strata.Semantics.Monadic.wp_eq_stdWP]
  simp only [Core.Monadic.cdenoteStmt, Core.Monadic.cdenoteCFG, Core.Monadic.cdenoteCFGConf,
    Imperative.Monadic.cdenote, Imperative.Monadic.MAnyConfig.ofConfig,
    Imperative.Monadic.MConfig.ofConfig, Imperative.Monadic.MCFGConfig.ofConfig]
  lean_vcgen_comp_vcgen))

end -- public section

end Core.Monadic.StdVCGen
