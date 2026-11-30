/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Init
public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Meta.Tactic.AuxLemma

/-! # `kernel_rfl`: closing `lhs = rhs` by a kernel definitional-equality check

`kernel_rfl` closes a goal `lhs = rhs` whose two sides are definitionally equal by unfolding,
checking that in the kernel instead of the elaborator. It abstracts the goal over the local
declarations it depends on, adds the auxiliary theorem `∀ xs, lhs = rhs := fun xs => Eq.refl lhs`
through `mkAuxLemma`, and closes the goal by that theorem applied to those declarations. The
kernel type-checks the auxiliary theorem, so the proof is an ordinary `Eq.refl` and adds no axiom;
unlike `decide +kernel`, the goal may have free variables, and unlike `rfl`, the check skips the
elaborator's `whnf`. Every call adds and checks a new auxiliary theorem: a theorem of the same
statement already in the environment, which another tactic may have proved by other means, is not
reused.

The tactic does not simplify and does not read hypotheses: a goal whose sides are equal only
under a hypothesis fails. A goal with metavariables is refused. The kernel check runs
synchronously under the heartbeat option `maxHeartbeats`, so a rejection or a timeout is a
failure of the tactic itself, which `first` catches.

Adapted from Mineral `MirLean/Meta/KernelRfl.lean`.

Key definitions: `kernelRflFVars`, `kernelRflCore`, `kernel_rfl`.
-/

public section

namespace Strata.KernelRfl

open Lean Meta Elab Tactic

/-- The local declarations `e` depends on, closed under the dependencies of their types and `let`
values, in local-context order, implementation details excluded. -/
meta def kernelRflFVars (lctx : LocalContext) (e : Expr) : Array Expr := Id.run do
  let mut needed : FVarIdSet := (collectFVars {} e).fvarSet
  for d in lctx.decls.toList.reverse do
    let some d := d | continue
    if needed.contains d.fvarId then
      needed := needed.union (collectFVars {} d.type).fvarSet
      if let some v := d.value? then
        needed := needed.union (collectFVars {} v).fvarSet
  let mut out := #[]
  for d in lctx do
    if !d.isImplementationDetail && needed.contains d.fvarId then
      out := out.push d.toExpr
  return out

/-- Closes the goal `g : lhs = rhs` by a kernel-checked `Eq.refl`: a new auxiliary theorem over
the local declarations of `kernelRflFVars`, checked by the kernel synchronously, applied to those
declarations that are not `let`-bound. The theorem is always added and checked, never taken from
`mkAuxLemma`'s cache of earlier auxiliary theorems of the same statement, which other tactics
proved by other means. When the kernel rejects it, the environment is left as it was. -/
meta def kernelRflCore (g : MVarId) : MetaM Unit := g.withContext do
  let t ← instantiateMVars (← g.getType)
  if t.hasMVar then
    throwError "kernel_rfl: the goal contains metavariables{indentExpr t}"
  let some (α, lhs, _) := t.eq?
    | throwError "kernel_rfl: the goal is not an equality{indentExpr t}"
  let fvars := kernelRflFVars (← getLCtx) t
  let ty ← mkForallFVars fvars t
  let val ← mkLambdaFVars fvars (mkApp2 (mkConst ``Eq.refl [← getLevel α]) α lhs)
  let lvls := (collectLevelParams {} ty).params.toList
  let env ← getEnv
  let name ← try withOptions (Elab.async.set · false) (mkAuxLemma lvls ty val (cache := false))
    catch e =>
      setEnv env
      throwError "kernel_rfl: the kernel did not accept the two sides as definitionally \
        equal:{indentD e.toMessageData}"
  let args ← fvars.filterM fun x => return !(← x.fvarId!.isLetVar)
  g.assign (mkAppN (mkConst name (lvls.map mkLevelParam)) args)

/-- Closes `lhs = rhs` when the two sides are definitionally equal, as the kernel checks it
(`kernelRflCore`). -/
elab "kernel_rfl" : tactic => do
  kernelRflCore (← getMainGoal)
  replaceMainGoal []

end Strata.KernelRfl

end
